import Chains

/-!
A compatible deletion chain from a permutation of the nonzero grid points.
Only the stage just after the first deletion needs a common time shift.
-/

namespace RunnerGrid

open Restoration RunnerChains Finset

noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- Delete entries in order of increasing rank. At size k at least N-k is
left as the smallest rank. A singleton always fits in its prescribed lap. -/
theorem chain_of_rank {N : ℕ} {S : Finset ι} {v : ι → ℝ} {L : ι → ℤ}
    {w : ι → ℕ} {T : ℕ → ℝ}
    (hc : S.card < N) (hv : ∀ i ∈ S, 0 < v i)
    (hinj : Set.InjOn w S) (hmin : ∀ i ∈ S, N ≤ S.card + w i)
    (ht : ∀ k : ℕ, 2 ≤ k → k ≤ S.card → ∀ i ∈ S, N ≤ k + w i →
      Lap (1 / ((k:ℝ)+1)) (T k * v i) (L i)) :
    Chain v L S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | hn
    · subst S
      exact .empty
    obtain ⟨x,hx,hm⟩ := S.exists_min_image w hn
    refine .step x hx ?_ ?_
    · by_cases hk : 2 ≤ S.card
      · exact (fits_iff hv).mpr ⟨T S.card, fun i hi => ht _ hk le_rfl i hi (hmin i hi)⟩
      have hpos := card_pos.mpr hn
      have he : S.card = 1 := by omega
      intro a ha b hb
      have hab := card_le_one.mp he.le a ha b hb
      subst b
      unfold PairOK
      rw [he]
      push_cast
      linarith
    · have he := card_erase_of_mem hx
      refine ih _ (erase_ssubset hx) (by omega)
        (fun i hi => hv i (mem_of_mem_erase hi)) ?_ ?_
        (fun k hk hkn i hi => ht k hk (by omega) i (mem_of_mem_erase hi))
      · exact fun i hi j hj heq =>
          hinj (mem_of_mem_erase hi) (mem_of_mem_erase hj) heq
      · intro i hi
        obtain ⟨hne,hi'⟩ := mem_erase.mp hi
        have hlt := lt_of_le_of_ne (hm i hi') (fun eq => hne (hinj hi' hx eq.symm))
        have hl := hmin x hx
        omega

/-- Order the phases as N-1, 1, N-2, 2, ... . -/
def rank (N j : ℕ) : ℕ := if 2*j ≤ N then 2*j else 2*(N-j)-1

lemma rank_injective {N a b : ℕ} (ha : a < N) (hb : b < N)
    (he : rank N a = rank N b) : a = b := by
  unfold rank at he
  split_ifs at he <;> omega

lemma margin {N k j : ℕ} (hk : 2 ≤ k) (hj : 0 < j) (hl : N ≤ k + 2*j)
    (hne : k+2 ≠ N) : N ≤ (k+1)*j := by
  by_cases ho : j = 1
  · subst j
    omega
  have hj2 : 2 ≤ j := by omega
  nlinarith [Nat.mul_le_mul (show 1 ≤ k-1 by omega) (show 1 ≤ j-1 by omega),
    Nat.sub_add_cancel (show 1 ≤ k by omega), Nat.sub_add_cancel (show 1 ≤ j by omega)]

lemma fixed_lap {N k j : ℕ} {l : ℤ} {y : ℝ} (hk : 2 ≤ k)
    (hj : 0 < j) (hjn : j < N) (hl : N ≤ k + rank N j) (hne : k+2 ≠ N)
    (hy : y = (l:ℝ) + (j:ℝ)/N) :
    Lap (1/((k:ℝ)+1)) y l := by
  have hn : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 := margin hk hj (show N ≤ k + 2*j by unfold rank at hl; split at hl <;> omega) hne
  have h2 := margin hk (show 0 < N-j by omega)
    (show N ≤ k + 2*(N-j) by unfold rank at hl; split at hl <;> omega) hne
  have hh : (N:ℝ) ≤ ((k:ℝ)+1)*j := by exact_mod_cast h1
  have hl' : (N:ℝ) ≤ ((k:ℝ)+1)*((N-j:ℕ):ℝ) := by exact_mod_cast h2
  rw [Nat.cast_sub hjn.le] at hl'
  rw [hy]
  constructor <;> field_simp <;> linarith

lemma moved_lap {N k j : ℕ} {l : ℤ} {t v A : ℝ} (hk : 2 ≤ k)
    (hj : 0 < j) (hjn : j < N) (hl : N ≤ k + rank N j) (he : k+2 = N)
    (ha : 0 < A) (hv : 0 < v) (hlo : j = 1 → A ≤ v)
    (hhi : j+1 < N → v ≤ ((N:ℝ)-2)*A)
    (hy : t*v = (l:ℝ) + (j:ℝ)/N) :
    Lap (1/((k:ℝ)+1)) ((t+1/((N:ℝ)*((k:ℝ)+1)*A))*v) l := by
  have hu : j+1 < N := by unfold rank at hl; split at hl <;> omega
  specialize hhi hu
  subst N
  have hu' : (j:ℝ) ≤ k := by exact_mod_cast (by omega : j ≤ k)
  rw [add_mul, hy]
  push_cast at hhi ⊢
  constructor
  · by_cases hj1 : j = 1
    · specialize hlo hj1
      rw [hj1, Nat.cast_one]
      field_simp
      linarith
    · have hj' : (2:ℝ) ≤ j := by exact_mod_cast (by omega : 2 ≤ j)
      have hm := mul_le_mul_of_nonneg_right hj' (show 0 ≤ ((k:ℝ)+1)*A by positivity)
      field_simp
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) ha.le]
  · have hm := mul_le_mul_of_nonneg_right hu' (show 0 ≤ ((k:ℝ)+1)*A by positivity)
    field_simp
    linarith

/-- A permutation of phases j/N at one time, with a bound on the speeds
that survive the first deletion, gives a chain in the original laps. -/
theorem chain_of_grid {N : ℕ} {S : Finset ι} {v : ι → ℝ} {L : ι → ℤ}
    {j : ι → ℕ} {t A : ℝ} (hc : S.card + 1 = N) (hv : ∀ i ∈ S, 0 < v i)
    (hj : ∀ i ∈ S, 0 < j i ∧ j i < N) (hinj : Set.InjOn j S)
    (hphase : ∀ i ∈ S, t*v i = (L i:ℝ) + (j i:ℝ)/N)
    (ha : 0 < A) (hlo : ∀ i ∈ S, j i = 1 → A ≤ v i)
    (hhi : ∀ i ∈ S, j i + 1 < N → v i ≤ ((N:ℝ)-2)*A) :
    Chain v L S := by
  let T (k : ℕ) := if k+2 = N then t+1/((N:ℝ)*((k:ℝ)+1)*A) else t
  refine chain_of_rank (w := fun i => rank N (j i)) (T := T) (N := N)
    (by omega) hv ?_ ?_ ?_
  · intro a hab b hbb h
    exact hinj hab hbb (rank_injective (hj a hab).2 (hj b hbb).2 h)
  · intro i hi
    have := hj i hi
    unfold rank
    split <;> omega
  · intro k hk hkn i hi hl
    obtain ⟨hj1,hjn⟩ := hj i hi
    dsimp only [T]
    split
    · exact moved_lap hk hj1 hjn hl (by assumption) ha (hv i hi) (hlo i hi) (hhi i hi)
        (hphase i hi)
    · exact fixed_lap hk hj1 hjn hl (by assumption) (hphase i hi)

/-- In a grid with one point missing, feasibility alone gives an entire
chain. A feasible set of this size cannot retain both extreme phases. -/
theorem chain_after_one {N : ℕ} {U : Finset ι} {v : ι → ℝ} {L : ι → ℤ}
    {j : ι → ℕ} {t : ℝ} (hc : U.card + 2 = N) (hv : ∀ i ∈ U, 0 < v i)
    (hj : ∀ i ∈ U, 0 < j i ∧ j i < N) (hinj : Set.InjOn j U)
    (hphase : ∀ i ∈ U, t*v i = (L i:ℝ) + (j i:ℝ)/N)
    (hfit : Fits v L U) : Chain v L U := by
  rcases U.eq_empty_or_nonempty with h | hn
  · subst U
    exact .empty
  obtain ⟨x,hx,hm⟩ := U.exists_min_image (fun i => rank N (j i)) hn
  have he := card_erase_of_mem hx
  have hpos := card_pos.mpr hn
  have hrank : Set.InjOn (fun i => rank N (j i)) U := by
    intro a ha b hb h
    exact hinj ha hb (rank_injective (hj a ha).2 (hj b hb).2 h)
  refine .step x hx hfit ?_
  refine chain_of_rank (w := fun i => rank N (j i)) (T := fun _ => t) (N := N)
    (by omega) (fun i hi => hv i (mem_of_mem_erase hi)) ?_ ?_ ?_
  · exact fun i hi k hk eq => hrank (mem_of_mem_erase hi) (mem_of_mem_erase hk) eq
  · intro i hi
    obtain ⟨hne,hi'⟩ := mem_erase.mp hi
    have hlt : rank N (j x) < rank N (j i) :=
      lt_of_le_of_ne (hm i hi') (fun eq => hne (hrank hi' hx eq.symm))
    by_contra! hsmall
    have hji := hj i hi'
    have hjx := hj x hx
    have hends : j x + 1 = N ∧ j i = 1 := by
      unfold rank at hsmall hlt
      split_ifs at hsmall hlt <;> omega
    obtain ⟨s,hs⟩ := (fits_iff hv).mp hfit
    have hlt' : 1/(N:ℝ) < 1/((U.card:ℝ)+1) :=
      one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast (by omega : U.card+1 < N))
    have hN : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have heq : (j x:ℝ)/N + 1/N = 1 := by
      rw [← add_div, show (j x:ℝ) + 1 = N by exact_mod_cast hends.1, div_self hN.ne']
    have hti := hphase i hi'
    rw [hends.2, Nat.cast_one] at hti
    rcases le_total t s with hts | hst
    · linarith only [heq, hlt', hphase x hx, (hs x hx).2,
        mul_le_mul_of_nonneg_right hts (hv x hx).le]
    · linarith only [hti, hlt', (hs i hi').1, mul_le_mul_of_nonneg_right hst (hv i hi').le]
  · intro k hk hkn i hi hl
    have hj' := hj i (mem_of_mem_erase hi)
    exact fixed_lap hk hj'.1 hj'.2 hl (by omega) (hphase i (mem_of_mem_erase hi))

/-- On a full grid the existence of a compatible order reduces exactly to
the feasibility of just one deletion, in the same laps. -/
theorem chain_grid_iff {N : ℕ} {S : Finset ι} {v : ι → ℝ} {L : ι → ℤ}
    {j : ι → ℕ} {t : ℝ} (hc : S.card + 1 = N) (hs : 2 ≤ S.card)
    (hv : ∀ i ∈ S, 0 < v i) (hj : ∀ i ∈ S, 0 < j i ∧ j i < N)
    (hinj : Set.InjOn j S)
    (hphase : ∀ i ∈ S, t*v i = (L i:ℝ) + (j i:ℝ)/N) :
    Chain v L S ↔ ∃ x ∈ S, Fits v L (S.erase x) := by
  constructor
  · intro h
    cases h with
    | empty => simp at hs
    | step x hx _ rest => exact ⟨x,hx,rest.fits⟩
  · rintro ⟨x,hx,hfit⟩
    refine .step x hx ((fits_iff hv).mpr ⟨t,?_⟩) ?_
    · intro i hi
      have hj' := hj i hi
      refine fixed_lap hs hj'.1 hj'.2 ?_ (by omega) (hphase i hi)
      unfold rank
      split <;> omega
    · have he := card_erase_of_mem hx
      exact chain_after_one (N := N) (j := j) (t := t) (by omega)
        (fun i hi => hv i (mem_of_mem_erase hi)) (fun i hi => hj i (mem_of_mem_erase hi))
        (fun i hi k hk eq => hinj (mem_of_mem_erase hi) (mem_of_mem_erase hk) eq)
        (fun i hi => hphase i (mem_of_mem_erase hi)) hfit

end

end RunnerGrid
