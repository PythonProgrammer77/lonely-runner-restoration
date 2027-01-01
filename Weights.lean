import Chains
import Obstruction

/-!
Constructing a compatible chain by deleting speeds of minimum weight.
The two-band corollary covers all the fastest-deletion obstructions.
-/

namespace RunnerWeights

open Finset Restoration RunnerChains

noncomputable section

variable {ι : Type*} [DecidableEq ι]

def Enough (T : ℕ) (w : ι → ℕ) (S : Finset ι) : Prop :=
  ∀ k : ℕ, k ≤ S.card → k ≤ (S.filter fun i => T ≤ k*w i).card

lemma erase_min {T : ℕ} {w : ι → ℕ} {S : Finset ι} (h : Enough T w S)
    {a : ι} (hmin : ∀ i ∈ S, w a ≤ w i) :
    Enough T w (S.erase a) := by
  intro k hk
  by_cases hka : T ≤ k*w a
  · have hf : (S.erase a).filter (fun i => T ≤ k*w i) = S.erase a :=
      filter_true_of_mem fun i hi =>
        hka.trans (Nat.mul_le_mul_left k (hmin i (mem_of_mem_erase hi)))
    rwa [hf]
  · have hf : (S.erase a).filter (fun i => T ≤ k*w i) = S.filter (fun i => T ≤ k*w i) := by
      ext i
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨_,hi⟩,hki⟩
        exact ⟨hi,hki⟩
      · rintro ⟨hi,hki⟩
        exact ⟨⟨fun e => hka (e ▸ hki),hi⟩,hki⟩
    rw [hf]
    exact h k (hk.trans (card_le_card (erase_subset a S)))

/-- With k speeds left, use the same time k/((k+1)T) for all of them. -/
lemma weighted_lap {T w k : ℕ} {l : ℤ} {v : ℝ}
    (hT : 0 < T) (hl : 0 ≤ l) (hkw : T ≤ k*w)
    (hlo : T*(l:ℝ) + w*(l+1:ℝ) ≤ v) (hhi : v ≤ T*(l+1:ℝ)) :
    Lap (1/((k:ℝ)+1)) ((k/(((k:ℝ)+1)*T))*v) l := by
  have htr : (0:ℝ) < T := by exact_mod_cast hT
  have hw : (T:ℝ) ≤ k*w := by exact_mod_cast hkw
  have hll : (0:ℝ) ≤ l := by exact_mod_cast hl
  constructor
  · field_simp
    linarith only [mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_right hw (by linarith : 0 ≤ (l:ℝ)+1)]
  · field_simp
    linarith only [mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg (α := ℝ) k),
      mul_nonneg htr.le hll]

theorem chain_of_weights {T : ℕ} {w : ι → ℕ} {S : Finset ι}
    {v : ι → ℝ} {L : ι → ℤ} (hT : 0 < T) (h : Enough T w S)
    (hv : ∀ a ∈ S, 0 < v a) (hl : ∀ a ∈ S, 0 ≤ L a)
    (hlo : ∀ a ∈ S, T*(L a:ℝ) + w a*(L a+1:ℝ) ≤ v a)
    (hhi : ∀ a ∈ S, v a ≤ T*(L a+1:ℝ)) :
    Chain v L S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h0 | hn
    · subst S
      exact .empty
    obtain ⟨a,ha,hmin⟩ := S.exists_min_image w hn
    refine .step a ha ((fits_iff hv).mpr ?_) ?_
    · refine ⟨S.card/(((S.card:ℝ)+1)*T), fun i hi => weighted_lap hT (hl i hi) ?_
        (hlo i hi) (hhi i hi)⟩
      have he := eq_of_subset_of_card_le (filter_subset (fun i => T ≤ S.card*w i) S)
        (h S.card le_rfl)
      exact (mem_filter.mp (he.symm ▸ hi : i ∈ S.filter (fun i => T ≤ S.card*w i))).2
    · exact ih _ (erase_ssubset ha) (erase_min h hmin)
        (fun i hi => hv i (mem_of_mem_erase hi)) (fun i hi => hl i (mem_of_mem_erase hi))
        (fun i hi => hlo i (mem_of_mem_erase hi)) (fun i hi => hhi i (mem_of_mem_erase hi))

def weight (T v : ℕ) : ℕ := if v ≤ T then v else (v-T)/2
def label (T v : ℕ) : ℤ := if v ≤ T then 0 else 1

/-- Speeds up to T and even speeds in [T+4,2T]. -/
def Bands (T : ℕ) (V : Finset ℕ) : Prop :=
  V.card = T ∧ T ∈ V ∧ ∀ v ∈ V, (0 < v ∧ v ≤ T) ∨ (T+4 ≤ v ∧ v ≤ 2*T ∧ 2 ∣ v)

def slot (T v : ℕ) : ℕ :=
  if v ≤ T then 2*weight T v-1 else 2*weight T v-2

lemma bands_enough {T : ℕ} {V : Finset ℕ} (h : Bands T V) :
    Enough T (weight T) V := by
  obtain ⟨hc,ht,hv⟩ := h
  intro k hk
  by_cases h0 : k = 0
  · omega
  by_cases h1 : k = 1
  · subst k
    exact card_pos.mpr ⟨T, mem_filter.mpr ⟨ht, by simp [weight]⟩⟩
  have hk2 : 2 ≤ k := by omega
  let B := V.filter fun v => ¬ T ≤ k*weight T v
  have hbound : B.card ≤ (Icc 1 (T-k)).card := by
    apply card_le_card_of_injOn (slot T)
    · intro v hmem
      obtain ⟨hi,hbad⟩ := mem_filter.mp hmem
      have hv' := hv v hi
      have hw : 0 < weight T v := by unfold weight; split <;> omega
      have hineq : k + 2*weight T v ≤ k*weight T v + 2 := by nlinarith
      apply mem_Icc.mpr
      unfold slot
      split
      · omega
      · have : 2 ≤ weight T v := by unfold weight; split <;> omega
        omega
    · intro a ha b hb he
      have ha' := hv a (mem_filter.mp ha).1
      have hb' := hv b (mem_filter.mp hb).1
      change slot T a = slot T b at he
      unfold slot weight at he
      split_ifs at he <;> omega
  have he : (V.filter (fun v => T ≤ k*weight T v)).card + B.card = V.card :=
    card_filter_add_card_filter_not _
  rw [Nat.card_Icc] at hbound
  omega

theorem chain_of_bands {T : ℕ} {V : Finset ℕ} (h : Bands T V) :
    Chain (fun v : ℕ => (v:ℝ)) (label T) V := by
  have ht : 0 < T := h.1 ▸ card_pos.mpr ⟨T,h.2.1⟩
  apply chain_of_weights ht (bands_enough h)
  · intro a ha
    have h1 := h.2.2 a ha
    exact_mod_cast (by omega : 0 < a)
  · intro a _
    unfold label
    split <;> omega
  · intro a ha
    have h1 := h.2.2 a ha
    unfold label weight
    split_ifs
    · simp
    · push_cast
      have h2 : T + (a-T)/2*2 ≤ a := by omega
      have h3 : (T:ℝ) + (((a-T)/2:ℕ):ℝ)*2 ≤ a := by exact_mod_cast h2
      linarith
  · intro a ha
    have h1 := h.2.2 a ha
    unfold label
    split
    · simpa using (show (a:ℝ) ≤ T by exact_mod_cast (by omega : a ≤ T))
    · have h2 : (a:ℝ) ≤ 2*T := by exact_mod_cast (by omega : a ≤ 2*T)
      push_cast
      linarith

/-- Indexed by the original entries 1 through T, replace i by c i * i.
Different entries may have different multipliers. -/
def scaledWeight (T : ℕ) (c : ℕ → ℕ) (i : ℕ) : ℕ :=
  if c i = 1 then i else T+2-i

def scaledSlot (T : ℕ) (c : ℕ → ℕ) (i : ℕ) : ℕ :=
  if c i = 1 then 2*i-1 else 2*(T+1-i)

lemma scaled_enough {T : ℕ} {c : ℕ → ℕ} (ht : 0 < T) (hc : c T = 1) :
    Enough T (scaledWeight T c) (Icc 1 T) := by
  intro k hk
  rw [Nat.card_Icc] at hk
  by_cases h0 : k = 0
  · omega
  by_cases h1 : k = 1
  · subst k
    exact card_pos.mpr ⟨T,mem_filter.mpr ⟨mem_Icc.mpr ⟨ht,le_rfl⟩,
      by simp [scaledWeight,hc]⟩⟩
  have hk2 : 2 ≤ k := by omega
  let B := (Icc 1 T).filter fun i => ¬ T ≤ k*scaledWeight T c i
  have hbound : B.card ≤ (Icc 1 (T-k)).card := by
    apply card_le_card_of_injOn (scaledSlot T c)
    · intro i hi
      obtain ⟨hi,hbad⟩ := mem_filter.mp hi
      obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
      have hw : 0 < scaledWeight T c i := by unfold scaledWeight; split <;> omega
      have hineq : k + 2*scaledWeight T c i ≤ k*scaledWeight T c i + 2 := by nlinarith
      apply mem_Icc.mpr
      have hs : 0 < scaledSlot T c i ∧ scaledSlot T c i < 2*scaledWeight T c i := by
        unfold scaledWeight scaledSlot
        split <;> omega
      omega
    · intro a ha b hb he
      have ha' := mem_Icc.mp (mem_filter.mp ha).1
      have hb' := mem_Icc.mp (mem_filter.mp hb).1
      change scaledSlot T c a = scaledSlot T c b at he
      unfold scaledSlot at he
      split_ifs at he <;> omega
  have he : ((Icc 1 T).filter (fun i => T ≤ k*scaledWeight T c i)).card + B.card =
      (Icc 1 T).card := card_filter_add_card_filter_not _
  rw [Nat.card_Icc] at hbound he
  omega

/-- Keep T fixed and require the product bound on each changed entry.
In particular, neither coprimality nor a bound on the number of changes
is required for this chain. -/
theorem chain_of_multipliers {T : ℕ} {c : ℕ → ℕ} (ht : 0 < T) (hc : c T = 1)
    (hp : ∀ i ∈ Icc 1 T, 0 < c i)
    (hb : ∀ i ∈ Icc 1 T, c i ≠ 1 → 2*c i*(T+1-i) ≤ T) :
    Chain (fun i : ℕ => (c i:ℝ)*i) (fun i => (c i:ℤ)-1) (Icc 1 T) := by
  apply chain_of_weights ht (scaled_enough ht hc)
  · intro i hi
    have hi' := (mem_Icc.mp hi).1
    have hc' := hp i hi
    positivity
  · intro i hi
    have := hp i hi
    omega
  · intro i hi
    obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
    unfold scaledWeight
    split
    · rename_i h
      simp [h]
    · rename_i h
      have hbound := hb i hi h
      have hcast : 2*(c i:ℝ)*(T+1-i:ℝ) ≤ T := by
        rw [show (T+1-i:ℝ) = ↑(T+1-i:ℕ) by rw [Nat.cast_sub (by omega : i ≤ T+1)]; push_cast; rfl]
        exact_mod_cast hbound
      rw [Nat.cast_sub (by omega : i ≤ T+2)]
      push_cast
      linarith
  · intro i hi
    have hle : (i:ℝ) ≤ T := by exact_mod_cast (mem_Icc.mp hi).2
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) (c i))]

open Obstruction

theorem chain_of_admissible {N : ℕ} {H : Finset ℕ} (h : Admissible N H) :
    Chain (fun v : ℕ => (v:ℝ)) (label (N-1)) (race N H) := by
  obtain ⟨hc,_,hcore,_⟩ := sizes h
  have hn := h.size
  have hne := h.even
  apply chain_of_bands
  refine ⟨hc, mem_union_left _ (mem_sdiff.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩), ?_⟩
  · intro ht
    have := h.shared _ ht
    omega
  · intro v hv
    rcases mem_union.mp hv with hv | hv
    · left
      have := hcore _ hv
      omega
    · right
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
      have hh := h.high _ ha
      have he := h.shared _ ha
      refine ⟨?_,by omega, dvd_mul_right _ _⟩
      by_contra! hlow
      have hc' : IsCoprime ((↑(a-1:ℕ)):ℤ) (a:ℤ) := by
        refine ⟨-1,1,?_⟩
        rw [Nat.cast_sub (by omega : 1 ≤ a)]
        push_cast
        ring
      exact h.gap a ha (a-1) (by omega) (by omega) hc'

end

end RunnerWeights
