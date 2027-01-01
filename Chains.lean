import Restoration

/-!
At a fixed choice of laps, feasibility is a family of two-speed
inequalities. A compatible chain uses one choice of laps for all stages.
-/

namespace RunnerChains

open Restoration Finset

noncomputable section

variable {ι : Type*} [DecidableEq ι]

def PairOK (v : ι → ℝ) (L : ι → ℤ) (r : ℝ) (a b : ι) : Prop :=
  r * (v a + v b) ≤ v a * (L b + 1) - v b * L a

def Fits (v : ι → ℝ) (L : ι → ℤ) (S : Finset ι) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, PairOK v L (1 / ((S.card:ℝ)+1)) a b

omit [DecidableEq ι] in
lemma pair_iff {v : ι → ℝ} {L : ι → ℤ} {r : ℝ} {a b : ι}
    (ha : 0 < v a) (hb : 0 < v b) :
    PairOK v L r a b ↔ ((L a:ℝ)+r)/v a ≤ ((L b:ℝ)+1-r)/v b := by
  rw [div_le_div_iff₀ ha hb]
  unfold PairOK
  constructor <;> intro h <;> linarith only [h]

omit [DecidableEq ι] in
theorem fits_iff {v : ι → ℝ} {L : ι → ℤ} {S : Finset ι} (hv : ∀ a ∈ S, 0 < v a) :
    Fits v L S ↔ ∃ t : ℝ, ∀ a ∈ S, Lap (1 / ((S.card:ℝ)+1)) (t*v a) (L a) := by
  constructor
  · intro h
    rcases S.eq_empty_or_nonempty with he | hn
    · exact ⟨0, by simp [he]⟩
    let r := 1 / ((S.card:ℝ)+1)
    let low (a : ι) := ((L a:ℝ)+r)/v a
    obtain ⟨a,ha,hmax⟩ := S.exists_max_image low hn
    refine ⟨low a, ?_⟩
    intro b hb
    exact ⟨(div_le_iff₀ (hv b hb)).mp (hmax b hb),
      (le_div_iff₀ (hv b hb)).mp ((pair_iff (hv a ha) (hv b hb)).mp (h a ha b hb))⟩
  · rintro ⟨t,ht⟩ a ha b hb
    exact (pair_iff (hv a ha) (hv b hb)).mpr
      (((div_le_iff₀ (hv a ha)).mpr (ht a ha).1).trans
        ((le_div_iff₀ (hv b hb)).mpr (ht b hb).2))

inductive Chain (v : ι → ℝ) (L : ι → ℤ) : Finset ι → Prop
  | empty : Chain v L ∅
  | step {S : Finset ι} (x : ι) (hx : x ∈ S) (ok : Fits v L S)
      (rest : Chain v L (S.erase x)) : Chain v L S

lemma Chain.fits {v : ι → ℝ} {L : ι → ℤ} {S : Finset ι}
    (hc : Chain v L S) : Fits v L S := by
  cases hc with
  | empty => simp [Fits]
  | step _ _ h _ => exact h

/-- A hardest pair at this node. Ties may be broken arbitrarily. -/
def Hardest (v : ι → ℝ) (L : ι → ℤ) (S : Finset ι) (x y : ι) : Prop :=
  ∀ k : ℕ, PairOK v L (1/((k:ℝ)+1)) x y →
    ∀ a ∈ S, ∀ b ∈ S, PairOK v L (1/((k:ℝ)+1)) a b

lemma swap_step {v : ι → ℝ} {L : ι → ℤ} {S : Finset ι} {x y z a : ι}
    (hz : z ∈ S) (ha : a ∈ S.erase z) (hx : x ∈ S.erase z) (hy : y ∈ S.erase z)
    (hh : Hardest v L S x y) (hok : Fits v L (S.erase z))
    (ht : Chain v L ((S.erase z).erase a)) : Chain v L (S.erase a) := by
  obtain ⟨haz,haS⟩ := mem_erase.mp ha
  refine .step z (mem_erase.mpr ⟨Ne.symm haz, hz⟩) ?_ ?_
  · intro b hb c hc
    have he : (S.erase a).card = (S.erase z).card := by
      rw [card_erase_of_mem haS, card_erase_of_mem hz]
    rw [he]
    exact hh _ (hok x hx y hy) b (mem_of_mem_erase hb) c (mem_of_mem_erase hc)
  · rwa [erase_right_comm]

/-- The next deletion can be restricted to the two endpoints of a hardest
pair. If neither was removed first, move the first deletion involving the
pair to the front, keeping all the intermediate sizes feasible. -/
theorem Chain.exchange {v : ι → ℝ} {L : ι → ℤ} {S : Finset ι} {x y : ι}
    (hc : Chain v L S) (hx : x ∈ S) (hy : y ∈ S) (hh : Hardest v L S x y) :
    Chain v L (S.erase x) ∨ Chain v L (S.erase y) := by
  induction hc with
  | empty => simp at hx
  | @step S z hz _ rest ih =>
    by_cases hzx : x = z
    · subst z; exact Or.inl rest
    by_cases hzy : y = z
    · subst z; exact Or.inr rest
    have hx' := mem_erase.mpr ⟨hzx,hx⟩
    have hy' := mem_erase.mpr ⟨hzy,hy⟩
    rcases ih hx' hy' (fun k h a ha b hb =>
      hh k h a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)) with h | h
    · exact Or.inl (swap_step hz hx' hx' hy' hh rest.fits h)
    · exact Or.inr (swap_step hz hy' hx' hy' hh rest.fits h)

lemma signed_distance (t u v r : ℝ) :
    Far r (t*|u-v|) ↔ r ≤ dist (↑(|t| * u) : UnitAddCircle) (↑(|t| * v)) := by
  have heq : abs (t * |u-v|) = abs (|t| * (u-v)) := by rw [abs_mul, abs_abs, abs_mul, abs_abs]
  unfold Far
  rw [dist_zero_right, dist_eq_norm, ← AddCircle.coe_sub, ← mul_sub]
  rcases abs_eq_abs.mp heq with h | h
  · rw [h]
  · rw [h, AddCircle.coe_neg, norm_neg]

/-- Retain all quantifiers of the chosen-runner problem. This equivalence
does not assume that a compatible ordering exists. -/
theorem lonely_iff_fits (n : ℕ) (speed : Fin n ↪ ℝ)
    (lonely : Fin n → ℝ → Prop)
    (lonely_def : ∀ r t, lonely r t ↔
      ∀ j : Fin n, j ≠ r →
        dist (t * speed r : UnitAddCircle) (t * speed j) ≥ 1 / n)
    (r : Fin n) :
    (∃ t ≥ 0, lonely r t) ↔
      ∃ L : Fin n → ℤ, Fits (fun i => |speed r - speed i|) L (univ.erase r) := by
  let v := fun i => |speed r - speed i|
  let S := univ.erase r
  have hv (a : Fin n) (ha : a ∈ S) : 0 < v a :=
    abs_pos.mpr (sub_ne_zero.mpr (speed.injective.ne (mem_erase.mp ha).1.symm))
  have hc : (S.card:ℝ)+1 = (n:ℝ) := by
    have hn : 0 < n := Nat.zero_le r.val |>.trans_lt r.isLt
    have he : S.card+1 = n := by
      rw [show S = univ.erase r from rfl, card_erase_of_mem (mem_univ r),
        card_univ, Fintype.card_fin]
      omega
    exact_mod_cast he
  constructor
  · rintro ⟨t,ht,hl⟩
    refine ⟨fun i => ⌊t*v i⌋, ?_⟩
    apply (fits_iff hv).mpr
    refine ⟨t, fun i hi => ?_⟩
    rw [hc, ← far_iff_lap]
    apply (signed_distance t (speed r) (speed i) _).mpr
    rw [abs_of_nonneg ht]
    exact (lonely_def r t).mp hl i (mem_erase.mp hi).1
  · rintro ⟨L,h⟩
    obtain ⟨t,ht⟩ := (fits_iff hv).mp h
    refine ⟨|t|, abs_nonneg _, (lonely_def r _).mpr ?_⟩
    intro i hi
    apply (signed_distance t (speed r) (speed i) _).mp
    have hti := ht i (mem_erase.mpr ⟨hi,mem_univ _⟩)
    rw [hc] at hti
    have hn : 0 < n := Nat.zero_le r.val |>.trans_lt r.isLt
    exact far_of_lap (by positivity) hti

/-- A compatible chain suffices for the full chosen-runner conclusion. -/
theorem lonely_of_chain (n : ℕ) (speed : Fin n ↪ ℝ)
    (lonely : Fin n → ℝ → Prop)
    (lonely_def : ∀ r t, lonely r t ↔
      ∀ j : Fin n, j ≠ r →
        dist (t * speed r : UnitAddCircle) (t * speed j) ≥ 1 / n)
    (r : Fin n) (L : Fin n → ℤ)
    (hc : Chain (fun i => |speed r - speed i|) L (univ.erase r)) :
    ∃ t ≥ 0, lonely r t :=
  (lonely_iff_fits n speed lonely lonely_def r).mpr ⟨L,hc.fits⟩

end

end RunnerChains
