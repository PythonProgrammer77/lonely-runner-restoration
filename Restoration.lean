import Mathlib

/-!
A test for restoring a deleted runner and restrictions on a failed restoration.

The letter x denotes the deleted positive speed. The remaining speeds W clear
a stronger radius R at s. The target radius is r. A lap is the unit interval
between two consecutive integers before taking the quotient.
-/

namespace Restoration

noncomputable section

def Far (r y : ℝ) : Prop := r ≤ dist (y : UnitAddCircle) 0

def Clear (r : ℝ) (W : Finset ℝ) (s : ℝ) : Prop :=
  ∀ w ∈ W, Far r (s*w)

def Lap (r y : ℝ) (j : ℤ) : Prop := (j : ℝ) + r ≤ y ∧ y ≤ j + 1 - r

lemma far_iff_round (r y : ℝ) :
    Far r y ↔ r ≤ |y - round y| := by
  simp only [Far, dist_zero_right, AddCircle.norm_eq, inv_one, one_mul, mul_one]

lemma far_iff_lap (r y : ℝ) : Far r y ↔ Lap r y ⌊y⌋ := by
  rw [far_iff_round, abs_sub_round_eq_min, le_min_iff]
  unfold Int.fract Lap
  constructor <;> rintro ⟨h, g⟩ <;> constructor <;> linarith

lemma floor_of_lap {r y : ℝ} {j : ℤ} (hr : 0 < r) (h : Lap r y j) : ⌊y⌋ = j := by
  exact Int.floor_eq_iff.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

lemma far_of_lap {r y : ℝ} {j : ℤ} (hr : 0 < r) (h : Lap r y j) : Far r y := by
  rwa [far_iff_lap, floor_of_lap hr h]

lemma far_mono {r R y : ℝ} (h : r ≤ R) (hy : Far R y) : Far r y :=
  h.trans hy

lemma clear_insert {r x t : ℝ} {W : Finset ℝ} :
    Clear r (insert x W) t ↔ Far r (t*x) ∧ Clear r W t := by
  simp only [Clear, Finset.forall_mem_insert]

lemma boundary {r x : ℝ} (hr : 0 < r) (hh : r ≤ 1/2) (hx : 0 < x) (k : ℤ) :
    Far r (((k-r)/x)*x) ∧ Far r (((k+r)/x)*x) := by
  rw [div_mul_cancel₀ _ hx.ne', div_mul_cancel₀ _ hx.ne']
  constructor
  · apply far_of_lap (j := k - 1) hr
    unfold Lap
    push_cast
    constructor <;> linarith
  · apply far_of_lap (j := k) hr
    exact ⟨le_rfl, by linarith⟩

lemma restore_right (N : ℕ) (hN : 3 ≤ N) (x s : ℝ) (hx : 0 < x)
    (k : ℤ) (hk : |s*x-k| < 1/(N:ℝ)) :
    s < (k + 1/(N:ℝ))/x ∧ 1/(N:ℝ) ≤ dist ((((k + 1/(N:ℝ))/x)*x : ℝ) : UnitAddCircle) 0 := by
  have hn : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < N := by linarith
  exact ⟨(lt_div_iff₀ hx).mpr (by linarith [(abs_lt.mp hk).2]),
    (boundary (by positivity) (by rw [div_le_iff₀ hp]; linarith) hx k).2⟩

/-- A restoration stays inside the same weak lap of each remaining speed. -/
def Restores (W : Finset ℝ) (x r s t : ℝ) : Prop :=
  Far r (t*x) ∧ ∀ w ∈ W, Lap r (t*w) ⌊s*w⌋

lemma restored_clear {W : Finset ℝ} {x r s t : ℝ} (hr : 0 < r)
    (h : Restores W x r s t) : Clear r (insert x W) t :=
  clear_insert.mpr ⟨h.1, fun w hw => far_of_lap hr (h.2 w hw)⟩

lemma lap_between {u v y r : ℝ} {j : ℤ} (hu : Lap r u j) (hv : Lap r v j)
    (h : u ≤ y ∧ y ≤ v) : Lap r y j := ⟨hu.1.trans h.1, h.2.trans hv.2⟩

/-- Exact endpoint test at any fixed clear point s, with no integrality assumption. -/
theorem restore_iff {W : Finset ℝ} {x r s : ℝ} (hx : 0 < x)
    (hp : ∀ w ∈ W, 0 < w) (hr : 0 < r) (hh : r ≤ 1/2) (hs : Clear r W s) :
    (∃ t, Restores W x r s t) ↔
      Far r (s*x) ∨ Restores W x r s ((round (s*x) - r)/x) ∨
      Restores W x r s ((round (s*x) + r)/x) := by
  let k := round (s*x)
  constructor
  · rintro ⟨t, ht⟩
    by_cases hv : Far r (s*x)
    · exact Or.inl hv
    right
    have hsk : |s*x-k| < r := lt_of_not_ge (mt (far_iff_round _ _).mpr hv)
    have htk := ((far_iff_round _ _).mp ht.1).trans (round_le (t*x) k)
    rcases le_abs.mp htk with h | h
    · right
      refine ⟨(boundary hr hh hx k).2, fun w hw => ?_⟩
      have hs' : s ≤ (k+r)/x := (le_div_iff₀ hx).mpr (by linarith [(abs_lt.mp hsk).2])
      have ht' : (k+r)/x ≤ t := (div_le_iff₀ hx).mpr (by linarith)
      exact lap_between ((far_iff_lap _ _).mp (hs w hw)) (ht.2 w hw)
        ⟨mul_le_mul_of_nonneg_right hs' (hp w hw).le,
         mul_le_mul_of_nonneg_right ht' (hp w hw).le⟩
    · left
      refine ⟨(boundary hr hh hx k).1, fun w hw => ?_⟩
      have hs' : (k-r)/x ≤ s := (div_le_iff₀ hx).mpr (by linarith [(abs_lt.mp hsk).1])
      have ht' : t ≤ (k-r)/x := (le_div_iff₀ hx).mpr (by linarith)
      exact lap_between (ht.2 w hw) ((far_iff_lap _ _).mp (hs w hw))
        ⟨mul_le_mul_of_nonneg_right ht' (hp w hw).le,
         mul_le_mul_of_nonneg_right hs' (hp w hw).le⟩
  · rintro (h | h | h)
    · exact ⟨s, h, fun w hw => (far_iff_lap _ _).mp (hs w hw)⟩
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩

/-- A strong time may be taken at a left endpoint without changing any lap. -/
theorem reduce_start {W : Finset ℝ} {x r R : ℝ} (hne : W.Nonempty)
    (hp : ∀ w ∈ W, 0 < w) (hR : 0 < R) :
    (∃ s t, Clear R W s ∧ Restores W x r s t) ↔
      ∃ v ∈ W, ∃ j : ℤ, Clear R W ((j+R)/v) ∧
        ∃ t, Restores W x r ((j+R)/v) t := by
  constructor
  · rintro ⟨s, t, hs, ht⟩
    let L (w : ℝ) := (⌊s*w⌋ + R)/w
    obtain ⟨v, hv, hmax⟩ := W.exists_max_image L hne
    have hle : L v ≤ s := (div_le_iff₀ (hp v hv)).mpr ((far_iff_lap _ _).mp (hs v hv)).1
    have hnew (w : ℝ) (hw : w ∈ W) : Lap R (L v * w) ⌊s*w⌋ :=
      ⟨(div_le_iff₀ (hp w hw)).mp (hmax w hw),
        (mul_le_mul_of_nonneg_right hle (hp w hw).le).trans ((far_iff_lap _ _).mp (hs w hw)).2⟩
    refine ⟨v, hv, ⌊s*v⌋, fun w hw => far_of_lap hR (hnew w hw), t, ht.1, ?_⟩
    intro w hw
    change Lap r (t*w) ⌊L v * w⌋
    rw [floor_of_lap hR (hnew w hw)]
    exact ht.2 w hw
  · rintro ⟨v, _, j, hs, t, ht⟩
    exact ⟨_, t, hs, ht⟩

/-- Both ends of a failed restoration give strict inequalities in opposite
directions. The integers i and j are the left and right lap boundaries. -/
theorem barriers {W : Finset ℝ} {x r R s : ℝ}
    (hx : 0 < x) (hp : ∀ w ∈ W, 0 < w)
    (hr : 0 < r) (hh : r ≤ 1/2) (hg : r < R)
    (hs : Clear R W s) (hf : ¬ ∃ t, Restores W x r s t) :
    ∃ a ∈ W, ∃ b ∈ W, ∃ i j k : ℤ,
      |s*x-k| < r ∧ (i:ℝ)+R ≤ s*a ∧ s*b ≤ (j:ℝ)-R ∧
      (k-r)*a < (i+r)*x ∧ (j-r)*x < (k+r)*b := by
  have hweak : Clear r W s := fun w hw => far_mono hg.le (hs w hw)
  have hbad := mt (restore_iff hx hp hr hh hweak).mpr hf
  rw [not_or, not_or] at hbad
  let k := round (s*x)
  have hsk : |s*x-k| < r := lt_of_not_ge (mt (far_iff_round _ _).mpr hbad.1)
  have hl : (k-r)/x < s := (div_lt_iff₀ hx).mpr (by linarith [(abs_lt.mp hsk).1])
  have hu : s < (k+r)/x := (lt_div_iff₀ hx).mpr (by linarith [(abs_lt.mp hsk).2])
  have hleft : ¬ ∀ w ∈ W, Lap r ((k-r)/x*w) ⌊s*w⌋ :=
    fun h => hbad.2.1 ⟨(boundary hr hh hx k).1, h⟩
  have hright : ¬ ∀ w ∈ W, Lap r ((k+r)/x*w) ⌊s*w⌋ :=
    fun h => hbad.2.2 ⟨(boundary hr hh hx k).2, h⟩
  obtain ⟨a, ha'⟩ := not_forall.mp hleft
  obtain ⟨b, hb'⟩ := not_forall.mp hright
  obtain ⟨ha, hla⟩ := Classical.not_imp.mp ha'
  obtain ⟨hb, hub⟩ := Classical.not_imp.mp hb'
  have haS := (far_iff_lap _ _).mp (hs a ha)
  have hbS := (far_iff_lap _ _).mp (hs b hb)
  have haL : (k-r)/x*a < (⌊s*a⌋:ℝ)+r := by
    apply lt_of_not_ge
    exact fun h => hla ⟨h, by linarith [mul_lt_mul_of_pos_right hl (hp a ha), haS.2]⟩
  have hbU : (⌊s*b⌋:ℝ)+1-r < (k+r)/x*b := by
    apply lt_of_not_ge
    exact fun h => hub ⟨by linarith [mul_lt_mul_of_pos_right hu (hp b hb), hbS.1], h⟩
  rw [div_mul_eq_mul_div] at haL hbU
  refine ⟨a, ha, b, hb, ⌊s*a⌋, ⌊s*b⌋+1, k, hsk, haS.1, ?_, (div_lt_iff₀ hx).mp haL, ?_⟩
  · push_cast
    exact hbS.2
  · push_cast
    exact (lt_div_iff₀ hx).mp hbU

/-- The determinant is trapped in a short interval. -/
theorem determinant_window {W : Finset ℝ} {x r R s : ℝ}
    (hx : 0 < x) (hp : ∀ w ∈ W, 0 < w)
    (hr : 0 < r) (hh : r ≤ 1/2) (hg : r < R)
    (hs : Clear R W s) (hf : ¬ ∃ t, Restores W x r s t) :
    ∃ a ∈ W, ∃ b ∈ W, ∃ i j : ℤ,
      R*(a+b) ≤ a*j-b*i ∧ (a*j-b*i)*x < r*((a+b)*x+2*a*b) := by
  obtain ⟨a, ha, b, hb, i, j, k, _, h1, h2, h3, h4⟩ :=
    barriers hx hp hr hh hg hs hf
  have pa := hp a ha
  have pb := hp b hb
  refine ⟨a, ha, b, hb, i, j, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right h1 pb.le, mul_le_mul_of_nonneg_right h2 pa.le]
  · linarith only [mul_lt_mul_of_pos_right h3 pb, mul_lt_mul_of_pos_right h4 pa]

/-- If no pair has room for its determinant, the deleted speed can be restored. -/
theorem pair_test {W : Finset ℝ} {x r R s : ℝ}
    (hx : 0 < x) (hp : ∀ w ∈ W, 0 < w)
    (hr : 0 < r) (hh : r ≤ 1/2) (hg : r < R) (hs : Clear R W s)
    (htest : ∀ a ∈ W, ∀ b ∈ W, ∀ i j : ℤ,
      R*(a+b) ≤ a*j-b*i → r*((a+b)*x+2*a*b) ≤ (a*j-b*i)*x) :
    ∃ t, Clear r (insert x W) t := by
  suffices ∃ t, Restores W x r s t from
    this.imp fun _ ht => restored_clear hr ht
  by_contra hf
  obtain ⟨a, ha, b, hb, i, j, hlo, hhi⟩ := determinant_window hx hp hr hh hg hs hf
  exact hhi.not_ge (htest a ha b hb i j hlo)

lemma large_ratio (m : ℕ) (hm : 2 ≤ m) (x : ℝ) (W : Finset ℝ) (hx : 0 < x)
    (hg : ∀ w ∈ W, 0 < w ∧ m*w ≤ x)
    (hs : ∃ s : ℝ, ∀ w ∈ W, 1/(m:ℝ) ≤ dist ((s*w : ℝ) : UnitAddCircle) 0) :
    ∃ t : ℝ, ∀ v ∈ insert x W, 1/((m:ℝ)+1) ≤ dist ((t*v : ℝ) : UnitAddCircle) 0 := by
  obtain ⟨s, hs⟩ := hs
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hmp : (0 : ℝ) < m+1 := by linarith
  apply pair_test (r := 1/((m:ℝ)+1)) (R := 1/(m:ℝ)) (s := s)
    hx (fun w hw => (hg w hw).1) (by positivity)
    (by rw [div_le_iff₀ hmp]; linarith) (one_div_lt_one_div_of_lt hm0 (by linarith)) hs
  intro a ha b hb i j hlo
  have pa := (hg a ha).1
  have pb := (hg b hb).1
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hm0] at hlo
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hmp]
  have h1 := mul_le_mul_of_nonneg_right hlo hx.le
  have h2 := mul_le_mul_of_nonneg_right (hg a ha).2 pb.le
  have h3 := mul_le_mul_of_nonneg_right (hg b hb).2 pa.le
  apply le_of_mul_le_mul_right _ hm0
  linarith only [h1, h2, h3, mul_le_mul_of_nonneg_right h1 hm0.le]

end

end Restoration
