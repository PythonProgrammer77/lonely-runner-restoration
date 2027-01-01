import Obstruction

/-!
A second obstruction from the same examples. Delete one of the doubled
speeds and project the other runners' clear times onto the deleted
runner's circle. This shadow has length strictly less than 2/N.
-/

namespace RunnerShadow

open Obstruction Restoration Finset MeasureTheory

noncomputable section

/-- Use centered representatives of the projected positions. -/
def shadow (N : ℕ) (V : Finset ℕ) (x : ℕ) : Set ℝ :=
  {y | ∃ t : ℝ, Clears N (V.erase x) t ∧ y = t*x - round (t*x)}

lemma one_turn (t : ℝ) (v : ℕ) :
    (Int.fract t * (v:ℝ) : UnitAddCircle) = (t * (v:ℝ) : UnitAddCircle) := by
  rw [mul_comm, mul_comm t, ← nsmul_eq_mul, ← nsmul_eq_mul, AddCircle.coe_nsmul,
      AddCircle.coe_nsmul, AddCircle.coe_fract]

lemma continuous_phase (v : ℕ) :
    Continuous (fun t : ℝ => dist (t*(v:ℝ) : UnitAddCircle) 0) :=
  ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_id.mul continuous_const)).dist continuous_const

/-- Having a large enough shadow is sufficient. Compactness is important
because the hypothesis permits equality at 2/N. -/
theorem of_large_shadow {N x : ℕ} {V : Finset ℕ} (hN : 0 < N)
    (h : ENNReal.ofReal (2/(N:ℝ)) ≤ volume (shadow N V x)) :
    ∃ t : ℝ, 0 ≤ t ∧ Clears N V t := by
  let S := Set.Icc (0:ℝ) 1 ∩ {t | Clears N (V.erase x) t}
  have hc : IsCompact S := by
    apply isCompact_Icc.inter_right
    simp only [Clears,Far,Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_phase v)
  have ht (t : ℝ) (hs : Clears N (V.erase x) t) : Int.fract t ∈ S := by
    refine ⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,fun v hv => ?_⟩
    unfold Far
    rw [one_turn]
    exact hs _ hv
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  have hne : S.Nonempty := by
    by_contra he
    have hempty : shadow N V x = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨t,hs,_⟩
      exact he ⟨_,ht t hs⟩
    rw [hempty,measure_empty] at h
    exact (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2/(N:ℝ))).not_ge h
  obtain ⟨t,hmem,hm⟩ := hc.exists_isMaxOn hne (continuous_phase x).continuousOn
  let D := dist (t*(x:ℝ) : UnitAddCircle) 0
  have hd : shadow N V x ⊆ Set.Icc (-D) D := by
    rintro _ ⟨s,hs,rfl⟩
    have he : dist (Int.fract s * (x:ℝ) : UnitAddCircle) 0 ≤ D := hm (ht s hs)
    rw [one_turn,dist_zero_right,AddCircle.norm_eq,inv_one,one_mul,mul_one] at he
    exact abs_le.mp he
  have hle := h.trans (measure_mono hd)
  rw [Real.volume_Icc] at hle
  have hfar : 1/(N:ℝ) ≤ D := by
    by_contra! hbad
    apply hle.not_gt
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity),show (2:ℝ)/N = 2*(1/N) by ring]
    linarith
  refine ⟨t,hmem.1.1,fun v hv => ?_⟩
  by_cases he : v = x
  · subst v; exact hfar
  exact hmem.2 v (mem_erase.mpr ⟨he,hv⟩)

def radius (N h : ℕ) : ℝ := (2*((N:ℝ)-h)/N) / (2*((N:ℝ)-h)+1)

def grid (N : ℕ) : Set ℝ := Set.range (fun k : ℤ => (k:ℝ)/N)

lemma radius_lt {N h : ℕ} (hh : h < N) : radius N h < 1/(N:ℝ) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hd : 0 < (N:ℝ)-h := sub_pos.mpr (by exact_mod_cast hh)
  unfold radius
  rw [div_lt_iff₀ (by positivity)]
  field_simp
  linarith

lemma core_mem {N h v : ℕ} {H : Finset ℕ} (ha : Admissible N H)
    (hh : h ∈ H) (hv : v ∈ core N H) : v ∈ (race N H).erase (2*h) := by
  have hv' := (mem_Ico.mp (mem_sdiff.mp hv).1).2
  have hh' := (ha.high h hh).1
  exact mem_erase.mpr ⟨by omega,mem_union_left _ hv⟩

/-- A missing original speed h that is too close to an integer forces
the doubled phase into an arc shorter than the forbidden arc. -/
lemma small_arc {N h : ℕ} {H : Finset ℕ} {t : ℝ} {k : ℤ}
    (ha : Admissible N H) (hh : h ∈ H) (ht : Clears N ((race N H).erase (2*h)) t)
    (he : |t*h-k| < 1/(N:ℝ)) : 2*|t*h-k| ≤ radius N h := by
  have hn := ha.size
  have hh' := ha.high h hh
  have hpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hd : 0 < (N:ℝ)-h := sub_pos.mpr (by exact_mod_cast hh'.2)
  have aux (s : ℝ) (hs : Clears N ((race N H).erase (2*h)) s) (j : ℤ)
      (hnear : |s*h-j| < 1/(N:ℝ)) (hl : 0 ≤ s*h-j) : 2*(s*h-j) ≤ radius N h := by
    have hc (v : ℕ) (hv : 0 < v) (hw : 2*v ≤ h) : Far (1/(N:ℝ)) (s*v) := by
      apply hs v (core_mem ha hh _)
      exact mem_sdiff.mpr ⟨mem_Ico.mpr ⟨hv,by omega⟩, fun h' => by have := ha.high v h'; omega⟩
    have hu (v : ℕ) (hv : 0 < v) (hw : v < N) (hp : IsCoprime (v:ℤ) (h:ℤ)) :
        Far (1/(N:ℝ)) (s*v) := by
      apply hs v (core_mem ha hh _)
      exact mem_sdiff.mpr ⟨mem_Ico.mpr ⟨hv,hw⟩,
        fun h' => even_conflict (ha.shared v h') (ha.shared h hh) hp⟩
    obtain ⟨w,hw,_,_,hcp,hbound,_⟩ :=
      inverse_bound (by omega : 1 < h) hh'.2.le hc hu hnear
    have hw' : 2*(N-h) < w := lt_of_not_ge (fun hle => ha.gap h hh w hw hle hcp)
    have hw'' : 2*((N:ℝ)-h)+1 ≤ w := by
      rw [← Nat.cast_sub hh'.2.le]
      exact_mod_cast hw'
    unfold radius
    rw [le_div_iff₀ (by positivity), mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_left hw'' hl,hbound]
  rcases le_total 0 (t*h-k) with hle|hle
  · rw [abs_of_nonneg hle]
    exact aux t ht k he hle
  · have hneg : -t*(h:ℝ) - ↑(-k) = -(t*h-k) := by push_cast; ring
    have hs := aux (-t) (clears_neg ht) (-k) (by rwa [hneg,abs_neg]) (by rw [hneg]; linarith)
    rwa [abs_of_nonpos hle,← hneg]

lemma full_grid {N x : ℕ} {H : Finset ℕ} {t : ℝ} (ha : Admissible N H)
    (ht : Clears N (race N H) t) : t*x - ↑(round (t*x)) ∈ grid N := by
  have hn := ha.size
  obtain ⟨w,_,hw,_,i,j,hi,hj⟩ := opposite_contacts (by omega) (fill_all ha ht)
  rw [Nat.cast_sub hw.le] at hj
  have hmul : t*N = (↑(i+j+1:ℤ):ℝ) := by push_cast; linarith only [hi,hj]
  let r := round (t*x)
  refine ⟨(i+j+1)*x-r*N, ?_⟩
  change (↑((i+j+1)*x-r*N:ℤ):ℝ)/N = t*x-r
  rw [div_eq_iff (by exact_mod_cast (show N ≠ 0 by omega) : (N:ℝ) ≠ 0),
    Int.cast_sub,Int.cast_mul,Int.cast_mul,← hmul]
  push_cast
  ring

lemma grid_point {N h : ℕ} {H : Finset ℕ} {t : ℝ}
    (ha : Admissible N H) (hh : h ∈ H) (ht : Clears N ((race N H).erase (2*h)) t)
    (he : Far (1/(N:ℝ)) (t*h)) :
    t*(↑(2*h:ℕ):ℝ) - ↑(round (t*(↑(2*h:ℕ):ℝ))) ∈ grid N := by
  have hn := ha.size
  have ha' : Admissible N (H.erase h) :=
    ⟨hn,ha.even,fun v hv => ha.high v (mem_of_mem_erase hv),
       fun v hv => ha.shared v (mem_of_mem_erase hv),
       fun v hv => ha.gap v (mem_of_mem_erase hv)⟩
  have ht' : Clears N (race N (H.erase h)) t := by
    intro v hv
    rcases mem_union.mp hv with hv|hv
    · by_cases e : v = h
      · subst v; exact he
      apply ht v (core_mem ha hh _)
      obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
      exact mem_sdiff.mpr ⟨hv,fun h' => hv' (mem_erase.mpr ⟨e,h'⟩)⟩
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      obtain ⟨hne,hu⟩ := mem_erase.mp hu
      exact ht _ (mem_erase.mpr ⟨by omega,mem_union_right _ (mem_image.mpr ⟨u,hu,rfl⟩)⟩)
  exact full_grid ha' ht'

theorem shadow_subset {N h : ℕ} {H : Finset ℕ} (ha : Admissible N H) (hh : h ∈ H) :
    shadow N (race N H) (2*h) ⊆ Set.Icc (-(radius N h)) (radius N h) ∪ grid N := by
  rintro _ ⟨t,ht,rfl⟩
  by_cases he : Far (1/(N:ℝ)) (t*h)
  · exact Or.inr (grid_point ha hh ht he)
  left
  rw [far_iff_round,not_le] at he
  apply abs_le.mp
  apply (round_le _ (2 * round (t*h))).trans
  push_cast
  rw [show t*(2*(h:ℝ))-2*round (t*h) = 2*(t*h-round (t*h)) by ring,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact small_arc ha hh ht he

theorem shadow_short {N h : ℕ} {H : Finset ℕ} (ha : Admissible N H) (hh : h ∈ H) :
    volume (shadow N (race N H) (2*h)) < ENNReal.ofReal (2/(N:ℝ)) := by
  have hz : volume (grid N) = 0 := (Set.countable_range _).measure_zero _
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := ha.size; omega)
  apply lt_of_le_of_lt (measure_mono (shadow_subset ha hh))
  apply lt_of_le_of_lt (measure_union_le _ _)
  rw [hz,add_zero,Real.volume_Icc,ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  rw [show (2:ℝ)/N = 2*(1/N) by ring]
  linarith [radius_lt (ha.high h hh).2]

theorem fastest_shadows (k : ℕ) :
    ∃ N : ℕ, ∃ A B : Finset ℕ, 4 ≤ N ∧ (A ∪ B).card = N-1 ∧ B.card = k ∧
      (∀ v ∈ A, 0 < v ∧ v < N) ∧ (∀ v ∈ B, N < v) ∧
      Clears N (A ∪ B) (1/N) ∧
      ∀ x ∈ B, volume (shadow N (A ∪ B) x) < ENNReal.ofReal (2/(N:ℝ)) := by
  obtain ⟨N,H,hk,ha⟩ := arbitrarily_many k
  obtain ⟨hc,hb,hl,hu⟩ := sizes ha
  refine ⟨N,core N H,H.image (2 * ·),ha.size,hc,hb.trans hk,hl,hu,race_clear ha,?_⟩
  intro x hx
  obtain ⟨h,hh,rfl⟩ := mem_image.mp hx
  exact shadow_short ha hh

/-- Beyond the doubled entries, deleting the original speed N−1
allows the whole interval from 1/N through 1/(N−1). -/
lemma clear_segment {N : ℕ} {H : Finset ℕ} {t : ℝ}
    (ha : Admissible N H) (hl : 1/(N:ℝ) ≤ t) (hu : t ≤ 1/((N:ℝ)-1)) :
    Clears N ((race N H).erase (N-1)) t := by
  have hn := ha.size
  have hn' : (4:ℝ) ≤ N := by exact_mod_cast hn
  have hp : (0:ℝ) < N := by linarith
  have hm : (0:ℝ) < (N:ℝ)-1 := by linarith
  have hr : 0 < 1/(N:ℝ) := by positivity
  have hg := one_div_le_one_div_of_le hm (by linarith : (N:ℝ)-1 ≤ N)
  intro v hv
  obtain ⟨hne,hv⟩ := mem_erase.mp hv
  have h1 := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) v)
  have h2 := (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) v))
  rw [div_mul_eq_mul_div,one_mul] at h1 h2
  rcases mem_union.mp hv with h|h
  · have hi := mem_Ico.mp (mem_sdiff.mp h).1
    have hv1 : (1:ℝ) ≤ v := by exact_mod_cast hi.1
    have hv2 : (v:ℝ)+2 ≤ N := by exact_mod_cast (by omega : v+2 ≤ N)
    apply far_of_lap (j := 0) hr
    simp only [Lap,Int.cast_zero,zero_add]
    refine ⟨(div_le_div_of_nonneg_right hv1 hp.le).trans h1,h2.trans ?_⟩
    apply le_trans _ (sub_le_sub_left hg 1)
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hm]
    linarith
  · obtain ⟨a,hha,rfl⟩ := mem_image.mp h
    have hi := ha.high a hha
    have he := ha.even
    have he' := ha.shared a hha
    have hv1 : (N:ℝ)+1 ≤ ↑(2*a) := by exact_mod_cast hi.1
    have hv2 : (↑(2*a):ℝ)+3 ≤ 2*N := by exact_mod_cast (by omega : 2*a+3 ≤ 2*N)
    apply far_of_lap (j := 1) hr
    rw [Lap,Int.cast_one]
    refine ⟨le_trans ?_ h1,h2.trans ?_⟩
    · rw [le_div_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
      linarith
    · apply le_trans _ (sub_le_sub_left hg (1+1))
      rw [le_sub_iff_add_le,← add_div,div_le_iff₀ hm]
      linarith

theorem next_arc {N : ℕ} {H : Finset ℕ} (ha : Admissible N H) :
    Set.Icc (-(1/(N:ℝ))) (1/N) ⊆ shadow N (race N H) (N-1) := by
  have hn := ha.size
  have hn' : (4:ℝ) ≤ N := by exact_mod_cast hn
  have hp : (0:ℝ) < N := by linarith
  have hm : (0:ℝ) < (N:ℝ)-1 := by linarith
  have hr : 1/(N:ℝ) < 1/2 := by rw [div_lt_iff₀ hp]; linarith
  intro y hy
  obtain ⟨hl,hu⟩ := Set.mem_Icc.mp hy
  let t := (1-|y|)/((N:ℝ)-1)
  have ht : Clears N ((race N H).erase (N-1)) t := by
    apply clear_segment ha
    · unfold t
      rw [le_div_iff₀ hm, mul_sub, div_mul_cancel₀ _ hp.ne']
      linarith [abs_le.mpr (show -(1/(N:ℝ)) ≤ y ∧ y ≤ 1/N from ⟨hl,hu⟩)]
    · exact div_le_div_of_nonneg_right (sub_le_self _ (abs_nonneg _)) hm.le
  have he : t*(↑(N-1:ℕ):ℝ) = 1-|y| := by
    rw [Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one]
    exact div_mul_cancel₀ _ hm.ne'
  rcases le_total y 0 with h|h
  · refine ⟨t,ht,?_⟩
    rw [he,abs_of_nonpos h,show round (1 - -y) = 1 by
      rw [round_eq_iff,Set.mem_Ico,Int.cast_one]; constructor <;> linarith]
    push_cast
    ring
  · refine ⟨-t,clears_neg ht,?_⟩
    rw [neg_mul,he,abs_of_nonneg h,show round (-(1-y)) = -1 by
      rw [round_eq_iff,Set.mem_Ico,Int.cast_neg,Int.cast_one]; constructor <;> linarith]
    push_cast
    ring

theorem next_shadow {N : ℕ} {H : Finset ℕ} (ha : Admissible N H) :
    volume (shadow N (race N H) (N-1)) = ENNReal.ofReal (2/(N:ℝ)) := by
  have hlen : volume (Set.Icc (-(1/(N:ℝ))) (1/N)) = ENNReal.ofReal (2/(N:ℝ)) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  apply le_antisymm
  · have hsub : shadow N (race N H) (N-1) ⊆
        Set.Icc (-(1/(N:ℝ))) (1/N) ∪ grid N := by
      rintro y ⟨t,h,e⟩
      by_cases hy : |y| ≤ 1/(N:ℝ)
      · exact Or.inl (abs_le.mp hy)
      right
      rw [e]
      apply full_grid ha
      intro v hv
      by_cases he : v = N-1
      · rw [he,far_iff_round,← e]
        exact le_of_not_ge hy
      exact h v (mem_erase.mpr ⟨he,hv⟩)
    have hz : volume (grid N) = 0 := (Set.countable_range _).measure_zero _
    apply le_trans (measure_mono hsub)
    apply le_trans (measure_union_le _ _)
    rw [hz,add_zero,hlen]
  · exact hlen.ge.trans (measure_mono (next_arc ha))

end

end RunnerShadow
