import Restoration

/-!
An obstruction to any restoration rule restricted to a fixed number of
fastest speeds. The construction changes a consecutive set by doubling
selected entries. The argument for the holes is related to Goddyn and
Wong, Tight instances of the lonely runner, Theorem 3.1.
-/

namespace Obstruction

open Restoration Finset

noncomputable section

def Clears (N : ℕ) (V : Finset ℕ) (t : ℝ) : Prop :=
  ∀ v ∈ V, Far (1/(N:ℝ)) (t*v)

lemma far_int {r y : ℝ} (h : Far r y) (z : ℤ) : r ≤ |y - z| :=
  ((far_iff_round _ _).mp h).trans (round_le y z)

lemma far_neg {r y : ℝ} (h : Far r y) : Far r (-y) := by
  unfold Far at *
  simpa only [AddCircle.coe_neg, dist_zero_right, norm_neg] using h

lemma clears_neg {N : ℕ} {V : Finset ℕ} {t : ℝ} (h : Clears N V t) : Clears N V (-t) :=
  fun v hv => by rw [neg_mul]; exact far_neg (h v hv)

/-- A sufficiently close return at h is primitive if all speeds up to h/2 are clear. -/
lemma primitive_return {N h : ℕ} {k : ℤ} {t : ℝ}
    (hh : 0 < h)
    (hc : ∀ v : ℕ, 0 < v → 2*v ≤ h → Far (1/(N:ℝ)) (t*v))
    (he : |t*h-k| < 1/(N:ℝ)) : IsCoprime k (h:ℤ) := by
  let g := k.gcd (h:ℤ)
  have hg : 0 < g := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hh.ne')
  rw [Int.isCoprime_iff_gcd_eq_one]
  change g = 1
  by_contra hne
  have hg2 : 2 ≤ g := by omega
  obtain ⟨v, hv⟩ : g ∣ h := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right k h)
  obtain ⟨j, hj⟩ : (g : ℤ) ∣ k := Int.gcd_dvd_left k h
  have hv0 : 0 < v := Nat.pos_of_ne_zero (by intro hv0; simp [hv0] at hv; omega)
  have hv2 : 2*v ≤ h := hv.symm ▸ Nat.mul_le_mul_right v hg2
  have hvc := far_int (hc v hv0 hv2) j
  have hgr : (1:ℝ) ≤ g := by exact_mod_cast hg
  have eq : t*h-k = (g:ℝ)*(t*v-j) := by rw [hv, hj]; push_cast; ring
  rw [eq, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ g by positivity)] at he
  exact he.not_ge (hvc.trans (le_mul_of_one_le_left (abs_nonneg _) hgr))

/-- Choose the negative inverse of k modulo h in [d,d+h). -/
lemma negative_inverse {k : ℤ} {h : ℕ} (hh : 1 < h) (d : ℕ) (hp : IsCoprime k (h:ℤ)) :
    ∃ w : ℕ, d ≤ w ∧ w < d+h ∧ 0 < w ∧ IsCoprime (w:ℤ) (h:ℤ) ∧
      ∃ j : ℤ, (w:ℤ)*k + 1 = h*j := by
  obtain ⟨a, b, hab⟩ := hp
  let u := -a - d
  let w := (u % h + d).toNat
  have hp' : 0 < (h:ℤ) := by omega
  have hm := Int.emod_nonneg u hp'.ne'
  have hl := Int.emod_lt_of_pos u hp'
  have he : (w:ℤ) = u % h + d := by unfold w; omega
  let j := b - (u/h)*k
  have hw : (w:ℤ)*k + 1 = h*j := by
    have hrel : (w:ℤ) = -a - h*(u/h) := by
      have hu := Int.emod_add_mul_ediv u h
      have hu' : u = -a - d := rfl
      omega
    rw [hrel]
    unfold j
    linarith only [hab]
  have hc : IsCoprime (w:ℤ) (h:ℤ) := ⟨-k, j, by linarith only [hw]⟩
  have hw0 : 0 < w := by
    by_contra! hw'
    have h0 : w = 0 := by omega
    rw [h0, Nat.cast_zero] at hc
    have hu := Int.isUnit_iff.mp (hc.isUnit_of_dvd' (dvd_zero _) (dvd_refl _))
    omega
  exact ⟨w, by omega, by omega, hw0, hc, j, hw⟩

lemma inverse_bound {N h : ℕ} {k : ℤ} {t : ℝ}
    (hh : 1 < h) (hle : h ≤ N)
    (hc : ∀ v : ℕ, 0 < v → 2*v ≤ h → Far (1/(N:ℝ)) (t*v))
    (hu : ∀ v : ℕ, 0 < v → v < N → IsCoprime (v:ℤ) (h:ℤ) → Far (1/(N:ℝ)) (t*v))
    (he : |t*h-k| < 1/(N:ℝ)) :
    ∃ w : ℕ, N-h ≤ w ∧ w < N ∧ 0 < w ∧ IsCoprime (w:ℤ) (h:ℤ) ∧
      (t*h-k)*w ≤ ((N:ℝ)-h)/N ∧ ∃ j : ℤ, (w:ℤ)*k+1 = h*j := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hh' : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  obtain ⟨w, hd, hw, hw0, hp, j, hj⟩ :=
    negative_inverse hh (N-h) (primitive_return (by omega) hc he)
  rw [Nat.sub_add_cancel hle] at hw
  have hwr : (0:ℝ) < w := by exact_mod_cast hw0
  have hwN : (w:ℝ) < N := by exact_mod_cast hw
  have hj' : (w:ℝ)*k+1 = h*j := by exact_mod_cast hj
  have hw1 : (t*h-k)*w < 1 := by
    apply (mul_lt_mul_of_pos_right (abs_lt.mp he).2 hwr).trans
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ hn, one_mul]
    exact hwN
  have hclose := mul_le_mul_of_nonneg_left (far_int (hu w hw0 hw hp) j) hh'.le
  have hid : (h:ℝ)*(t*w-j) = (t*h-k)*w-1 := by linarith only [hj']
  rw [← abs_of_pos hh', ← abs_mul, hid, abs_of_neg (sub_neg.mpr hw1), abs_of_pos hh'] at hclose
  refine ⟨w, hd, hw, hw0, hp, ?_, j, hj⟩
  rw [sub_div, div_self hn.ne']
  linarith [show (h:ℝ)*(1/N) = h/N by ring]

/-- Doubling a hole forces the original speed to clear too, provided its
short interval has no unit modulo h and the needed other speeds are present. -/
theorem fill_hole {N h : ℕ} {V : Finset ℕ} {t : ℝ}
    (hh : 1 < h) (hle : h < N)
    (hc : ∀ v : ℕ, 0 < v → 2*v ≤ h → v ∈ V)
    (hu : ∀ v : ℕ, 0 < v → v < N → IsCoprime (v:ℤ) (h:ℤ) → v ∈ V)
    (hgap : ∀ v : ℕ, N-h ≤ v → v ≤ 2*(N-h) → ¬ IsCoprime (v:ℤ) (h:ℤ))
    (h2 : 2*h ∈ V) (ht : Clears N V t) : Far (1/(N:ℝ)) (t*h) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have aux (s : ℝ) (hs : Clears N V s) (k : ℤ) (hk : 0 ≤ s*h-k)
      (he : |s*h-k| < 1/(N:ℝ)) : False := by
    obtain ⟨w, hd, _, hw, hp, hbound, _⟩ :=
      inverse_bound hh hle.le (fun v hv he' => hs v (hc v hv he'))
        (fun v hv hv' hp' => hs v (hu v hv hv' hp')) he
    have hbase := far_int (hs _ h2) (2*k)
    push_cast at hbase
    rw [show s*(2*(h:ℝ))-2*k = 2*(s*h-k) by ring, abs_of_nonneg (by positivity)] at hbase
    have hprod := mul_le_mul_of_nonneg_right hbase (Nat.cast_nonneg (α := ℝ) w)
    rw [div_mul_eq_mul_div, one_mul] at hprod
    have hv : (w:ℝ)/N ≤ (2*((N:ℝ)-h))/N := by
      rw [mul_div_assoc]
      linarith only [hprod,hbound]
    have hwi := (div_le_div_iff_of_pos_right hn).mp hv
    apply hgap w hd _ hp
    rw [← Nat.cast_sub hle.le] at hwi
    exact_mod_cast hwi
  rw [far_iff_round]
  by_contra! he
  let k := round (t*h)
  rcases le_total 0 (t*h-k) with h | h
  · exact aux t ht k h he
  · apply aux (-t) (clears_neg ht) (-k)
    · push_cast
      linarith
    · rw [Int.cast_neg, neg_mul, ← neg_sub', abs_neg]
      exact he

/-- The complete interval of speeds forces two opposite contacts at units
modulo N. We use Dirichlet's theorem just to find the initial near return. -/
theorem opposite_contacts {N : ℕ} {t : ℝ} (hn : 2 ≤ N)
    (hall : ∀ v : ℕ, 0 < v → v < N → Far (1/(N:ℝ)) (t*v)) :
    ∃ w : ℕ, 0 < w ∧ w < N ∧ IsCoprime (w:ℤ) (N:ℤ) ∧
      ∃ i j : ℤ, t*w = (i:ℝ) + 1 - 1/N ∧ t*(↑(N-w) : ℝ) = (j:ℝ) + 1/N := by
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨u, hu, hul, hd⟩ := Real.exists_nat_abs_mul_sub_round_le t (n := N) (by omega)
  rw [mul_comm (u:ℝ)] at hd
  have hd' := hd.trans_lt (one_div_lt_one_div_of_lt hN (show (N:ℝ) < N+1 by linarith))
  have heu : u = N := by
    apply hul.eq_or_lt.resolve_right
    exact fun hlt => hd'.not_ge ((far_iff_round _ _).mp (hall u hu hlt))
  subst u
  let k := round (t*N)
  have aux (s : ℝ) (l : ℤ)
      (hs : ∀ v : ℕ, 0 < v → v < N → Far (1/(N:ℝ)) (s*v))
      (he : |s*N-l| < 1/(N:ℝ)) :
      s*N ≤ l ∧ ∃ w : ℕ, 0 < w ∧ w < N ∧ IsCoprime (w:ℤ) (N:ℤ) ∧
        ∃ j : ℤ, (w:ℤ)*l+1 = N*j := by
    obtain ⟨w, _, hw, hw0, hp, hwb, hj⟩ :=
      inverse_bound (N := N) (h := N) (by omega) le_rfl
        (fun v hv hv' => hs v hv (by omega)) (fun v hv hv' _ => hs v hv hv') he
    rw [sub_self, zero_div] at hwb
    exact ⟨sub_nonpos.mp (nonpos_of_mul_nonpos_left hwb (by positivity)), w, hw0, hw, hp, hj⟩
  obtain ⟨hk, w, hw0, hw, hp, j, hj⟩ := aux t k hall hd'
  have hk' := (aux (-t) (-k) (fun v hv hv' => by rw [neg_mul]; exact far_neg (hall v hv hv'))
    (by rw [Int.cast_neg, neg_mul, ← neg_sub', abs_neg]; exact hd')).1
  rw [neg_mul, Int.cast_neg, neg_le_neg_iff] at hk'
  have ht := hk.antisymm hk'
  have hj' : (w:ℝ)*k+1 = N*j := by exact_mod_cast hj
  have he : t*w = (j:ℝ) - 1/N := by
    apply mul_right_cancel₀ hN.ne'
    rw [sub_mul, div_mul_cancel₀ _ hN.ne']
    linarith only [hj', congrArg (fun y : ℝ => y*w) ht]
  refine ⟨w, hw0, hw, hp, j-1, k-j, ?_, ?_⟩
  · push_cast
    linarith
  · rw [Nat.cast_sub hw.le, mul_sub]
    push_cast
    linarith

/-- Replace the speeds in H by their doubles. -/
def core (N : ℕ) (H : Finset ℕ) := Ico 1 N \ H
def race (N : ℕ) (H : Finset ℕ) := core N H ∪ H.image (2 * ·)

/-- Conditions only on the holes, allowing any number of them. -/
structure Admissible (N : ℕ) (H : Finset ℕ) : Prop where
  size : 4 ≤ N
  even : 2 ∣ N
  high : ∀ h ∈ H, N < 2*h ∧ h < N
  shared : ∀ h ∈ H, 2 ∣ h
  gap : ∀ h ∈ H, ∀ v : ℕ, N-h ≤ v → v ≤ 2*(N-h) → ¬ IsCoprime (v:ℤ) (h:ℤ)

lemma even_conflict {v h : ℕ} (hv : 2 ∣ v) (hh : 2 ∣ h) :
    ¬ IsCoprime (v:ℤ) (h:ℤ) := by
  intro hcop
  have htwo := hcop.isUnit_of_dvd' (x := (2:ℤ)) (by exact_mod_cast hv) (by exact_mod_cast hh)
  norm_num [Int.isUnit_iff] at htwo

theorem fill_all {N : ℕ} {H : Finset ℕ} {t : ℝ} (ha : Admissible N H)
    (ht : Clears N (race N H) t) :
    ∀ v : ℕ, 0 < v → v < N → Far (1/(N:ℝ)) (t*v) := by
  intro v hv hv'
  have basic (u : ℕ) (hu : 0 < u) (hu' : u < N) (hno : u ∉ H) : u ∈ race N H :=
    mem_union_left _ (mem_sdiff.mpr ⟨mem_Ico.mpr ⟨hu, hu'⟩, hno⟩)
  by_cases h : v ∈ H
  · have hhi := ha.high v h
    apply fill_hole (by have := ha.size; omega) hv' _ _ (ha.gap v h) _ ht
    · intro u hu he
      exact basic u hu (by omega) (fun h' => by have := ha.high u h'; omega)
    · intro u hu hu' hp
      exact basic u hu hu' (fun h' => even_conflict (ha.shared u h') (ha.shared v h) hp)
    · exact mem_union_right _ (mem_image.mpr ⟨v, h, rfl⟩)
  · exact ht v (basic v hv hv' h)

/-- Every full witness is isolated even if all inserted speeds are ignored.
A strict improvement on the unchanged speeds in the same laps is impossible. -/
theorem no_slide {N : ℕ} {H : Finset ℕ} {t s R : ℝ} (ha : Admissible N H)
    (ht : Clears N (race N H) t) (hr : 1/(N:ℝ) < R)
    (hs : ∀ v ∈ core N H, Lap R (s*v) ⌊t*v⌋) : False := by
  have hn := ha.size
  have hn' : (4:ℝ) ≤ N := by exact_mod_cast hn
  have hp : (0:ℝ) < N := by linarith
  have hpos : 0 < 1/(N:ℝ) := by positivity
  have hhalf : 1/(N:ℝ) ≤ 1/2 := by rw [div_le_iff₀ hp]; linarith
  obtain ⟨w, hw, hw', hwc, i, j, hi, hj⟩ :=
    opposite_contacts (by omega) (fill_all ha ht)
  have ha1 : w ∈ core N H :=
    mem_sdiff.mpr ⟨mem_Ico.mpr ⟨hw, hw'⟩, fun h => even_conflict (ha.shared w h) ha.even hwc⟩
  have ha2 : N-w ∈ core N H := by
    apply mem_sdiff.mpr
    refine ⟨mem_Ico.mpr ⟨by omega, by omega⟩, fun h => ?_⟩
    have hdiv := ha.shared _ h
    have h2 := ha.even
    exact even_conflict (by omega) h2 hwc
  have h1 := hs w ha1
  have h2 := hs (N-w) ha2
  have hi' : Lap (1/(N:ℝ)) (t*w) i := ⟨by linarith, hi.le⟩
  have hj' : Lap (1/(N:ℝ)) (t*(↑(N-w) : ℝ)) j := ⟨hj.ge, by linarith⟩
  rw [floor_of_lap hpos hi'] at h1
  rw [floor_of_lap hpos hj'] at h2
  have hl : s < t := lt_of_mul_lt_mul_right
    (show s*(w:ℝ) < t*w by linarith [h1.2]) (by positivity)
  have hu : t < s := lt_of_mul_lt_mul_right
    (show t*(↑(N-w) : ℝ) < s*↑(N-w) by linarith [h2.1]) (by positivity)
  exact hl.not_ge hu.le

/-- The obstructing races really attain the target. -/
lemma race_clear {N : ℕ} {H : Finset ℕ} (ha : Admissible N H) :
    Clears N (race N H) (1/N) := by
  have hn := ha.size
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hr : 0 < 1/(N:ℝ) := by positivity
  intro v hv
  rw [div_mul_eq_mul_div, one_mul]
  rcases mem_union.mp hv with hv | hv
  · have hh := mem_Ico.mp (mem_sdiff.mp hv).1
    have h1 : (1:ℝ) ≤ v := by exact_mod_cast hh.1
    have h2 : (v:ℝ)+1 ≤ N := by exact_mod_cast hh.2
    apply far_of_lap (j := 0) hr
    unfold Lap
    push_cast
    constructor
    · rw [zero_add, div_le_div_iff_of_pos_right hp]
      exact h1
    · rw [zero_add, le_sub_iff_add_le, ← add_div, div_le_iff₀ hp, one_mul]
      exact h2
  · obtain ⟨h, hh, rfl⟩ := mem_image.mp hv
    have hi := ha.high _ hh
    have h1 : (N:ℝ)+1 ≤ ↑(2*h) := by exact_mod_cast hi.1
    have h2 : (↑(2*h):ℝ)+1 ≤ 2*N := by exact_mod_cast (show 2*h+1 ≤ 2*N by omega)
    apply far_of_lap (j := 1) hr
    unfold Lap
    rw [Int.cast_one]
    constructor
    · rw [le_div_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
      linarith
    · rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hp]
      linarith

theorem sizes {N : ℕ} {H : Finset ℕ} (ha : Admissible N H) :
    (race N H).card = N-1 ∧ (H.image (2 * ·)).card = H.card ∧
    (∀ v ∈ core N H, 0 < v ∧ v < N) ∧ (∀ v ∈ H.image (2 * ·), N < v) := by
  have sub : H ⊆ Ico 1 N := by
    intro v hv
    have hi := ha.high v hv
    exact mem_Ico.mpr ⟨by omega, hi.2⟩
  have hup : ∀ v ∈ H.image (2 * ·), N < v := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    exact (ha.high w hw).1
  have hlo : ∀ v ∈ core N H, 0 < v ∧ v < N :=
    fun _ hv => mem_Ico.mp (mem_sdiff.mp hv).1
  have hd : Disjoint (core N H) (H.image (2 * ·)) :=
    disjoint_left.mpr (fun v hv hv' => (hlo v hv).2.not_ge (hup v hv').le)
  have hc : (H.image (2 * ·)).card = H.card :=
    card_image_of_injective _ (fun a b h => by omega)
  refine ⟨?_, hc, hlo, hup⟩
  rw [race, card_union_of_disjoint hd, hc, core, card_sdiff_of_subset sub,
    Nat.sub_add_cancel (card_le_card sub), Nat.card_Ico]

/-- Recursively add the previous modulus as a new offset. The next
modulus is chosen to preserve every previous factorial divisibility. -/
lemma offsets (k : ℕ) :
    ∃ N : ℕ, ∃ D : Finset ℕ, 4 ≤ N ∧ 2 ∣ N ∧ D.card = k ∧
      ∀ d ∈ D, 2 ≤ d ∧ 2*d < N ∧ (2*d).factorial ∣ N-d := by
  induction k with
  | zero => exact ⟨4, ∅, by decide, by decide, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨N, D, hn, he, hc, hd⟩ := ih
    let f := (2*N).factorial
    have hf : 2*N ≤ f := Nat.self_le_factorial _
    have hf2 : 2 ∣ f := Nat.dvd_factorial (by decide) (by omega)
    have hno : N ∉ D := fun h => by have := hd N h; omega
    refine ⟨N+f, insert N D, by omega, dvd_add he hf2,
      by rw [card_insert_of_notMem hno, hc], ?_⟩
    intro d h
    rcases mem_insert.mp h with rfl | h
    · exact ⟨by omega, by omega, by rw [Nat.add_sub_cancel_left]⟩
    obtain ⟨hl, hb, hdiv⟩ := hd d h
    refine ⟨hl, by omega, ?_⟩
    rw [show N+f-d = N-d+f by omega]
    exact dvd_add hdiv (Nat.factorial_dvd_factorial (by omega))

theorem arbitrarily_many (k : ℕ) :
    ∃ N : ℕ, ∃ H : Finset ℕ, H.card = k ∧ Admissible N H := by
  obtain ⟨N,D,hn,he,hc,hd⟩ := offsets k
  let H := D.image (N - ·)
  have hmem (h : ℕ) (hh : h ∈ H) :
      N < 2*h ∧ h < N ∧ 2 ≤ N-h ∧ (2*(N-h)).factorial ∣ h := by
    obtain ⟨d, hD, rfl⟩ := mem_image.mp hh
    obtain ⟨hl,hb,hdiv⟩ := hd d hD
    rw [show N-(N-d) = d by omega]
    exact ⟨by omega, by omega, hl, hdiv⟩
  have hi : Set.InjOn (N - ·) (D : Set ℕ) := by
    intro a ha b hb hab
    have := (hd a ha).2.1
    have := (hd b hb).2.1
    change N-a = N-b at hab
    omega
  refine ⟨N,H, (card_image_of_injOn hi).trans hc, hn, he, ?_, ?_, ?_⟩
  · intro h hh
    exact ⟨(hmem h hh).1, (hmem h hh).2.1⟩
  · intro h hh
    obtain ⟨_, _, hl, hdiv⟩ := hmem h hh
    exact dvd_trans (Nat.dvd_factorial (by decide) (by omega)) hdiv
  · intro h hh v hv hv' hcp
    obtain ⟨_, _, hl, hdiv⟩ := hmem h hh
    have hvd : v ∣ h := dvd_trans (Nat.dvd_factorial (by omega) hv') hdiv
    have hun := hcp.isUnit_of_dvd (Int.natCast_dvd_natCast.mpr hvd)
    rw [Int.isUnit_iff] at hun
    omega

/-- For every k there is a set of N-1 moving speeds split into a slow
part A and its k fastest entries B. The race has a witness at 1/N, but
no full witness permits a strict improvement on A in the same laps. -/
theorem fastest_obstruction (k : ℕ) :
    ∃ N : ℕ, ∃ A B : Finset ℕ,
      4 ≤ N ∧ (A ∪ B).card = N-1 ∧ B.card = k ∧
      (∀ v ∈ A, 0 < v ∧ v < N) ∧ (∀ v ∈ B, N < v) ∧
      Clears N (A ∪ B) (1/N) ∧
      ∀ t : ℝ, Clears N (A ∪ B) t →
        ¬ ∃ s R : ℝ, 1/(N:ℝ) < R ∧ ∀ v ∈ A, Lap R (s*v) ⌊t*v⌋ := by
  obtain ⟨N,H,hk,ha⟩ := arbitrarily_many k
  obtain ⟨hc, hb, hl, hu⟩ := sizes ha
  refine ⟨N,core N H,H.image (2 * ·),ha.size,hc,hb.trans hk,hl,hu,race_clear ha,?_⟩
  rintro t ht ⟨s,R,hr,hs⟩
  exact no_slide ha ht hr hs

lemma two_holes : Admissible 74 {70,72} := by
  constructor
  · decide
  · decide
  · simp
  · simp
  · intro h hh v hv hv'
    rw [Int.isCoprime_iff_gcd_eq_one]
    simp only [mem_insert, mem_singleton] at hh
    rcases hh with rfl | rfl <;> interval_cases v <;> decide

/-- The two new speeds are 140 and 144. Neither can be restored by
sliding from a strictly better time for the other speeds. -/
theorem example_74 :
    Clears 74 (race 74 {70,72}) (1/74) ∧
    ∀ t : ℝ, Clears 74 (race 74 {70,72}) t →
      ¬ ∃ s R : ℝ, 1/74 < R ∧ ∀ v ∈ core 74 {70,72}, Lap R (s*v) ⌊t*v⌋ := by
  constructor
  · simpa only [Nat.cast_ofNat] using race_clear two_holes
  · rintro t ht ⟨s,R,hr,hs⟩
    exact no_slide two_holes ht (by simpa only [Nat.cast_ofNat] using hr) hs

end

end Obstruction
