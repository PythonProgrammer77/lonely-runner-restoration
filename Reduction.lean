import Words

/-!
An elementary finite reduction. A short simultaneous return either rescales
the original race to bounded integers, or lets us merge two speeds and
transfer a smaller race back with a controlled rounding error.
-/

namespace RunnerReduction

open Finset Restoration RunnerChains RunnerWords

noncomputable section

def boxes (m : ℕ) := m * (m+1) / 2
def height (m : ℕ) := boxes m ^ (m-1)

lemma boxes_eq (m : ℕ) : 2 * (boxes m : ℝ) = (m:ℝ)*(m+1) := by
  exact_mod_cast (Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one m))

lemma boxes_pos {m : ℕ} (hm : 0 < m) : 0 < boxes m := by
  have he : 2 * boxes m = m*(m+1) := Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one m)
  have : 0 < m*(m+1) := by positivity
  omega

private def box {B : ℕ} (hb : 0 < B) (x : ℝ) : Fin B :=
  ⟨⌊(B:ℝ)*Int.fract x⌋₊, by
    have h : (0:ℝ) < B := by exact_mod_cast hb
    rw [Nat.floor_lt (mul_nonneg h.le (Int.fract_nonneg _))]
    exact mul_lt_of_lt_one_right h (Int.fract_lt_one _)⟩

private lemma close_box {B : ℕ} (hb : 0 < B) {x y : ℝ} (h : box hb x = box hb y) :
    |(x-y) - (↑(⌊x⌋-⌊y⌋:ℤ):ℝ)| < 1/(B:ℝ) := by
  have h' : ⌊(B:ℝ)*Int.fract x⌋₊ = ⌊(B:ℝ)*Int.fract y⌋₊ := congrArg Fin.val h
  have he : x-y-(↑(⌊x⌋-⌊y⌋:ℤ):ℝ) = Int.fract x-Int.fract y := by
    push_cast
    unfold Int.fract
    ring
  have hp : (0:ℝ) < B := by exact_mod_cast hb
  have hx := Nat.floor_le (mul_nonneg hp.le (Int.fract_nonneg x))
  have hy := Nat.floor_le (mul_nonneg hp.le (Int.fract_nonneg y))
  have hx' := Nat.lt_floor_add_one ((B:ℝ)*Int.fract x)
  have hy' := Nat.lt_floor_add_one ((B:ℝ)*Int.fract y)
  rw [h'] at hx hx'
  rw [he, lt_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul, abs_lt]
  constructor <;> linarith

lemma simultaneous (S : Finset ℝ) (u : ℝ → ℝ) {B : ℕ} (hb : 0 < B) :
    ∃ q : ℕ, 0 < q ∧ q ≤ B^S.card ∧
      ∃ z : ℝ → ℤ, ∀ x ∈ S, |(q:ℝ)*u x - z x| < 1/(B:ℝ) := by
  classical
  let f : Fin (B^S.card+1) → (↥S → Fin B) :=
    fun i x => box hb ((i.val:ℝ)*u x.val)
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simp)
  have aux (a b : Fin (B^S.card+1)) (hab : a < b) (heq : f b = f a) :
      ∃ q : ℕ, 0 < q ∧ q ≤ B^S.card ∧
        ∃ z : ℝ → ℤ, ∀ x ∈ S, |(q:ℝ)*u x - z x| < 1/(B:ℝ) := by
    have hlt : a.val < b.val := hab
    refine ⟨b.val-a.val, by omega, by omega,
      fun x => ⌊(b.val:ℝ)*u x⌋ - ⌊(a.val:ℝ)*u x⌋, ?_⟩
    intro x hx
    rw [Nat.cast_sub hlt.le,sub_mul]
    exact close_box hb (congrFun heq ⟨x,hx⟩)
  rcases lt_or_gt_of_ne hij with h|h
  · exact aux i j h he.symm
  · exact aux j i h he

/-- Anchor the maximum speed so that one of the errors is exactly zero. -/
theorem near_return {S : Finset ℝ} {M : ℝ} (hm : M ∈ S) (hp : 0 < M) :
    ∃ u : ℝ, 0 < u ∧ u*M ≤ height S.card ∧
      ∃ z : ℝ → ℤ, u*M = z M ∧
        ∀ x ∈ S, |u*x - z x| < 1/(boxes S.card:ℝ) := by
  have hb := boxes_pos (card_pos.mpr ⟨M,hm⟩)
  obtain ⟨q,hq,hQ,z,hz⟩ := simultaneous (S.erase M) (fun x => x/M) hb
  rw [card_erase_of_mem hm] at hQ
  have hmul : (q:ℝ)/M*M = q := div_mul_cancel₀ _ hp.ne'
  refine ⟨q/M, by positivity, by rw [hmul]; exact_mod_cast hQ,
    fun x => if x = M then (q:ℤ) else z x, ?_, ?_⟩
  · simp [hmul]
  intro x hx
  by_cases he : x = M
  · subst x
    simp only [ite_true, Int.cast_natCast, hmul, sub_self, abs_zero]
    positivity
  simp only [if_neg he,div_mul_eq_mul_div,mul_div_assoc]
  exact hz x (mem_erase.mpr ⟨he,hx⟩)

/-- The error ratios have distinct extrema. A linear combination of the
speed and error vectors identifies the two extreme speeds. -/
lemma merge {S : Finset ℝ} {e : ℝ → ℝ} (hv : ∀ x ∈ S, 0 < x)
    {M : ℝ} (hm : M ∈ S) (hz : e M = 0) (hne : ∃ x ∈ S, e x ≠ 0) :
    ∃ A B : ℝ, let g := fun x => A*x+B*e x
               (∀ x ∈ S, 0 < g x) ∧ (S.image g).card < S.card := by
  let r (x : ℝ) := e x / x
  obtain ⟨a,ha,hmin⟩ := S.exists_min_image r ⟨M,hm⟩
  obtain ⟨b,hb,hmax⟩ := S.exists_max_image r ⟨M,hm⟩
  have hlt : r a < r b := by
    by_contra! h
    obtain ⟨x,hx,he⟩ := hne
    have hr : r M = 0 := by simp [r,hz]
    have hzero : r x = 0 := by linarith [hmin x hx,hmax x hx,hmin M hm,hmax M hm]
    exact he ((div_eq_zero_iff.mp hzero).resolve_right (hv x hx).ne')
  have pa := hv a ha
  have pb := hv b hb
  let g (x : ℝ) := (e b - e a)*x + (a-b)*e x
  refine ⟨e b - e a, a-b, ?_, ?_⟩
  · intro x hx
    have px := hv x hx
    have low := (div_le_div_iff₀ pa px).mp (hmin x hx)
    have high := (div_le_div_iff₀ px pb).mp (hmax x hx)
    rcases lt_or_ge (r a) (r x) with h|h
    · have h1 := (div_lt_div_iff₀ pa px).mp h
      dsimp only
      linarith
    · have h1 := (div_lt_div_iff₀ px pb).mp (h.trans_lt hlt)
      dsimp only
      linarith
  · change (S.image g).card < S.card
    refine lt_of_le_of_ne card_image_le ?_
    intro he
    have hab : a = b := (card_image_iff.mp he) ha hb (by unfold g; ring)
    exact hlt.ne (congrArg r hab)

/-- Transfer a time along the merged direction. Only one real coefficient
is rounded. The size of the original witness does not enter the bound. -/
lemma transfer {m : ℕ} (hm : 0 < m) {u x A B t : ℝ} {z : ℤ}
    (he : |u*x-z| < 1/(boxes m:ℝ))
    (ht : Far (1/(m:ℝ)) (t*(A*x+B*(u*x-z)))) :
    1/((m:ℝ)+1) < |(t*A + round (t*B)*u)*x - ↑(round ((t*A + round (t*B)*u)*x))| := by
  let k := round (t*B)
  let y := (t*A+(k:ℝ)*u)*x
  have hmp : (0:ℝ) < m := by exact_mod_cast hm
  have hbp : (0:ℝ) < boxes m := by exact_mod_cast boxes_pos hm
  have hgap : (1/2:ℝ)*(1/(boxes m:ℝ)) = 1/m - 1/((m:ℝ)+1) := by
    have h := boxes_eq m
    field_simp
    nlinarith
  have hsmall : |(t*B-k)*(u*x-z)| < 1/(m:ℝ) - 1/((m:ℝ)+1) := by
    rw [abs_mul, ← hgap]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (abs_sub_round _) (abs_nonneg _))
      (mul_lt_mul_of_pos_left he (by norm_num))
  have hfar := ((far_iff_round _ _).mp ht).trans
    (round_le _ (round y - k*z))
  have hid : t*(A*x+B*(u*x-z)) - (↑(round y - k*z):ℝ) =
      (y - ↑(round y)) + (t*B-k)*(u*x-z) := by
    push_cast
    unfold y
    ring
  rw [hid] at hfar
  change 1/((m:ℝ)+1) < |y - ↑(round y)|
  linarith only [hfar.trans (abs_add_le _ _),hsmall]

def IntegerTest (n : ℕ) : Prop :=
  ∀ V : Finset ℕ, V.card ≤ n → (∀ v ∈ V, 0 < v) → (∀ v ∈ V, v ≤ height V.card) →
    ∃ t : ℝ, ∀ v ∈ V, Far (1/((V.card:ℝ)+1)) (t*v)

def GraphTest (n : ℕ) : Prop :=
  ∀ V : Finset ℕ, V.card ≤ n → (∀ v ∈ V, 0 < v) → (∀ v ∈ V, v ≤ height V.card) →
    ∃ F, Proper (V.card+1) (height V.card) V F ∧ Binary (height V.card) F

theorem integer_iff_graph (n : ℕ) : IntegerTest n ↔ GraphTest n := by
  constructor
  · intro h V hc hv hb
    exact (time_iff_binary hv hb).mp (h V hc hv hb)
  · intro h V hc hv hb
    exact (time_iff_binary hv hb).mpr (h V hc hv hb)

lemma exact_return {S : Finset ℝ} {M u : ℝ} {z : ℝ → ℤ} {n : ℕ}
    (test : IntegerTest n) (hc : S.card ≤ n) (hv : ∀ x ∈ S, 0 < x)
    (hmax : ∀ x ∈ S, x ≤ M) (hu : 0 < u) (hb : u*M ≤ height S.card)
    (hz : ∀ x ∈ S, u*x = z x) :
    ∃ t : ℝ, Clear (1/((S.card:ℝ)+1)) S t := by
  let f (x : ℝ) := (z x).toNat
  have he (x) (hx : x ∈ S) : (f x:ℝ) = u*x := by
    have hp : (0:ℝ) < z x := (hz x hx) ▸ mul_pos hu (hv _ hx)
    have hp' : (0:ℤ) < z x := by exact_mod_cast hp
    rw [hz x hx]
    exact_mod_cast Int.toNat_of_nonneg hp'.le
  have hf : Set.InjOn f (S : Set ℝ) := by
    intro x hx y hy hxy
    apply mul_left_cancel₀ hu.ne'
    rw [← he x hx, ← he y hy, hxy]
  have hcard := card_image_of_injOn hf
  have hp (v) (h : v ∈ S.image f) : 0 < v := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have h' : (0:ℝ) < f x := (he x hx).symm ▸ mul_pos hu (hv _ hx)
    exact_mod_cast h'
  have hbound (v) (h : v ∈ S.image f) : v ≤ height (S.image f).card := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rw [hcard]
    have h' : (f x:ℝ) ≤ height S.card :=
      (he _ hx).le.trans ((mul_le_mul_of_nonneg_left (hmax _ hx) hu.le).trans hb)
    exact_mod_cast h'
  obtain ⟨t,ht⟩ := test (S.image f) (hcard.le.trans hc) hp hbound
  rw [hcard] at ht
  refine ⟨t*u, fun x hx => ?_⟩
  rw [mul_assoc, ← he _ hx]
  exact ht _ (mem_image_of_mem _ hx)

/-- Simultaneous induction over all finite sets of positive reals. -/
theorem bounded_to_real {n : ℕ} (test : IntegerTest n) (S : Finset ℝ)
    (hc : S.card ≤ n) (hv : ∀ x ∈ S, 0 < x) :
    ∃ t : ℝ, Clear (1/((S.card:ℝ)+1)) S t := by
  suffices ∀ m : ℕ, ∀ W : Finset ℝ, W.card = m → m ≤ n → (∀ x ∈ W, 0 < x) →
      ∃ t : ℝ, Clear (1/((W.card:ℝ)+1)) W t from this _ S rfl hc hv
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro W hw hmn hpos
    subst m
    rcases W.eq_empty_or_nonempty with hempty | hn
    · subst W
      exact ⟨0, by simp [Clear]⟩
    have hcard := card_pos.mpr hn
    obtain ⟨M,hM,hmax⟩ := W.exists_max_image id hn
    obtain ⟨u,hu,hb,z,hz,he⟩ := near_return hM (hpos M hM)
    by_cases hall : ∀ x ∈ W, u*x = z x
    · exact exact_return test hmn hpos hmax hu hb hall
    push Not at hall
    let e := fun x => u*x-(z x:ℝ)
    obtain ⟨A,B,hg,hs⟩ := merge (e := e) hpos hM (sub_eq_zero.mpr hz)
      (by obtain ⟨x,hx,hne⟩ := hall; exact ⟨x,hx,sub_ne_zero.mpr hne⟩)
    let g := fun x => A*x+B*e x
    have hgi (y : ℝ) (hy : y ∈ W.image g) : 0 < y := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact hg x hx
    obtain ⟨t,ht⟩ := ih _ hs (W.image g) rfl (hs.le.trans hmn) hgi
    refine ⟨t*A+round (t*B)*u, fun x hx => ?_⟩
    have hle : ((W.image g).card:ℝ)+1 ≤ W.card := by exact_mod_cast hs
    have hfar := far_mono (one_div_le_one_div_of_le (by positivity) hle)
      (ht (g x) (mem_image_of_mem _ hx))
    exact (far_iff_round _ _).mpr (transfer (A := A) (B := B) (t := t)
      hcard (he x hx) hfar).le

/-- The full chosen-runner quantifiers for all counts up to n+1. -/
def RealTest (n : ℕ) : Prop :=
  ∀ k : ℕ, k ≤ n+1 → ∀ (speed : Fin k ↪ ℝ) (lonely : Fin k → ℝ → Prop),
    (∀ r t, lonely r t ↔
      ∀ j : Fin k, j ≠ r → dist (t*speed r : UnitAddCircle) (t*speed j) ≥ 1/k) →
    ∀ r : Fin k, ∃ t ≥ 0, lonely r t

theorem real_of_integer {n : ℕ} (test : IntegerTest n) : RealTest n := by
  intro k hk speed lonely hd r
  let v := fun i => |speed r - speed i|
  let S := (univ.erase r).image v
  have hsize : S.card ≤ k-1 := by
    apply card_image_le.trans
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hp (x) (hx : x ∈ S) : 0 < x := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact abs_pos.mpr (sub_ne_zero.mpr (speed.injective.ne (mem_erase.mp hi).1.symm))
  obtain ⟨t,ht⟩ := bounded_to_real test S (by omega) hp
  refine ⟨|t|,abs_nonneg _,(hd r _).mpr fun j hj => ?_⟩
  apply (signed_distance t (speed r) (speed j) _).mp
  have hle : (S.card:ℝ)+1 ≤ k := by exact_mod_cast (by omega : S.card+1 ≤ k)
  exact far_mono (one_div_le_one_div_of_le (by positivity) hle)
    (ht (v j) (mem_image_of_mem _ (mem_erase.mpr ⟨hj,mem_univ _⟩)))

theorem integer_of_real {n : ℕ} (test : RealTest n) : IntegerTest n := by
  intro V hc hv _
  let U := insert 0 V
  have hu : 0 ∉ V := fun h => (hv 0 h).false
  have hcard : Fintype.card ↥U = V.card+1 := by
    rw [Fintype.card_coe,card_insert_of_notMem hu]
  let e : ↥U ≃ Fin (V.card+1) := Fintype.equivFinOfCardEq hcard
  let r : ↥U := ⟨0,mem_insert_self _ _⟩
  let speed : Fin (V.card+1) ↪ ℝ :=
    ⟨fun i => ((e.symm i).val:ℝ), by
      intro i j hij
      apply e.symm.injective
      apply Subtype.ext
      exact Nat.cast_injective (R := ℝ) hij⟩
  let lonely := fun i (t : ℝ) => ∀ j, j ≠ i →
    dist (t*speed i : UnitAddCircle) (t*speed j) ≥ 1/((V.card+1:ℕ):ℝ)
  obtain ⟨t,_,ht⟩ := test _ (by omega) speed lonely (by intros; rfl) (e r)
  refine ⟨t, fun v h => ?_⟩
  let w : ↥U := ⟨v,mem_insert_of_mem h⟩
  have hne : e w ≠ e r := e.injective.ne
    (fun hw => (hv v h).ne' (congrArg Subtype.val hw))
  have hfar := ht (e w) hne
  have hspeed (x : ↥U) : speed (e x) = x.val := by
    change ((e.symm (e x)).val:ℝ) = _
    rw [e.symm_apply_apply]
  rw [hspeed, hspeed, dist_comm] at hfar
  simpa [w,r,Far] using hfar

/-- The integer sets to color for any fixed runner limit are bounded. -/
theorem real_iff_finite_graphs (n : ℕ) : RealTest n ↔ GraphTest n :=
  ⟨fun h => (integer_iff_graph n).mp (integer_of_real h),
   fun h => real_of_integer ((integer_iff_graph n).mpr h)⟩

end

end RunnerReduction
