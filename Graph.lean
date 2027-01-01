import Chains

/-!
Ordered colorings of a real distance graph. This file uses only the
bounded interval [0,2H] in its edge requirements. The signed speeds
and threshold in the final equivalence are those of the original race.
-/

namespace RunnerGraph

open RunnerChains Finset Restoration

noncomputable section

variable {ι : Type*}

/-- An integer lift of cyclically ordered colors. Changes over sufficiently
short increasing intervals are either zero or one. -/
def Ordered (F : ℝ → ℤ) : Prop :=
  Monotone F ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x y : ℝ, x ≤ y → y-x ≤ ε → F y ≤ F x+1

/-- Read F modulo N. Adjacent vertices at any allowed distance must
receive different colors. -/
def Proper (N : ℕ) (H : ℝ) (S : Finset ι) (v : ι → ℝ) (F : ℝ → ℤ) : Prop :=
  ∀ a ∈ S, ∀ x : ℝ, 0 ≤ x → x + v a ≤ 2*H → ¬ (N:ℤ) ∣ F (x+v a) - F x

lemma floor_ordered {slope : ℝ} (hl : 0 ≤ slope) : Ordered (fun x => ⌊slope*x⌋) := by
  constructor
  · exact fun _ _ h => Int.floor_mono (mul_le_mul_of_nonneg_left h hl)
  · refine ⟨1/(slope+1), by positivity, ?_⟩
    intro x y hxy hy
    have hgap := (le_div_iff₀ (show 0 < slope+1 by positivity)).mp hy
    have hlt : (↑⌊slope*y⌋:ℝ) < ↑⌊slope*x⌋ + (2:ℝ) := by
      linarith [Int.floor_le (slope*y), Int.lt_floor_add_one (slope*x)]
    have h : ⌊slope*y⌋ < ⌊slope*x⌋ + 2 := by exact_mod_cast hlt
    change ⌊slope*y⌋ ≤ ⌊slope*x⌋+1
    omega

theorem coloring_of_time {N : ℕ} {H : ℝ} {v : ι → ℝ} {S : Finset ι} {t : ℝ}
    (hn : 0 < N) (ht : 0 ≤ t)
    (hg : ∀ a ∈ S, Far (1/(N:ℝ)) (t*v a)) :
    ∃ F, Ordered F ∧ Proper N H S v F := by
  let u := (N:ℝ)*t
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  refine ⟨fun x => ⌊u*x⌋, floor_ordered (by unfold u; positivity), ?_⟩
  intro a ha x _ _ hdiv
  obtain ⟨k,hk⟩ := hdiv
  have heq : (↑⌊u*(x+v a)⌋:ℝ)-↑⌊u*x⌋ = (N:ℝ)*k := by exact_mod_cast hk
  have hclose : |u*v a-N*k| < 1 := by
    rw [abs_lt]
    constructor <;> linarith only [heq, Int.floor_le (u*(x+v a)), Int.lt_floor_add_one (u*x),
      Int.floor_le (u*x), Int.lt_floor_add_one (u*(x+v a))]
  rw [show u*v a-N*k = (t*v a-k)*N by unfold u; ring, abs_mul, abs_of_pos hp] at hclose
  exact hclose.not_ge ((div_le_iff₀ hp).mp
    (((far_iff_round _ _).mp (hg a ha)).trans (round_le (t*v a) k)))

/-- Sliding a window by a sufficiently small amount changes its integer
increment by at most one. Properness prevents crossing a multiple of N. -/
theorem band {N : ℕ} {H : ℝ} {v : ι → ℝ} {S : Finset ι} {F : ℝ → ℤ}
    (hn : 0 < N) (ho : Ordered F) (hp : Proper N H S v F)
    {a : ι} (ha : a ∈ S) (x : ℝ) (hx : 0 ≤ x) (hu : x+v a ≤ 2*H) :
    let l := (F (v a)-F 0) / (N:ℤ)
    (N:ℤ)*l+1 ≤ F (x+v a)-F x ∧ F (x+v a)-F x ≤ N*(l+1)-1 := by
  obtain ⟨hm, ε, he, hstep⟩ := ho
  have hn' : (0:ℤ) < N := by exact_mod_cast hn
  let l := (F (v a)-F 0) / (N:ℤ)
  change (N:ℤ)*l+1 ≤ F (x+v a)-F x ∧ F (x+v a)-F x ≤ N*(l+1)-1
  obtain ⟨m,hbm⟩ := exists_nat_gt (x/ε)
  have hmx := ((div_lt_iff₀ he).mp hbm).le
  clear hbm
  induction m generalizing x with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at hmx
    obtain rfl := le_antisymm hmx hx
    have hnz : (F (v a)-F 0) % (N:ℤ) ≠ 0 := by
      intro h
      apply hp a ha 0 le_rfl hu
      rw [zero_add]
      exact Int.dvd_of_emod_eq_zero h
    have h0 := Int.emod_nonneg (F (v a)-F 0) hn'.ne'
    have h1 := Int.emod_lt_of_pos (F (v a)-F 0) hn'
    have h2 := Int.emod_add_mul_ediv (F (v a)-F 0) N
    dsimp only [l]
    rw [zero_add, mul_add, mul_one]
    omega
  | succ m ih =>
    let y := max 0 (x-ε)
    have hy0 : 0 ≤ y := le_max_left _ _
    have hyx : y ≤ x := max_le hx (by linarith)
    have hdist : x-y ≤ ε := by linarith [show x-ε ≤ y from le_max_right _ _]
    have hym : y ≤ (m:ℝ)*ε := by
      push_cast at hmx
      exact max_le (by positivity) (by linarith)
    have hprev := ih y hy0 (by linarith) hym
    have h1 := hm hyx
    have h2 := hm (add_le_add_left hyx (v a))
    have h3 := hstep y x hyx hdist
    have h4 := hstep (y+v a) (x+v a) (by linarith) (by linarith)
    have hn1 : F (x+v a)-F x ≠ N*l := fun h => hp a ha x hx hu ⟨l,h⟩
    have hn2 : F (x+v a)-F x ≠ N*(l+1) := fun h => hp a ha x hx hu ⟨l+1,h⟩
    omega

/-- A bounded potential on a rotation gives the comparison even when the
two lengths have irrational ratio. Step right by a or left by b. -/
lemma rotation_bound {a b A B : ℝ} (ha : 0 < a) (hb : 0 < b) (F : ℝ → ℤ)
    (hm : Monotone F)
    (hl : ∀ x : ℝ, 0 ≤ x → x ≤ b → A ≤ (F (x+a):ℝ) - F x)
    (hu : ∀ x : ℝ, 0 ≤ x → x ≤ a → (F (x+b):ℝ) - F x ≤ B) :
    A*b ≤ B*a := by
  by_contra! hbad
  have hgap : B/b < A/a := (div_lt_div_iff₀ hb ha).mpr hbad
  obtain ⟨p,hp,hp'⟩ := exists_between hgap
  let ε := min (A-p*a) (p*b-B)
  have he : 0 < ε := lt_min (sub_pos.mpr ((lt_div_iff₀ ha).mp hp'))
    (sub_pos.mpr ((div_lt_iff₀ hb).mp hp))
  have hea : ε ≤ A-p*a := min_le_left _ _
  have heb : ε ≤ p*b-B := min_le_right _ _
  have grow (n : ℕ) : ∃ x : ℝ, 0 ≤ x ∧ x ≤ a+b ∧
      (F 0:ℝ) + n*ε ≤ (F x:ℝ)-p*x := by
    induction n with
    | zero => exact ⟨0,le_rfl,by linarith,by simp⟩
    | succ n ih =>
      obtain ⟨x,hx,hx',hg⟩ := ih
      rcases le_total x b with h | h
      · refine ⟨x+a,by linarith,by linarith,?_⟩
        push_cast
        linarith only [hl x hx h, hea, hg]
      · refine ⟨x-b,by linarith,by linarith,?_⟩
        have hu' := hu (x-b) (by linarith) (by linarith)
        rw [sub_add_cancel] at hu'
        push_cast
        linarith only [hu', heb, hg]
  obtain ⟨n,hn⟩ := exists_nat_gt (((F (a+b):ℝ)+|p| * (a+b)-F 0)/ε)
  obtain ⟨x,hx,hx',hg⟩ := grow n
  have hfx : (F x:ℝ) ≤ F (a+b) := by exact_mod_cast hm hx'
  have hpx : -p*x ≤ |p| * (a+b) := mul_le_mul (neg_le_abs _) hx' hx (abs_nonneg _)
  linarith only [(div_lt_iff₀ he).mp hn, hg, hfx, hpx]

theorem fits_of_coloring {H : ℝ} {v : ι → ℝ} {S : Finset ι} {F : ℝ → ℤ}
    (hv : ∀ a ∈ S, 0 < v a) (hb : ∀ a ∈ S, v a ≤ H)
    (ho : Ordered F) (hp : Proper (S.card+1) H S v F) :
    ∃ L : ι → ℤ, Fits v L S := by
  let N := S.card+1
  let L (a : ι) := (F (v a)-F 0)/(N:ℤ)
  have hn : 0 < N := Nat.succ_pos _
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  refine ⟨L,?_⟩
  intro a ha b hB
  have hw (z : ι) (hz : z ∈ S) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ H) :
      (N:ℝ)*L z+1 ≤ (F (x+v z):ℝ)-F x ∧
      (F (x+v z):ℝ)-F x ≤ (N:ℝ)*(L z+1)-1 := by
    have h := band hn ho hp hz x hx (by linarith [hb z hz])
    dsimp only [L]
    dsimp only at h
    exact_mod_cast h
  have hcomp := rotation_bound (A := (N:ℝ)*L a+1) (B := (N:ℝ)*(L b+1)-1)
    (hv a ha) (hv b hB) F ho.1
    (fun x hx hx' => (hw a ha x hx (hx'.trans (hb b hB))).1)
    (fun x hx hx' => (hw b hB x hx (hx'.trans (hb a ha))).2)
  have e : (S.card:ℝ)+1 = (N:ℝ) := by simp [N]
  unfold PairOK
  rw [e, div_mul_eq_mul_div, one_mul, div_le_iff₀ hn']
  linarith only [hcomp]

/-- Exact graph interpretation for a chosen runner, with real speeds.
The distance graph has an edge from x to x + |speed r - speed i| whenever
both endpoints are in the interval [0,2H] and i is different from r. -/
theorem lonely_iff_ordered_coloring (n : ℕ) (speed : Fin n ↪ ℝ)
    (lonely : Fin n → ℝ → Prop)
    (lonely_def : ∀ r t, lonely r t ↔
      ∀ j : Fin n, j ≠ r →
        dist (t * speed r : UnitAddCircle) (t * speed j) ≥ 1 / n)
    (r : Fin n) (H : ℝ) (hb : ∀ i, i ≠ r → |speed r - speed i| ≤ H) :
    (∃ t ≥ 0, lonely r t) ↔
      ∃ F, Ordered F ∧ Proper n H (univ.erase r) (fun i => |speed r - speed i|) F := by
  let S := univ.erase r
  let v := fun i => |speed r - speed i|
  have hn : 0 < n := Nat.zero_le r.val |>.trans_lt r.isLt
  have hc : S.card+1 = n := by
    rw [show S = univ.erase r from rfl, card_erase_of_mem (mem_univ r),
      card_univ, Fintype.card_fin]
    omega
  have hv (a : Fin n) (ha : a ∈ S) : 0 < v a :=
    abs_pos.mpr (sub_ne_zero.mpr (speed.injective.ne (mem_erase.mp ha).1.symm))
  constructor
  · rintro ⟨t, ht, hl⟩
    apply coloring_of_time hn ht
    intro i hi
    apply (signed_distance t (speed r) (speed i) _).mpr
    rw [abs_of_nonneg ht]
    exact (lonely_def r t).mp hl i (mem_erase.mp hi).1
  · rintro ⟨F,ho,hp⟩
    apply (lonely_iff_fits n speed lonely lonely_def r).mpr
    apply fits_of_coloring (H := H) hv (fun i hi => hb i (mem_erase.mp hi).1) ho
    rw [hc]
    exact hp

end

end RunnerGraph
