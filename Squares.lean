import Winding

/-!
A local test using two paths around each commuting square. The test is
automatic with three colors. The graph uses vertices 0 through 3H−1.
-/

namespace RunnerSquares

open Finset Restoration RunnerWords RunnerChains RunnerWinding

noncomputable section

def Colored (N H : ℕ) (V : Finset ℕ) (F : ℕ → ℤ) : Prop :=
  ∀ v ∈ V, ∀ i, v+i < 3*H → ¬ (N:ℤ) ∣ window F v i

def quot (N : ℕ) (F : ℕ → ℤ) (v i : ℕ) : ℤ := window F v i / N

def Squares (N H : ℕ) (V : Finset ℕ) (F : ℕ → ℤ) : Prop :=
  ∀ a ∈ V, ∀ b ∈ V, ∀ i, a+b+i < 3*H →
    quot N F a i + quot N F b (a+i) = quot N F b i + quot N F a (b+i)

def flux (N : ℕ) (F : ℕ → ℤ) (a b k : ℕ) : ℤ :=
  (∑ i ∈ range a, quot N F b (i+k)) - ∑ i ∈ range b, quot N F a (i+k)

lemma slide (f : ℕ → ℤ) (n k : ℕ) :
    (∑ i ∈ range n, f (i+(k+1))) =
      (∑ i ∈ range n, f (i+k)) + f (n+k) - f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih, show n+1+k = n+(k+1) by omega]
    ring

variable {N H : ℕ} {V : Finset ℕ} {F : ℕ → ℤ}

lemma flux_constant (hs : Squares N H V F) {a b : ℕ} (ha : a ∈ V) (hb : b ∈ V)
    (k : ℕ) (hk : a+b+k ≤ 3*H) : flux N F a b k = winding N F a b := by
  induction k with
  | zero => simp [flux,quot,winding]
  | succ k ih =>
    rw [← ih (by omega)]
    unfold flux
    rw [slide, slide]
    linarith only [hs a ha b hb k (by omega)]

def total (N : ℕ) (F : ℕ → ℤ) (a b c : ℕ) : ℤ :=
  ∑ j ∈ range c, ∑ i ∈ range a, quot N F b (i+j)

lemma symmetric (a b c : ℕ) :
    total N F a b c = total N F c b a := by
  unfold total
  rw [sum_comm]
  simp only [Nat.add_comm]

lemma flux_sum (hs : Squares N H V F) (hm : ∀ v ∈ V, v ≤ H)
    {a b c : ℕ} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) :
    (c:ℤ)*winding N F a b = total N F a b c - total N F b a c := by
  unfold total
  rw [← sum_sub_distrib, ← nsmul_eq_mul, ← card_range c, ← sum_const, card_range]
  apply sum_congr rfl
  intro j hj
  exact (flux_constant hs ha hb j
    (by have := hm a ha; have := hm b hb; have := hm c hc; have := mem_range.mp hj; omega)).symm

theorem consistent (hs : Squares N H V F) (hm : ∀ v ∈ V, v ≤ H) :
    Consistent N V F := by
  intro a ha b hb c hc
  rw [flux_sum hs hm hb hc ha, flux_sum hs hm ha hc hb, flux_sum hs hm hb ha hc,
    symmetric b c a, symmetric c b a, symmetric c a b]
  ring

lemma from_time (hn : 0 < N) {t : ℝ} (ht : ∀ v ∈ V, Far (1/(N:ℝ)) (t*v)) :
    ∃ F, Colored N H V F ∧ Squares N H V F := by
  obtain ⟨F,hp,hb⟩ := binary_of_time (H := 2*H) hn ht
  have he (a : ℕ) (ha : a ∈ V) (i : ℕ) (hi : a+i < 3*H) :
      quot N F a i = quot N F a 0 := by
    obtain ⟨hl,hu⟩ := window_band hn hp (binary_smooth hb V) ha i (by omega)
    have hn' : (0:ℤ) < N := by exact_mod_cast hn
    unfold quot
    apply le_antisymm
    · apply Int.le_of_lt_add_one
      rw [Int.ediv_lt_iff_lt_mul hn',mul_comm]
      omega
    · rw [Int.le_ediv_iff_mul_le hn',mul_comm]
      omega
  refine ⟨F,fun a ha i hi => hp a ha i (by omega),?_⟩
  intro a ha b hb i hi
  rw [he a ha i (by omega),he b hb (a+i) (by omega),he b hb i (by omega),
    he a ha (b+i) (by omega),add_comm]

lemma time_of_consistent (hn : 0 < N) (hv : ∀ v ∈ V, 0 < v) (hm : ∀ v ∈ V, v ≤ H)
    (hg : Primitive V) (hp : Colored N H V F) (hs : Consistent N V F) :
    ∃ t : ℝ, ∀ v ∈ V, Far (1/(N:ℝ)) (t*v) := by
  have hp' : Proper N H V F := fun a ha i hi => hp a ha i (by omega)
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  obtain ⟨L,hL⟩ := labels hg hs
  have pos (v) (h : v ∈ V) : (0:ℝ) < v := by exact_mod_cast hv v h
  let low := fun a : ℕ => ((L a:ℝ)+1/N)/a
  rcases V.eq_empty_or_nonempty with he|he
  · subst V; exact ⟨0,by simp⟩
  obtain ⟨a,ha,hmax⟩ := V.exists_max_image low he
  refine ⟨low a, fun b hb => far_of_lap (j := L b) (by positivity) ?_⟩
  refine ⟨(div_le_iff₀ (pos _ hb)).mp (hmax b hb), ?_⟩
  apply (le_div_iff₀ (pos _ hb)).mp
  apply (pair_iff (pos _ ha) (pos _ hb)).mp
  unfold PairOK
  have h := winding_bound hn hm hp' a ha b hb
  rw [← hL a ha b hb] at h
  have h' : (a:ℝ)+b ≤ N*(a*(L b:ℝ)-b*(L a:ℝ)+a) := by exact_mod_cast h
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hn']
  linarith only [h']

theorem time_iff_squares (hn : 0 < N) (hv : ∀ v ∈ V, 0 < v)
    (hm : ∀ v ∈ V, v ≤ H) (hg : Primitive V) :
    (∃ t : ℝ, ∀ v ∈ V, Far (1/(N:ℝ)) (t*v)) ↔
      ∃ F, Colored N H V F ∧ Squares N H V F := by
  constructor
  · rintro ⟨t,ht⟩
    exact from_time hn ht
  · rintro ⟨F,hp,hs⟩
    exact time_of_consistent hn hv hm hg hp (consistent hs hm)

/-- For three colors each positive modular edge step is 1 or 2, so
two paths of two steps with the same endpoints have equal sums. -/
theorem three_squares (hp : Colored 3 H V F) : Squares 3 H V F := by
  intro a ha b hb i hi
  have h₁ := hp a ha i (by omega)
  have h₂ := hp b hb (a+i) (by omega)
  have h₃ := hp b hb i (by omega)
  have h₄ := hp a ha (b+i) (by omega)
  have he : window F a i + window F b (a+i) =
      window F b i + window F a (b+i) := by
    unfold window
    rw [show b+(a+i) = a+(b+i) by omega]
    ring
  unfold quot
  norm_num only [Nat.cast_ofNat] at *
  omega

theorem third_iff_colored (hv : ∀ v ∈ V, 0 < v) (hm : ∀ v ∈ V, v ≤ H)
    (hg : Primitive V) :
    (∃ t : ℝ, ∀ v ∈ V, Far (1/3) (t*v)) ↔ ∃ F, Colored 3 H V F := by
  have h := time_iff_squares (N := 3) (by decide) hv hm hg
  norm_num only [Nat.cast_ofNat] at h
  rw [h]
  exact ⟨fun ⟨F,hp,_⟩ => ⟨F,hp⟩,fun ⟨F,hp⟩ => ⟨F,hp,three_squares hp⟩⟩

end

end RunnerSquares
