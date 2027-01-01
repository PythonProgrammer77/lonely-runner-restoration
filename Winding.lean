import Words

/-!
A condition on total winding counts of a proper coloring. No assumption
about local changes of colors or the integer lift is needed.
-/

namespace RunnerWinding

open Restoration RunnerWords RunnerChains Finset

noncomputable section

def winding (N : ℕ) (F : ℕ → ℤ) (a b : ℕ) : ℤ :=
  (∑ i ∈ range a, window F b i / (N:ℤ)) -
    ∑ i ∈ range b, window F a i / (N:ℤ)

def Consistent (N : ℕ) (V : Finset ℕ) (F : ℕ → ℤ) : Prop :=
  ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V,
    (a:ℤ)*winding N F b c - b*winding N F a c = c*winding N F b a

/-- The integer condition on a primitive speed set, expressed by Bézout
coefficients so that the reconstruction of the laps is explicit. -/
def Primitive (V : Finset ℕ) : Prop := ∃ p : ℕ → ℤ, ∑ a ∈ V, p a * a = 1

lemma residues (N : ℕ) (F : ℕ → ℤ) (a b : ℕ) :
    (∑ i ∈ range b, window F a i % (N:ℤ)) -
      (∑ i ∈ range a, window F b i % (N:ℤ)) = (N:ℤ)*winding N F a b := by
  simp only [Int.emod_def, sum_sub_distrib, ← mul_sum, winding, mul_sub]
  rw [rectangle F a b]
  ring

lemma winding_of_smooth {N H : ℕ} {V : Finset ℕ} {F : ℕ → ℤ}
    (hn : 0 < N) (hm : ∀ v ∈ V, v ≤ H) (hp : Proper N H V F)
    (hs : Smooth H V F) (a : ℕ) (ha : a ∈ V) (b : ℕ) (hb : b ∈ V) :
    winding N F a b = (a:ℤ)*(window F b 0 / N) - b*(window F a 0 / N) := by
  have aux (v : ℕ) (hv : v ∈ V) (u : ℕ) (hu : u ∈ V) :
      (∑ i ∈ range u, window F v i / (N:ℤ)) = (u:ℤ)*(window F v 0 / N) := by
    rw [← nsmul_eq_mul, ← card_range u, ← sum_const, card_range]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    obtain ⟨hl,hr⟩ := window_band hn hp hs hv i (by have := hm v hv; have := hm u hu; omega)
    have hn' : (0:ℤ) < N := by exact_mod_cast hn
    apply le_antisymm
    · apply Int.le_of_lt_add_one
      rw [Int.ediv_lt_iff_lt_mul hn',mul_comm]
      omega
    · rw [Int.le_ediv_iff_mul_le hn',mul_comm]
      omega
  rw [winding, aux b hb a ha, aux a ha b hb]

theorem consistent_of_smooth {N H : ℕ} {V : Finset ℕ} {F : ℕ → ℤ}
    (hn : 0 < N) (hm : ∀ v ∈ V, v ≤ H) (hp : Proper N H V F)
    (hs : Smooth H V F) : Consistent N V F := by
  intro a ha b hb c hc
  rw [winding_of_smooth hn hm hp hs b hb c hc, winding_of_smooth hn hm hp hs a ha c hc,
      winding_of_smooth hn hm hp hs b hb a ha]
  ring

/-- Recover integral labels from the triangular identities. -/
theorem labels {N : ℕ} {V : Finset ℕ} {F : ℕ → ℤ}
    (hv : Primitive V) (hs : Consistent N V F) :
    ∃ L : ℕ → ℤ, ∀ a ∈ V, ∀ b ∈ V,
      (a:ℤ)*L b - b*L a = winding N F a b := by
  obtain ⟨p,hp⟩ := hv
  refine ⟨fun b => ∑ c ∈ V, p c * winding N F c b, ?_⟩
  intro a ha b hb
  calc
    _ = ∑ c ∈ V, (p c * c) * winding N F a b := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro c hc
      have h := hs b hb c hc a ha
      have rev : winding N F b a = -winding N F a b := by unfold winding; ring
      rw [rev] at h
      linear_combination -p c * h
    _ = _ := by rw [← sum_mul, hp, one_mul]

lemma winding_bound {N H : ℕ} {V : Finset ℕ} {F : ℕ → ℤ}
    (hn : 0 < N) (hm : ∀ v ∈ V, v ≤ H) (hp : Proper N H V F)
    (a : ℕ) (ha : a ∈ V) (b : ℕ) (hb : b ∈ V) :
    (a:ℤ)+b ≤ N*(winding N F a b + a) := by
  have hn' : (0:ℤ) < N := by exact_mod_cast hn
  have h₁ : (∑ _i ∈ range b, (1:ℤ)) ≤ ∑ i ∈ range b, window F a i % (N:ℤ) := by
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    have hne : window F a i % (N:ℤ) ≠ 0 := fun h =>
      hp a ha i (by have := hm a ha; have := hm b hb; omega) (Int.dvd_of_emod_eq_zero h)
    have := Int.emod_nonneg (window F a i) hn'.ne'
    omega
  have h₂ : (∑ i ∈ range a, window F b i % (N:ℤ)) ≤ ∑ _i ∈ range a, ((N:ℤ)-1) := by
    apply sum_le_sum
    intro i _
    have := Int.emod_lt_of_pos (window F b i) hn'
    omega
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at h₁ h₂
  linarith only [residues N F a b, h₁, h₂]

theorem time_iff_consistent {H : ℕ} {V : Finset ℕ}
    (hv : ∀ v ∈ V, 0 < v) (hm : ∀ v ∈ V, v ≤ H) (hg : Primitive V) :
    (∃ t : ℝ, ∀ v ∈ V, Far (1/((V.card:ℝ)+1)) (t*v)) ↔
    ∃ F, Proper (V.card+1) H V F ∧ Consistent (V.card+1) V F := by
  constructor
  · intro ht
    obtain ⟨F,hp,hs⟩ := (time_iff_smooth hv hm).mp ht
    exact ⟨F,hp,consistent_of_smooth (Nat.succ_pos _) hm hp hs⟩
  · rintro ⟨F,hp,hs⟩
    obtain ⟨L,hL⟩ := labels hg hs
    have hfit : Fits (fun v : ℕ => (v:ℝ)) L V := by
      intro a ha b hb
      have h := winding_bound (Nat.succ_pos _) hm hp a ha b hb
      rw [← hL a ha b hb] at h
      have h' : (a:ℝ)+b ≤ (V.card+1:ℝ)*(a*(L b:ℝ)-b*(L a:ℝ)+a) := by exact_mod_cast h
      unfold PairOK
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity : 0 < (V.card:ℝ)+1)]
      linarith only [h']
    obtain ⟨t,h⟩ := (fits_iff (by intro v hv'; exact_mod_cast hv v hv')).mp hfit
    exact ⟨t, fun v hv' => far_of_lap (by positivity) (h v hv')⟩

end

end RunnerWinding
