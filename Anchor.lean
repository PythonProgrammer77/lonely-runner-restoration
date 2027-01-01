import Squares

/-!
Compare squares with just one chosen edge length c. A single common
residue condition modulo c replaces all other square equations. No gcd
hypothesis on the speed set is needed.
-/

namespace RunnerAnchor

open Restoration RunnerChains RunnerWords RunnerWinding RunnerSquares Finset

noncomputable section

def ColoredAt (N H c : ℕ) (V : Finset ℕ) (F : ℕ → ℤ) : Prop :=
  ∀ v ∈ V, ∀ i, v+i+1 < 2*H+c → ¬ (N:ℤ) ∣ window F v i

def Along (N H c : ℕ) (V : Finset ℕ) (F : ℕ → ℤ) : Prop :=
  ∀ v ∈ V, ∀ i, i+1 < H →
    quot N F c i + quot N F v (c+i) = quot N F v i + quot N F c (v+i)

def Aligned (N c : ℕ) (V : Finset ℕ) (F : ℕ → ℤ) : Prop :=
  ∃ p : ℤ, ∀ v ∈ V, (c:ℤ) ∣ winding N F c v + v*p

variable {N H c : ℕ} {V : Finset ℕ} {F : ℕ → ℤ}

lemma fixed (hs : Along N H c V F) {a : ℕ} (ha : a ∈ V)
    (k : ℕ) (hk : k < H) : flux N F c a k = winding N F c a := by
  induction k with
  | zero => simp [flux,quot,winding]
  | succ k ih =>
    rw [← ih (by omega)]
    unfold flux
    rw [slide, slide]
    linarith only [hs a ha k hk]

lemma accumulate (hs : Along N H c V F) {a b : ℕ} (ha : a ∈ V) (hb : b ≤ H) :
    (b:ℤ)*winding N F c a = total N F c a b - total N F a c b := by
  unfold total
  rw [← sum_sub_distrib, ← nsmul_eq_mul, ← card_range b, ← sum_const, card_range]
  apply sum_congr rfl
  intro i hi
  exact (fixed hs ha i ((mem_range.mp hi).trans_le hb)).symm

/-- The missing square equations can be replaced by an average. -/
lemma average (hs : Along N H c V F) (hm : ∀ v ∈ V, v ≤ H)
    {a b : ℕ} (ha : a ∈ V) (hb : b ∈ V) :
    (∑ k ∈ range c, flux N F a b k) =
      (a:ℤ)*winding N F c b - b*winding N F c a := by
  unfold flux
  rw [sum_sub_distrib]
  change total N F a b c - total N F b a c = _
  rw [accumulate hs hb (hm a ha), accumulate hs ha (hm b hb),
    symmetric a b c, symmetric b a c, symmetric b c a]
  ring

lemma mean_bound (hn : 0 < N) (hm : ∀ v ∈ V, v ≤ H)
    (hp : ColoredAt N H c V F) (hs : Along N H c V F)
    {a b : ℕ} (ha : a ∈ V) (hb : b ∈ V) :
    (c:ℤ)*(a+b:ℤ) ≤ N*(a*winding N F c b - b*winding N F c a + c*a) := by
  have h : (∑ _k ∈ range c, ((a:ℤ)+b)) ≤
      ∑ k ∈ range c, (N:ℤ)*(flux N F a b k + a) := by
    apply sum_le_sum
    intro k hk
    let G := fun i => F (i+k)
    have hp' : Proper N H V G := by
      intro v hv i hi
      dsimp only [window,G]
      rw [Nat.add_assoc]
      exact hp v hv (i+k) (by have := mem_range.mp hk; omega)
    have hx : winding N G a b = flux N F a b k := by
      simp only [G, winding, flux, quot, window, Nat.add_assoc]
    rw [← hx]
    exact winding_bound hn hm hp' a ha b hb
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, average hs hm ha hb] at h
  simpa only [sum_const,card_range,nsmul_eq_mul,mul_add] using h

theorem time_of_anchor (hn : 0 < N) (hc : 0 < c)
    (hv : ∀ v ∈ V, 0 < v) (hm : ∀ v ∈ V, v ≤ H)
    (hp : ColoredAt N H c V F) (hs : Along N H c V F) (hal : Aligned N c V F) :
    ∃ t : ℝ, ∀ v ∈ V, Far (1/(N:ℝ)) (t*v) := by
  obtain ⟨p,hp'⟩ := hal
  let L := fun v => (winding N F c v + (v:ℤ)*p)/c
  have hL (v) (h : v ∈ V) : winding N F c v = (c:ℤ)*L v - v*p := by
    dsimp only [L]
    rw [Int.mul_ediv_cancel' (hp' v h)]
    ring
  have pos (v : ℕ) (h : v ∈ V) : (0:ℝ) < v := by exact_mod_cast hv v h
  let low := fun a : ℕ => ((L a:ℝ)+1/N)/a
  rcases V.eq_empty_or_nonempty with he|he
  · subst V; exact ⟨0,by simp⟩
  obtain ⟨a,ha,hmax⟩ := V.exists_max_image low he
  refine ⟨low a, fun b hb => far_of_lap (j := L b) (by positivity) ?_⟩
  refine ⟨(div_le_iff₀ (pos _ hb)).mp (hmax b hb), ?_⟩
  apply (le_div_iff₀ (pos _ hb)).mp
  apply (pair_iff (pos _ ha) (pos _ hb)).mp
  unfold PairOK
  have h := mean_bound hn hm hp hs ha hb
  rw [hL a ha, hL b hb] at h
  have h' : (a:ℤ)+b ≤ N*(a*L b-b*L a+a) := by
    apply le_of_mul_le_mul_left _ (show (0:ℤ) < c by exact_mod_cast hc)
    linarith only [h]
  have h'' : (a:ℝ)+b ≤ N*(a*(L b:ℝ)-b*(L a:ℝ)+a) := by exact_mod_cast h'
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity : (0:ℝ) < N)]
  linarith only [h'']

theorem time_iff_anchor (hn : 0 < N) (hc : c ∈ V)
    (hv : ∀ v ∈ V, 0 < v) (hm : ∀ v ∈ V, v ≤ H) :
    (∃ t : ℝ, ∀ v ∈ V, Far (1/(N:ℝ)) (t*v)) ↔
    ∃ F, ColoredAt N H c V F ∧ Along N H c V F ∧ Aligned N c V F := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨F,hp,hb⟩ := binary_of_time (H := 2*H) hn ht
    have hh := hm c hc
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
    refine ⟨F,fun a ha i hi => hp a ha i (by omega),?_,?_⟩
    · intro v hv' i hi
      have h := hm v hv'
      rw [he c hc i (by omega),he v hv' (c+i) (by omega),he v hv' i (by omega),
        he c hc (v+i) (by omega),add_comm]
    · refine ⟨window F c 0 / N, fun v hv' => ?_⟩
      have hm' : ∀ v ∈ V, v ≤ 2*H := fun a ha => by have := hm a ha; omega
      rw [winding_of_smooth hn hm' hp (binary_smooth hb V) c hc v hv', sub_add_cancel]
      exact dvd_mul_right _ _
  · rintro ⟨F,hp,hs,hal⟩
    exact time_of_anchor hn (hv c hc) hv hm hp hs hal

theorem time_iff_unit (hn : 0 < N) (hc : 1 ∈ V)
    (hv : ∀ v ∈ V, 0 < v) (hm : ∀ v ∈ V, v ≤ H) :
    (∃ t : ℝ, ∀ v ∈ V, Far (1/(N:ℝ)) (t*v)) ↔
    ∃ F, ColoredAt N H 1 V F ∧ Along N H 1 V F := by
  rw [time_iff_anchor hn hc hv hm]
  exact ⟨fun ⟨F,hp,hq,_⟩ => ⟨F,hp,hq⟩,
    fun ⟨F,hp,hq⟩ => ⟨F,hp,hq,0,by simp⟩⟩

end

end RunnerAnchor
