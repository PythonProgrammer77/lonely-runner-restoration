import Chains

/-!
A finite distance-graph coloring criterion. Integer colors are read modulo
N. A lift F records the unwrapped colors, so a step of b or b+1 is
unambiguous even across the last color. Only vertices 0 through 2H-1
are used, where H bounds the speeds.
-/

namespace RunnerWords

open Finset RunnerChains Restoration

noncomputable section

def window (F : ℕ → ℤ) (v i : ℕ) : ℤ := F (v+i) - F i

/-- Proper distance coloring, with no restriction on successive steps. -/
def Proper (N H : ℕ) (V : Finset ℕ) (F : ℕ → ℤ) : Prop :=
  ∀ v ∈ V, ∀ i : ℕ, v+i < 2*H → ¬ (N:ℤ) ∣ window F v i

/-- A word whose letters are two consecutive integers. -/
def Binary (H : ℕ) (F : ℕ → ℤ) : Prop :=
  ∃ b : ℤ, ∀ i : ℕ, i+1 < 2*H → b ≤ F (i+1)-F i ∧ F (i+1)-F i ≤ b+1

/-- A weaker local condition, sufficient in conjunction with properness. -/
def Smooth (H : ℕ) (V : Finset ℕ) (F : ℕ → ℤ) : Prop :=
  ∀ v ∈ V, ∀ i : ℕ, v+i+1 < 2*H → |window F v (i+1) - window F v i| ≤ 1

theorem binary_smooth {H : ℕ} {F : ℕ → ℤ} (hb : Binary H F) (V : Finset ℕ) :
    Smooth H V F := by
  obtain ⟨b, h⟩ := hb
  intro v _ i hi
  have ha := h i (by omega)
  have hc := h (v+i) hi
  unfold window
  rw [← Nat.add_assoc]
  rw [abs_le]
  omega

/-- For a fixed length, all window sums lie strictly between the same
two consecutive multiples of N. -/
theorem window_band {N H : ℕ} {V : Finset ℕ} {F : ℕ → ℤ}
    (hN : 0 < N) (hp : Proper N H V F) (hs : Smooth H V F)
    {v : ℕ} (hv : v ∈ V) (i : ℕ) (hi : v+i < 2*H) :
    let l := window F v 0 / N
    (N:ℤ)*l+1 ≤ window F v i ∧ window F v i ≤ N*(l+1)-1 := by
  let l := window F v 0 / N
  change (N:ℤ)*l+1 ≤ window F v i ∧ window F v i ≤ N*(l+1)-1
  have hn : (0:ℤ) < N := by exact_mod_cast hN
  induction i with
  | zero =>
    have h0 := Int.emod_nonneg (window F v 0) hn.ne'
    have ht := Int.emod_lt_of_pos (window F v 0) hn
    have he := Int.emod_add_mul_ediv (window F v 0) N
    have hne : window F v 0 % (N:ℤ) ≠ 0 := fun hz =>
      hp v hv 0 hi (Int.dvd_of_emod_eq_zero hz)
    dsimp only [l]
    rw [mul_add, mul_one]
    omega
  | succ i ih =>
    have hprev := ih (by omega)
    have hd := hs v hv i hi
    have h1 : window F v (i+1) ≠ N*l := fun h => hp v hv _ hi ⟨l,h⟩
    have h2 : window F v (i+1) ≠ N*(l+1) := fun h => hp v hv _ hi ⟨l+1,h⟩
    rw [abs_le] at hd
    omega

/-- Count the same increments by sliding two window lengths past each other. -/
lemma rectangle (F : ℕ → ℤ) (a b : ℕ) :
    ∑ i ∈ range b, window F a i = ∑ i ∈ range a, window F b i := by
  simp only [window, sum_sub_distrib]
  have hl := sum_range_add F a b
  have hr := sum_range_add F b a
  rw [Nat.add_comm b a] at hr
  linarith

/-- Recover lap labels by using only the windows starting at zero. -/
theorem fits_of_smooth {H : ℕ} {V : Finset ℕ} {F : ℕ → ℤ}
    (hm : ∀ v ∈ V, v ≤ H) (hp : Proper (V.card+1) H V F) (hs : Smooth H V F) :
    Fits (fun v : ℕ => (v:ℝ)) (fun v => window F v 0 / ((V.card:ℤ)+1)) V := by
  let N := V.card+1
  let L := fun v => window F v 0 / (N:ℤ)
  have hn : 0 < N := Nat.succ_pos _
  intro a ha b hb
  have hal : ∑ _i ∈ range b, ((N:ℤ)*L a+1) ≤ ∑ i ∈ range b, window F a i := by
    apply sum_le_sum
    intro i hi
    exact (window_band hn hp hs ha i
      (by have := hm a ha; have := hm b hb; have := mem_range.mp hi; omega)).1
  have hbu : ∑ i ∈ range a, window F b i ≤ ∑ _i ∈ range a, ((N:ℤ)*(L b+1)-1) := by
    apply sum_le_sum
    intro i hi
    exact (window_band hn hp hs hb i
      (by have := hm a ha; have := hm b hb; have := mem_range.mp hi; omega)).2
  rw [rectangle] at hal
  have hab := hal.trans hbu
  simp only [sum_const, card_range, nsmul_eq_mul] at hab
  have h' : (b:ℝ)*(N*↑(L a)+1) ≤ (a:ℝ)*(N*(↑(L b)+1)-1) := by exact_mod_cast hab
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  unfold PairOK
  have e1 : (N:ℤ) = (V.card:ℤ)+1 := by simp [N]
  have e2 : (N:ℝ) = (V.card:ℝ)+1 := by simp [N]
  rw [← e1, ← e2, div_mul_eq_mul_div, one_mul, div_le_iff₀ hn']
  change (a:ℝ)+b ≤ ((a:ℝ)*(↑(L b)+1) - b*↑(L a))*N
  linarith only [h']

lemma floor_difference (x y : ℝ) :
    ⌊x⌋ ≤ ⌊x+y⌋ - ⌊y⌋ ∧ ⌊x+y⌋ - ⌊y⌋ ≤ ⌊x⌋ + 1 := by
  have h1 : (↑⌊x⌋:ℝ) + ⌊y⌋ < ↑⌊x+y⌋ + (1:ℝ) := by
    linarith [Int.floor_le x, Int.floor_le y, Int.lt_floor_add_one (x+y)]
  have h2 : (↑⌊x+y⌋:ℝ) < ↑⌊x⌋ + ↑⌊y⌋ + (2:ℝ) := by
    linarith [Int.lt_floor_add_one x, Int.lt_floor_add_one y, Int.floor_le (x+y)]
  have h1' : ⌊x⌋+⌊y⌋ < ⌊x+y⌋+1 := by exact_mod_cast h1
  have h2' : ⌊x+y⌋ < ⌊x⌋+⌊y⌋+2 := by exact_mod_cast h2
  omega

theorem binary_of_time {N H : ℕ} {V : Finset ℕ} {t : ℝ}
    (hn : 0 < N) (ht : ∀ v ∈ V, Far (1/(N:ℝ)) (t*v)) :
    ∃ F, Proper N H V F ∧ Binary H F := by
  let x := (N:ℝ)*t
  let F (i : ℕ) := ⌊x*i⌋
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  refine ⟨F, ?_, ⌊x⌋, ?_⟩
  · intro v hv i _ hdiv
    obtain ⟨k, hk⟩ := hdiv
    have hki : (↑⌊x*(v+i)⌋:ℝ) - ↑⌊x*i⌋ = (N:ℝ)*k := by
      unfold window F at hk
      push_cast at hk
      exact_mod_cast hk
    have hdist := ((far_iff_round _ _).mp (ht v hv)).trans (round_le (t*v) k)
    have hdiff : |x*v - N*k| < 1 := by
      rw [abs_lt]
      constructor <;> linarith only [hki, Int.floor_le (x*(v+i)), Int.lt_floor_add_one (x*i),
        Int.floor_le (x*i), Int.lt_floor_add_one (x*(v+i))]
    rw [show x*v-N*k = (t*v-k)*N by unfold x; ring, abs_mul, abs_of_pos hn'] at hdiff
    exact hdiff.not_ge ((div_le_iff₀ hn').mp hdist)
  · intro i _
    unfold F
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm (x*(i:ℝ))]
    exact floor_difference x (x*i)

theorem time_of_smooth {H : ℕ} {V : Finset ℕ} {F : ℕ → ℤ}
    (hv : ∀ v ∈ V, 0 < v) (hm : ∀ v ∈ V, v ≤ H)
    (hp : Proper (V.card+1) H V F) (hs : Smooth H V F) :
    ∃ t : ℝ, ∀ v ∈ V, Far (1/((V.card:ℝ)+1)) (t*v) := by
  have hl := fits_of_smooth hm hp hs
  have hp' : ∀ v ∈ V, (0:ℝ) < v := by
    intro v hv'
    exact_mod_cast hv v hv'
  obtain ⟨t,ht⟩ := (fits_iff hp').mp hl
  exact ⟨t, fun v hv' => far_of_lap (by positivity) (ht v hv')⟩

/-- The integer-speed problem is exactly a finite coloring problem with
two consecutive allowed step sizes. -/
theorem time_iff_binary {H : ℕ} {V : Finset ℕ} (hv : ∀ v ∈ V, 0 < v)
    (hm : ∀ v ∈ V, v ≤ H) :
    (∃ t : ℝ, ∀ v ∈ V, Far (1/((V.card:ℝ)+1)) (t*v)) ↔
    ∃ F, Proper (V.card+1) H V F ∧ Binary H F := by
  constructor
  · rintro ⟨t,ht⟩
    exact binary_of_time (t := t) (Nat.succ_pos _) (by simpa only [Nat.cast_add, Nat.cast_one] using ht)
  · rintro ⟨F,hp,hb⟩
    exact time_of_smooth hv hm hp (binary_smooth hb V)

/-- Only comparing adjacent windows of each prescribed length also works. -/
theorem time_iff_smooth {H : ℕ} {V : Finset ℕ} (hv : ∀ v ∈ V, 0 < v)
    (hm : ∀ v ∈ V, v ≤ H) :
    (∃ t : ℝ, ∀ v ∈ V, Far (1/((V.card:ℝ)+1)) (t*v)) ↔
    ∃ F, Proper (V.card+1) H V F ∧ Smooth H V F := by
  constructor
  · intro ht
    obtain ⟨F,hp,hb⟩ := (time_iff_binary hv hm).mp ht
    exact ⟨F,hp,binary_smooth hb V⟩
  · rintro ⟨F,hp,hs⟩
    exact time_of_smooth hv hm hp hs

end

end RunnerWords
