import Squares

/-!
Once a square-compatible coloring has reached three times the largest
speed, each new vertex can be colored without changing earlier colors.
-/

namespace RunnerExtension

open Finset RunnerWords RunnerSquares

/-- A valid coloring of the prefix of J vertices. -/
def Valid (N J : ℕ) (V : Finset ℕ) (F : ℕ → ℤ) : Prop :=
  (∀ v ∈ V, ∀ i, v+i < J → ¬ (N:ℤ) ∣ window F v i) ∧
  ∀ a ∈ V, ∀ b ∈ V, ∀ i, a+b+i < J →
    quot N F a i + quot N F b (a+i) = quot N F b i + quot N F a (b+i)

lemma valid_iff {N H : ℕ} {V : Finset ℕ} {F : ℕ → ℤ} :
    Valid N (3*H) V F ↔ Colored N H V F ∧ Squares N H V F := Iff.rfl

variable {N J H : ℕ} {V : Finset ℕ} {F : ℕ → ℤ}

/-- Difference forced between the quotients of the incoming edges
at vertex J, read off from the two opposite edges. -/
def delta (N J : ℕ) (F : ℕ → ℤ) (a b : ℕ) : ℤ :=
  quot N F a (J-a-b) - quot N F b (J-a-b)

lemma triangle (h : Valid N J V F) (hp : ∀ v ∈ V, 0 < v)
    {a b c : ℕ} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hj : a+b+c ≤ J) :
    delta N J F a c - delta N J F b c = delta N J F a b := by
  have pa := hp a ha
  have pb := hp b hb
  have pc := hp c hc
  let i := J-a-b-c
  have hi : i + a + b + c = J := by unfold i; omega
  have hab := h.2 a ha b hb i (by omega)
  have hbc := h.2 b hb c hc i (by omega)
  have hca := h.2 c hc a ha i (by omega)
  unfold delta
  rw [show J-a-c = b+i by omega,show J-b-c = a+i by omega,show J-a-b = c+i by omega]
  omega

lemma remainder_bounds (hn : 0 < N) (h : Valid N J V F)
    {a i : ℕ} (ha : a ∈ V) (hi : a+i < J) :
    1 ≤ window F a i - N*quot N F a i ∧
      window F a i - N*quot N F a i ≤ (N:ℤ)-1 := by
  have hn' : (0:ℤ) < N := by exact_mod_cast hn
  have hz : window F a i % (N:ℤ) ≠ 0 :=
    fun e => h.1 a ha i hi (Int.dvd_of_emod_eq_zero e)
  have h1 := Int.emod_nonneg (window F a i) hn'.ne'
  have h2 := Int.emod_lt_of_pos (window F a i) hn'
  unfold quot
  rw [← Int.emod_def]
  omega

lemma realize {w k : ℤ} (hn : 0 < N) (hl : 1 ≤ w - N*k) (hu : w - N*k ≤ (N:ℤ)-1) :
    ¬ (N:ℤ) ∣ w ∧ w / (N:ℤ) = k := by
  have hn' : (0:ℤ) < N := by exact_mod_cast hn
  have he : w / (N:ℤ) = k := by
    apply le_antisymm
    · apply Int.le_of_lt_add_one
      rw [Int.ediv_lt_iff_lt_mul hn',add_mul,one_mul,mul_comm k]
      omega
    · rw [Int.le_ediv_iff_mul_le hn',mul_comm]
      omega
  refine ⟨fun hd => ?_,he⟩
  have h0 := Int.emod_eq_zero_of_dvd hd
  rw [Int.emod_def,he] at h0
  omega

/-- Every compatible prefix at or beyond the length threshold admits a
one-vertex extension. No change to its earlier values is necessary. -/
theorem extend (hn : 0 < N) (h : Valid N J V F) (hp : ∀ v ∈ V, 0 < v)
    (hm : ∀ v ∈ V, v ≤ H) (hj : 3*H ≤ J) :
    ∃ G : ℕ → ℤ, (∀ i < J, G i = F i) ∧ Valid N (J+1) V G := by
  rcases V.eq_empty_or_nonempty with he|hne
  · subst V
    exact ⟨F,fun _ _ => rfl,by simp [Valid]⟩
  obtain ⟨c,hc⟩ := hne
  let k (v : ℕ) := delta N J F v c
  let B (v : ℕ) := F (J-v) + N*k v
  have hk (a) (ha : a ∈ V) (b) (hb : b ∈ V) : k a - k b = delta N J F a b :=
    triangle h hp ha hb hc (by have := hm a ha; have := hm b hb; have := hm c hc; omega)
  have width (a) (ha : a ∈ V) (b) (hb : b ∈ V) : B a - B b ≤ (N:ℤ)-2 := by
    have pa := hp a ha
    have pb := hp b hb
    have hma := hm a ha
    have hmb := hm b hb
    have h1 := (remainder_bounds hn h ha (i := J-a-b) (by omega)).1
    have h2 := (remainder_bounds hn h hb (i := J-a-b) (by omega)).2
    unfold window at h1 h2
    rw [show a+(J-a-b) = J-b by omega] at h1
    rw [show b+(J-a-b) = J-a by omega] at h2
    have hd := congrArg (fun z : ℤ => (N:ℤ)*z) (hk a ha b hb)
    dsimp only [delta] at hd
    unfold B
    linarith only [hd,h1,h2]
  obtain ⟨m,hmem,hmax⟩ := V.exists_max_image B ⟨c,hc⟩
  let G (i : ℕ) := if i = J then B m + 1 else F i
  have old (i : ℕ) (hi : i < J) : G i = F i := if_neg hi.ne
  have prev (v i : ℕ) (hi : v+i < J) : window G v i = window F v i := by
    unfold window
    rw [old _ hi, old _ (by omega)]
  have previous (v i : ℕ) (hi : v+i < J) : quot N G v i = quot N F v i := by
    unfold quot
    rw [prev _ _ hi]
  have last (v) (hv : v ∈ V) (i : ℕ) (hi : v+i = J) :
      ¬ (N:ℤ) ∣ window G v i ∧ quot N G v i = k v := by
    have pv := hp v hv
    have hw : window G v i - N*k v = B m + 1 - B v := by
      unfold window
      rw [hi,old i (by omega),show G J = B m + 1 from if_pos rfl,show i = J-v by omega]
      unfold B
      ring
    apply realize hn
    · rw [hw]
      linarith only [hmax v hv]
    · rw [hw]
      linarith only [width m hmem v hv]
  refine ⟨G,old,?_,?_⟩
  · intro v hv i hi
    by_cases he : v+i = J
    · exact (last v hv i he).1
    rw [prev v i (by omega)]
    exact h.1 v hv i (by omega)
  · intro a ha b hb i hi
    have pa := hp a ha
    have pb := hp b hb
    rw [previous a i (by omega),previous b i (by omega)]
    by_cases he : a+b+i = J
    · rw [(last b hb _ (by omega : b+(a+i) = J)).2,
          (last a ha _ (by omega : a+(b+i) = J)).2]
      have e := hk a ha b hb
      unfold delta at e
      rw [show J-a-b = i by omega] at e
      omega
    rw [previous b _ (by omega : b+(a+i) < J),previous a _ (by omega : a+(b+i) < J)]
    exact h.2 a ha b hb i (by omega)

end RunnerExtension
