import Reduction

/-!
A finite certificate uses a common list of rational times. Recursively
choose the greatest remaining speed, discarding times it disallows.
The example checks the full real-speed statement through four runners.
-/

namespace RunnerCertificate

open Finset Restoration RunnerReduction

abbrev Sample := ℕ × ℕ

def accepts (N x : ℕ) (s : Sample) : Bool :=
  let r := (s.1*x)%s.2
  decide (0 < s.2 ∧ s.2 ≤ N*r ∧ N*r+s.2 ≤ N*s.2)

def covers (N : ℕ) : ℕ → ℕ → List Sample → Bool
  | 0, _, ts => !ts.isEmpty
  | k+1, H, ts => (List.range H).all fun a =>
      covers N k a (ts.filter (accepts N (a+1)))

theorem covers_spec {N m H : ℕ} {ts : List Sample} {V : Finset ℕ}
    (h : covers N m H ts = true) (hc : V.card = m)
    (hp : ∀ x ∈ V, 0 < x) (hb : ∀ x ∈ V, x ≤ H) :
    ∃ s ∈ ts, ∀ x ∈ V, accepts N x s = true := by
  induction m generalizing H ts V with
  | zero =>
    have he := card_eq_zero.mp hc
    subst V
    cases ts with
    | nil => simp [covers] at h
    | cons s l => exact ⟨s,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨x,hx,hmax⟩ := V.exists_max_image id (card_pos.mp (by omega))
    have hx0 := hp x hx
    have hxb := hb x hx
    rw [covers,List.all_eq_true] at h
    have ha := h (x-1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel hx0] at ha
    have hlt (y : ℕ) (hy : y ∈ V.erase x) : y ≤ x-1 := by
      obtain ⟨hne,hy'⟩ := mem_erase.mp hy
      have hle : y ≤ x := hmax y hy'
      omega
    obtain ⟨s,hs,hw⟩ := ih ha (by rw [card_erase_of_mem hx,hc]; omega : (V.erase x).card = m)
      (fun _ hy => hp _ (mem_of_mem_erase hy)) hlt
    obtain ⟨hs,hgood⟩ := List.mem_filter.mp hs
    refine ⟨s,hs,fun y hy => ?_⟩
    by_cases he : y = x
    · subst y; exact hgood
    exact hw y (mem_erase.mpr ⟨he,hy⟩)

theorem accepts_sound {N x : ℕ} {s : Sample} (hn : 0 < N)
    (h : accepts N x s = true) :
    Far (1/(N:ℝ)) (((s.1:ℝ)/s.2)*x) := by
  obtain ⟨p,q⟩ := s
  simp only [accepts, decide_eq_true_eq] at h
  obtain ⟨hq,hl,hu⟩ := h
  let r := (p*x)%q
  let j := (p*x)/q
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have he : (r:ℝ)+q*j = p*x := by exact_mod_cast Nat.mod_add_div (p*x) q
  have hl' : (q:ℝ) ≤ N*r := by exact_mod_cast hl
  have hu' : (N:ℝ)*r+q ≤ N*q := by exact_mod_cast hu
  have he' : ((p:ℝ)/q)*x = j+(r:ℝ)/q := by
    rw [div_mul_eq_mul_div,div_eq_iff hq'.ne',add_mul,div_mul_cancel₀ _ hq'.ne']
    linarith only [he]
  apply far_of_lap (j := (j:ℤ)) (by positivity)
  change Lap _ (((p:ℝ)/q)*x) _
  rw [he',Lap,Int.cast_natCast]
  constructor
  · apply add_le_add_right
    rw [div_le_div_iff₀ hn' hq']
    linarith
  · rw [add_sub_assoc,add_le_add_iff_left]
    field_simp
    linarith

theorem certificate {V : Finset ℕ} {H : ℕ} {ts : List Sample}
    (hp : ∀ x ∈ V, 0 < x) (hb : ∀ x ∈ V, x ≤ H)
    (h : covers (V.card+1) V.card H ts = true) :
    ∃ t : ℝ, ∀ v ∈ V, Far (1/((V.card:ℝ)+1)) (t*v) := by
  obtain ⟨s,_,hs⟩ := covers_spec h rfl hp hb
  refine ⟨(s.1:ℝ)/s.2,fun v hv => ?_⟩
  simpa only [Nat.cast_succ] using accepts_sound (Nat.succ_pos _) (hs v hv)

def triples : List Sample :=
  [(1,4),(1,48),(1,3),(1,12),(1,16),(5,16),(3,16),(7,16),(1,24),(7,24),
   (5,48),(1,8),(3,11),(1,7),(5,12),(15,32),(9,28),(5,32),(3,7),(1,9)]

set_option maxHeartbeats 10000000 in
theorem triples_checked : covers 4 3 (height 3) triples = true := by
  decide +kernel

theorem four_runners : RealTest 3 := by
  apply real_of_integer
  intro V hv hp hb
  have h : V.card = 0 ∨ V.card = 1 ∨ V.card = 2 ∨ V.card = 3 := by omega
  rcases h with h|h|h|h
  · exact certificate (ts := [(0,1)]) hp hb (by rw [h]; decide)
  · exact certificate (ts := [(1,2)]) hp hb (by rw [h]; decide)
  · exact certificate (ts := [(1,2),(1,3),(1,6)]) hp hb (by rw [h]; decide)
  · exact certificate (ts := triples) hp hb (by rw [h]; exact triples_checked)

end RunnerCertificate
