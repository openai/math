module

public import OAI.NumberTheory.ShaFiniteness.Initial.Tiles
import OAI.NumberTheory.ShaFiniteness.Initial.Fuse.Difference

/-!
A period calculation for slots. If a nonnegative quantity on slots,
bounded by slot width, sums to a fixed multiple of box length on
every tiling of a log-prime box (for infinitely many primes),
then it is proportional to width at every individual slot.
-/

@[expose] public section

namespace OAI.NumberTheory.ShaFiniteness.Menu
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square

variable {M : Menu} {t x y z : ℝ} {l l' : List M}

/-- Tiles covering a log-frequency interval. -/
def Path (t x y : ℝ) (l : List M) : Prop :=
  Stamp.Tiles t (Real.exp x) (Real.exp y) (l.map Subtype.val)

theorem path_nil : Path t x y ([] : List M) ↔ x = y := Real.exp_eq_exp

theorem path_cons {s : M} :
    Path t x y (s :: l) ↔ s.val.t = t ∧ s.val.a = Real.exp x ∧
      Path t (x + s.val.ell) y l := by
  rw [Path, List.map_cons, Stamp.Tiles, Path]
  refine and_congr_right (fun _ => and_congr_right (fun ha => ?_))
  rw [Real.exp_add, Band.ell, Real.exp_log (div_pos s.val.pos' s.val.pos),
    ← ha, mul_div_cancel₀ _ s.val.pos.ne']

theorem Path.append (h : Path t x y l) (k : Path t y z l') :
    Path t x z (l ++ l') := by
  induction l generalizing x with
  | nil =>
    rw [List.nil_append, path_nil.mp h]
    exact k
  | cons s l ih =>
    obtain ⟨ht, ha, hl⟩ := path_cons.mp h
    exact path_cons.mpr ⟨ht, ha, ih hl⟩

theorem Path.width (h : Path t x y l) :
    (l.map (fun s => s.val.width)).sum = t * (y-x) := by
  induction l generalizing x with
  | nil => simp [path_nil.mp h]
  | cons s l ih =>
    obtain ⟨ht, -, hl⟩ := path_cons.mp h
    rw [List.map_cons, List.sum_cons, ih hl, Stamp.width, ht]
    ring

private theorem short (all : ∀ s, s ∈ M) (ht : 0 < t)
    (h : x < y) (he : y ≤ x + Real.log 2) :
    ∃ l : List M, Path t x y l := by
  let s : Stamp :=
    { a := Real.exp x
      b := Real.exp y
      pos := Real.exp_pos _
      lt := Real.exp_lt_exp.mpr h
      t := t
      t_pos := ht
      b_le := by simpa [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<2), mul_comm] using Real.exp_le_exp.mpr he }
  exact ⟨[⟨s, all s⟩], by rw [Path, List.map_cons, Stamp.Tiles]; exact ⟨rfl, rfl, rfl⟩⟩

theorem exists_path (all : ∀ s, s ∈ M) (ht : 0 < t) (h : x ≤ y) :
    ∃ l : List M, Path t x y l := by
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt ((y-x) / Real.log 2)
  rw [div_lt_iff₀ pos] at hn
  induction n generalizing x with
  | zero => push_cast at hn; linarith
  | succ n ih =>
    push_cast at hn
    rcases h.eq_or_lt with he|he
    · exact ⟨[], path_nil.mpr he⟩
    by_cases k : y ≤ x + Real.log 2
    · exact short all ht he k

    obtain ⟨l, hl⟩ := short all ht (show x < x + Real.log 2 by linarith) le_rfl
    obtain ⟨q, hq⟩ := ih (le_of_not_ge k) (by linarith)
    exact ⟨_, hl.append hq⟩

/-- An exact length for the box law at thickness t. -/
def Exact (t : ℝ) (f : M → ℝ) (r z : ℝ) : Prop :=
  ∀ (x : ℝ) (l : List M), Path t x (x+z) l → (l.map f).sum = t * z * r

private theorem exact_sub (all : ∀ s, s ∈ M) (ht : 0 < t)
    {f : M → ℝ} {r : ℝ} (hy : Exact t f r y) (hz : Exact t f r z) (hz0 : 0 ≤ z) :
    Exact t f r (y-z) := by
  intro x l hl
  obtain ⟨q, hq⟩ := exists_path all ht (show x+(y-z) ≤ x+(y-z)+z by linarith)
  have k := hl.append hq
  rw [show x+(y-z)+z=x+y by ring] at k
  have e := hy _ _ k
  rw [List.map_append, List.sum_append, hz _ _ hq] at e
  linarith

/-- Two-prime rigidity with variable tile widths. -/
theorem lock (all : ∀ s, s ∈ M) (s : M)
    (f : M → ℝ) (nn : ∀ s, 0 ≤ f s) (bd : ∀ s, f s ≤ s.val.width)
    (r : ℝ) (logs : ∀ n : ℕ, ∃ p : Nat.Primes, n < p.val ∧
      Exact s.val.t f r (Real.log p.val)) :
    f s = s.val.width * r := by
  let t := s.val.t
  have ht : 0 < t := s.val.t_pos
  let P := fun z => 0 ≤ z ∧ Exact t f r z
  have d : s.val.ell ∈ closure {z | s.val.ell ≤ z ∧ P z} := by
    refine dense_differences P (fun h => h.1)
      (fun h k e => ⟨sub_nonneg.mpr e, exact_sub all ht h.2 k.2 k.1⟩) ?_ s.val.ell_pos.le
    intro n
    obtain ⟨p, hp, e⟩ := logs n
    exact ⟨p, hp, Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le), e⟩
  let G := {z | f s ≤ t*z*r} ∩ {z | t*z*r ≤ f s + t*(z-s.val.ell)}
  have c : IsClosed G := (isClosed_le (by fun_prop) (by fun_prop)).inter
    (isClosed_le (by fun_prop) (by fun_prop))
  suffices e : {z | s.val.ell ≤ z ∧ P z} ⊆ G by
    obtain ⟨h1, h2⟩ := closure_minimal e c d
    exact le_antisymm h1 (by simpa [Stamp.width, t] using h2)

  rintro z ⟨hz, -, he⟩
  let x := Real.log s.val.a
  obtain ⟨l, h⟩ := exists_path all ht (add_le_add_right hz x)
  have w := he x (s :: l)
    (path_cons.mpr ⟨rfl, (Real.exp_log s.val.pos).symm, h⟩)
  rw [List.map_cons, List.sum_cons] at w
  constructor
  · rw [Set.mem_ofPred, ← w]
    exact le_add_of_nonneg_right (List.sum_nonneg (by
      intro y hy; obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy; exact nn _))
  · rw [Set.mem_ofPred, ← w, ← add_sub_add_left_eq_sub z s.val.ell x, ← h.width]
    exact add_le_add le_rfl (List.sum_le_sum (fun i _ => bd i))

end OAI.NumberTheory.ShaFiniteness.Menu
