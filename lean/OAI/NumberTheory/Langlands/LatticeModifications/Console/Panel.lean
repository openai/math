module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import OAI.NumberTheory.Langlands.GenerationAPI
public import OAI.NumberTheory.Langlands.QLinear.QLinear
import OAI.CategoryTheory.Langlands.PiQLinear
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.PiAbel
import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.AFExact

/-!
# Joint PP generation with a charge on each screen
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Console

variable {I : Type} [Fintype I] {J W : Ac.{0}} [Abel W] [Measured W]

/-- Feed a raw additive category to finitely many displays.
The result lives in a common PP heart; it pays each screen exactly. -/
structure Panel (F : I → AF J W) (t : I → ℝ) where
  cat : Ac.{0}
  [ab : Abel cat]
  [meas : Measured cat]
  [q : QLinear cat]
  j : AF J cat
  E : I → AF cat W
  read (i) : AI (j.seq (E i)) (F i)
  generates : j.Generates
  exact (i) : (E i).Exact
  cost (X) : len cat X = ∑ i, t i * len W (E i X)
  detect {X Y} (f : Mor X Y) : (∀ i, (E i).map f = 0) → f = 0

attribute [instance] Panel.ab Panel.meas Panel.q

theorem Panel.make [QLinear W] [GenerationAPI] (F : I → AF J W) (t : I → ℝ)
    (h : ∀ i, 0 < t i) :
    Nonempty (Panel F t) := by
  let C : I → Ac := fun _ => W
  let l : Length (Ac.pi C) ℝ := {
    toFun X := ∑ i, t i * len W (X i)
    zero := by
      change ∑ i, t i * len W 0 = _
      simp
    nonneg _ := Finset.sum_nonneg fun i _ => mul_nonneg (h i).le ((len W).nonneg _)
    add he := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(len W).add ((ShortExactA.pi_iff ..).mp he i), mul_add]
  }
  have lf : l.Faithful := by
    intro X hx
    change ∑ i, t i * len W (X i) = 0 at hx
    apply Mor.pi_ext
    intro i
    have m := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (h i).le ((len W).nonneg _)).mp hx i (Finset.mem_univ i)
    exact len_faithful W _ ((mul_eq_zero.mp m).resolve_left (h i).ne')
  let : Measured (Ac.pi C) := ⟨l, lf⟩
  obtain ⟨D, a, m, j, k, hj, hk, ⟨s⟩⟩ := GenerationAPI.factor (AF.pi (C := C) F)
  refine ⟨{
    cat := D
    q := ⟨fun X n h => hk.faithful_one.of_map_isIso (by
      have a (n : ℕ) : k.map (n • aid X) = n • aid (k X) := by
        induction n with
        | zero => simp
        | succ n ih => rw [succ_nsmul, k.map_add, k.map_aid, ih, succ_nsmul]
      rw [a]
      exact QLinear.isIso_nsmul_aid _ n h)⟩
    j := j
    E := fun i => k.seq (Ac.eval C i)
    read := fun i => s.post (Ac.eval C i)
    generates := hj
    exact := fun i => hk.exact.seq (Ac.eval_exact C i)
    cost := fun X => (hk.len_eq X).symm
    detect := ?_
  }⟩
  intro _ _ f hf
  apply hk.faithful_one
  rw [k.map_zero]
  exact Mor.pi_ext hf

end OAI.NumberTheory.Langlands.LatticeModifications.Console
