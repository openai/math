module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Drawer.Invoices
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Word.Edition
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Drawer
import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Tail

/-!
# Direct envelope pressure formulas in a trial
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open ArithmeticIntersections Arith Duration Filter

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
    [HaveSys] {B : Base} {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
    [LengthComplete B.R.G] {f : Festival B P R}
    {w : Word l} (t : Lab.Trial (studio S f p) w)
    (e : t.I → (B.prime p).Eval)

local notation "q" => t.U.f

namespace Lab.Trial

abbrev atMean := globalDrawer t.r.station w.a f t.s
abbrev atEval := evalDrawer t.r.station w.a f t.s e

lemma mean_small : t.atMean.Small q := by
  rcases t.allowed.long with h|h
  · exact .of_forall fun i x => rectangle_small_time f _ _ t.s i (h i) x
  · filter_upwards [h.pos] with i hi
    exact rectangle_small f _ _ (time _ t.s.T) _ (fun _ => div_nonneg hi.le (sq_nonneg _))

lemma eval_small [Complete B.R] : (t.atEval e).Small q := by
  filter_upwards [t.mean_small] with i hi
  intro x
  have h := (B.prime p).allBounded
    (rectangle_bound f t.r.station w.a (time t.r.station t.s.T) i x)
  let X := t.atMean.E i x
  change (B.prime p).sections.rep X (e i) ≤ 0
  rw [← (B.prime p).sections.rep_zero_exact _ (e i)]
  exact h.le (LMS.Sections.good_zero ..) (hi x) _

variable {D : Diadem w.rise} {X : D.Rig} {c : Column X}
    (b : (studio S f p).Bulletin w) (ed : w.Edition D X c (studio S f p))
include b ed

private lemma resolve {L : t.I → Type*} [∀ i, Lattice (L i)]
    [∀ i, Ranked (L i)] [∀ i, BT (L i)]
    {d : Drawer (t.r.station.poses w.a) L} {r} (hr : d.Records t.test r)
    (sd : d.Small q) :
    (∀ cloud, d.Tail t.test q (c.upstairs cloud) (w.costs D X t.r)) ∧
    d.Absolute t.test q (∑ i, c.mass 0 i) w.Unary := by
  have := t.valid.ci
  have a := Drawer.receipt hr (b.sound t)
  rw [← ed.degree]
  refine ⟨fun cloud => a.tail sd ed.honest ?_ (ed.forecast t _ cloud), a.absolute sd
    (b.absolute t _) (b.saturation t _)⟩
  intro h
  obtain ⟨H,hH⟩ := ed.bounded h
  exact ⟨H, fun _ => (le_abs_self _).trans (hH _ _)⟩

theorem atMean_result :
    (∀ cloud, t.atMean.Tail t.test q (c.upstairs cloud) (w.costs D X t.r)) ∧
    t.atMean.Absolute t.test q (∑ i, c.mass 0 i) w.Unary :=
  resolve t b ed (global_records _ _ _ _ _) t.mean_small

theorem atEval_result [Complete B.R] :
    (∀ cloud, (t.atEval e).Tail t.test q (c.upstairs cloud) (w.costs D X t.r)) ∧
    (t.atEval e).Absolute t.test q (∑ i, c.mass 0 i) w.Unary :=
  resolve t b ed (eval_records _ _ _ _ _ _) (t.eval_small e)

end Lab.Trial

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
