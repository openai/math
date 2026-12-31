module

public import OAI.NumberTheory.Langlands.ED.StrictGauge
public import OAI.NumberTheory.Langlands.ED.Gauge.Transport
public import OAI.NumberTheory.Langlands.ResolutionArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Reframe
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormPoleBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap

/-!
# Transport of strict gauges
-/

noncomputable section
namespace OAI.NumberTheory.Langlands
@[expose] public section
open scoped Ac
open ArithmeticIntersections

variable {R S : Arith}

lemma ArithmeticIntersections.Arith.Bundle.rat_iff_finite_form_pole
    (X Y : R.Bundle) (f : Mor X.gen Y.gen) :
    X.Rat Y f ↔ X.form.pole Y.form f < ⊤ := by
  rw [Arith.Form.pole_lt_top, Arith.Bundle.bip_form, Arith.Bundle.rational_form]
  rfl

namespace ED.Gauge

variable [Division] {d : Type} [Fintype d]
variable {A D : Diagram d R.B} {X : R.Bundle} {g : Gauge A X}

lemma Strict.based (h : g.Strict) : g.Based :=
  (Arith.Form.pole_hom_finite ..).mp
    ((Arith.Bundle.rat_iff_finite_form_pole ..).mp (h 0).hom.rat)

lemma Strict.pad (h : g.Strict) (Z : R.Bundle) : (g.pad Z).Strict :=
  fun W => (h W).tensor (Arith.Bundle.strictIso_refl _)

lemma Strict.rebase (h : g.Strict) {Y i} (hi : X.StrictIso Y i) : (g.rebase Y i).Strict :=
  fun W => (h W).trans hi

lemma Strict.change (h : g.Strict) (i : ∀ W, IsoA (D W) (A W)) : (g.change i).Strict :=
  fun W => (Arith.Bundle.strictIso_mapIso _ _ (R.obj.iso (i W))).trans (h W)

lemma Strict.post (h : g.Strict) (m : Arith.AddMap R S)
    (hm : ∀ {X Y : R.Bundle} {f}, X.Strict Y f →
      (m.bundle X).Strict (m.bundle Y) (m.g.map f)) :
    (g.post m).Strict :=
  fun W => ⟨hm (h W).hom, hm (h W).inv⟩

variable {C : Ac} {F : AF C R.B} {G : AF C S.B}
variable {X : C} (g : Gauge A (F.bundle X)) (m : Arith.BasedAddMap F G)

/-- Along a based functor. -/
def push : Gauge (A.post m.bundleAF) (G.bundle X) :=
  (g.post m.toAddMap).rebase _ (m.giso X)

lemma op_push {W V} (a : Division.Arrow W V) :
    (g.push m).op a = m.arrow (g.op a) := by
  rw [push, op_rebase, op_post]
  rfl

lemma lat_push (W) :
    (g.push m).lat W = (m.form (g.lat W)).reframe (m.giso X) := by
  rw [push, lat_rebase, lat_post]

variable {g}

lemma Strict.push (h : g.Strict)
    (hm : ∀ {X Y : R.Bundle} {f}, X.Strict Y f →
      (m.bundle X).Strict (m.bundle Y) (m.g.map f)) :
    (g.push m).Strict :=
  (h.post m.toAddMap hm).rebase (Arith.Bundle.strictIso_mapIso (m.bundle (F.bundle X))
    (G.bundle X) (m.ciso X))

end ED.Gauge
end
end OAI.NumberTheory.Langlands
