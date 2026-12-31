module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Approx
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco

/-! # Evaluation of lift entries in meromorphic coefficients -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions

variable {k : Type} [Field k]
variable {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
variable {D : Display k} {P : Type}
variable (L : Orders D P) (X : D.Test) (F : Panel K b X.base.unop)

/-- The meromorphic localization sees the opens. -/
def Reach (d : Deco X.base.unop) : Prop :=
  ∀ s, Reg.Lands d.mer ((L.patch s).on X)

namespace Reach

variable {L X} {d : Deco X.base.unop} (h : Reach L X d)
variable {s s' : L.S}

/-- Meromorphic evaluation. -/
def map (s) : L.O s X ⟶ d.Mer := Reg.evalO d.mer (h s)

lemma inc_map (s) : L.inc s X ≫ h.map s = d.mer :=
  Reg.inc_evalO ..

/-- Evaluation of tropical terms. -/
abbrev eval (s) := Trop.map (h.map s).hom

variable {F}
lemma eval_inc (E) :
    h.eval s (Trop.map (incCut L X F s).hom E) =
      Trop.map (F.cut ≫ d.mer).hom E := by
  rw [eval, ← trop_comp, incCut, Category.assoc, h.inc_map]

lemma eval_map {D' : Display k} {P' : Type} {L' : Orders D' P'} {X' : D'.Test}
    {d' : Deco X'.base.unop} (h' : Reach L' X' d') {s'} {g : X.base.unop ⟶ X'.base.unop}
    (f : d.Hom d' g)
    (hp : (L'.patch s').on X' ≤ preim g.hom.toRingHom ((L.patch s).on X)) (E) :
    h'.eval s' (Trop.map (Reg.pullO g hp).hom E) = Trop.map f.merMap.hom (h.eval s E) := by
  rw [eval, eval, ← trop_comp, ← trop_comp, map, map, Reg.pullO_evalO, Reg.evalO_comp]
  rw [Reg.congr_evalO (h' := _) f.mer_merMap]

variable [AddCommGroup P] [Module ℝ P] [Lattice P] [L.Law]

lemma eval_res (hs : s ≤ s') (E) :
    h.eval s' (Trop.map (L.res hs X).hom E) = h.eval s E := by
  rw [eval, ← trop_comp, map, Orders.res, Reg.resO_evalO]
  rfl

end Reach

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
