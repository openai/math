module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Col
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Tree
public import OAI.NumberTheory.Langlands.TensorCoherence
public import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Canonical maps between columns and words
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac

variable {C D : Ac}

namespace Pack

variable [Tensor C]
variable {X A Y B : C} {ι κ : Type} [Fintype ι] [Fintype κ]
variable (p : Pack X A ι) (q : Pack Y B κ)

def tensor : Pack (X ⊗ₒ Y) (A ⊗ₒ B) (ι × κ) :=
  (p.af (tRight Y)).join (q.af (tLeft A))

@[simp] theorem tensor_inc (i) :
    (p.tensor q).inc i = p.inc i.1 ⊗ₐ q.inc i.2 := by
  change p.inc i.1 ▷ₐ Y ≫ₐ A ◁ₐ q.inc i.2 = _
  rw [tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid]

@[simp] theorem tensor_proj (i) :
    (p.tensor q).proj i = p.proj i.1 ⊗ₐ q.proj i.2 := by
  change A ◁ₐ q.proj i.2 ≫ₐ p.proj i.1 ▷ₐ Y = _
  rw [tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid]

end Pack

namespace Col

def map (c : Col) {X Y : C} (f : Mor X Y) : Mor (c.eval X) (c.eval Y) :=
  (c.pack X).map (c.pack Y) f

def iso (c : Col) {X Y : C} (f : IsoA X Y) : IsoA (c.eval X) (c.eval Y) :=
  (c.pack X).iso (c.pack Y) f

def swap {c d : Col} (e : c.pos ≃ d.pos) (X : C) :
    IsoA (c.eval X) (d.eval X) :=
  (c.pack X).iso ((d.pack X).re e) (.refl _)

def af (c : Col) (F : AF C D) (X : C) :
    IsoA (c.eval (F X)) (F (c.eval X)) :=
  (c.pack _).iso ((c.pack _).af F) (.refl _)

def combine [Tensor C] {c d f : Col} (e : c.pos × d.pos ≃ f.pos) (X Y : C) :
    IsoA (c.eval X ⊗ₒ d.eval Y) (f.eval (X ⊗ₒ Y)) :=
  ((c.pack X).tensor (d.pack Y)).iso ((f.pack _).re e) (.refl _)

end Col

namespace Tree

abbrev ctx (w : Tree) : Ctx Unit := ⟨w.shape, fun _ => ()⟩

def ctxIso {w v : Tree} (e : w.pos ≃ v.pos) : w.ctx.Iso v.ctx := ⟨e, fun _ => rfl⟩

variable [Tensor C]

def iso (w : Tree) {X Y : C} (f : IsoA X Y) : IsoA (w.eval X) (w.eval Y) :=
  w.shape.iso (fun _ => f)

def reindex {w v : Tree} (e : w.pos ≃ v.pos) (X : C) : IsoA (w.eval X) (v.eval X) :=
  (ctxIso e).coh (fun _ => X)

def tmap [Tensor D] (F : TFun C D) (X : C) : (w : Tree) → IsoA (w.eval (F X)) (F (w.eval X))
  | .leaf => .refl _
  | .pair w v => ((w.tmap F X).tensor (v.tmap F X)).trans (F.mul _ _)

end Tree

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
