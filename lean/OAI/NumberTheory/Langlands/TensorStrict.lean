module

public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.AcBasic

/-! # Strict tensor functors -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable {C D E : Ac}

namespace IsoA

variable {X Y Z : C}

/-- Identity isomorphism (allowing propositional equality of objects). -/
def IsRefl (e : IsoA X Y) : Prop := ∃ h, e = ofEq h

@[simp] theorem isRefl_refl (X : C) : (refl X).IsRefl := ⟨rfl, rfl⟩

theorem IsRefl.unique {e e' : IsoA X Y} (h : e.IsRefl) (h' : e'.IsRefl) : e = e' := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := h'
  rfl

theorem IsRefl.trans {e : IsoA X Y} {e' : IsoA Y Z} (h : e.IsRefl) (h' : e'.IsRefl) :
    (e.trans e').IsRefl := by
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := h'
  refine ⟨rfl, IsoA.ext ?_⟩
  exact Mor.aid_seq _

theorem IsRefl.iso {e : IsoA X Y} (h : e.IsRefl) (F : AF C D) : (F.iso e).IsRefl := by
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, IsoA.ext (F.map_aid _)⟩

end IsoA

namespace STFun

variable [SemTensor C] [SemTensor D] [SemTensor E]

def Strict (F : STFun C D) : Prop :=
  ∀ X Y, (F.mul X Y).IsRefl

theorem strict_id (C : Ac) [SemTensor C] : (id C).Strict :=
  fun _ _ => IsoA.isRefl_refl _

theorem Strict.seq {F : STFun C D} {G : STFun D E}
    (h : F.Strict) (k : G.Strict) : (F.seq G).Strict :=
  fun X Y => (k _ _).trans ((h X Y).iso G.toAF)

theorem Strict.ext {F G : STFun C D} (h : F.Strict) (k : G.Strict)
    (e : F.toAF = G.toAF) : F = G := by
  obtain ⟨f, m, _⟩ := F
  obtain ⟨g, n, _⟩ := G
  change f = g at e
  subst g
  have eq : m = n := funext fun X => funext fun Y => (h X Y).unique (k X Y)
  subst n
  rfl

end STFun

namespace TFun

variable [Tensor C] [Tensor D] [Tensor E]

structure Strict (F : TFun C D) : Prop where
  mul : F.toSTFun.Strict
  unit : F.unit.IsRefl

theorem strict_id (C : Ac) [Tensor C] : (id C).Strict :=
  ⟨STFun.strict_id _, IsoA.isRefl_refl _⟩

theorem Strict.seq {F : TFun C D} {G : TFun D E}
    (h : F.Strict) (k : G.Strict) : (F.seq G).Strict :=
  ⟨h.mul.seq k.mul, k.unit.trans (h.unit.iso G.toAF)⟩

theorem Strict.ext {F G : TFun C D} (h : F.Strict) (k : G.Strict)
    (e : F.toAF = G.toAF) : F = G := by
  obtain ⟨f, u, _⟩ := F
  obtain ⟨g, v, _⟩ := G
  have eq : f = g := h.mul.ext k.mul e
  subst g
  have eq : u = v := h.unit.unique k.unit
  subst v
  rfl

end TFun

end OAI.NumberTheory.Langlands
