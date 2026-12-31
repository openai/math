module

public import OAI.NumberTheory.Langlands.RawPP.Hom.PPFactor
import OAI.NumberTheory.Langlands.RawPP.Valid

/-!
# Quotient by a congruence

In particular the lattice structure descends. By the representation theorem,
the quotient has a model.
-/

namespace OAI.NumberTheory.Langlands.PP

variable {C : Ac}

/-- Congruence on a PP system. -/
public structure Congruence (S : PP C) (r : ∀ {X}, S.pred X → S.pred X → Prop) : Prop where
  equivalence {X} : Equivalence (r (X := X))
  sup {X} {p p' q q' : S.pred X} : r p p' → r q q' → r (p ⊔ q) (p' ⊔ q')
  inf {X} {p p' q q' : S.pred X} : r p p' → r q q' → r (p ⊓ q) (p' ⊓ q')
  map {X Y} (f : Mor X Y) {p q} : r p q → r (S.map f p) (S.map f q)
  pre {X Y} (f : Mor X Y) {p q} : r p q → r (S.pre f p) (S.pre f q)

namespace Congruence

variable {S : PP C} {r : ∀ {X}, S.pred X → S.pred X → Prop} (h : S.Congruence r)

def setoid (X) : Setoid (S.pred X) := ⟨r,h.equivalence⟩
def Q (X) := Quotient (h.setoid X)

variable {X : C}

def mkQ (p : S.pred X) : h.Q X := Quotient.mk _ p

theorem surj : Function.Surjective (h.mkQ (X := X)) := Quotient.mk_surjective

instance : Max (h.Q X) := ⟨Quotient.map₂ (· ⊔ ·) (fun _ _ hp _ _ hq => h.sup hp hq)⟩
instance : Min (h.Q X) := ⟨Quotient.map₂ (· ⊓ ·) (fun _ _ hp _ _ hq => h.inf hp hq)⟩

instance : Lattice (h.Q X) := by
  refine Lattice.mk' ?_ ?_ ?_ ?_ ?_ ?_
  · rw [h.surj.forall₂]
    exact fun a b => congrArg h.mkQ (sup_comm a b)
  · rw [h.surj.forall₃]
    exact fun a b c => congrArg h.mkQ (sup_assoc a b c)
  · rw [h.surj.forall₂]
    exact fun a b => congrArg h.mkQ (inf_comm a b)
  · rw [h.surj.forall₃]
    exact fun a b c => congrArg h.mkQ (inf_assoc a b c)
  · rw [h.surj.forall₂]
    exact fun a b => congrArg h.mkQ (show a ⊔ a ⊓ b = a from sup_inf_self)
  · rw [h.surj.forall₂]
    exact fun a b => congrArg h.mkQ (show a ⊓ (a ⊔ b) = a from inf_sup_self)

instance : BoundedOrder (h.Q X) where
  top := h.mkQ ⊤
  bot := h.mkQ ⊥
  le_top x := by
    obtain ⟨p,rfl⟩ := h.surj x
    exact inf_eq_left.mp (congrArg h.mkQ (inf_top_eq p))
  bot_le x := by
    obtain ⟨p,rfl⟩ := h.surj x
    exact sup_eq_right.mp (congrArg h.mkQ (bot_sup_eq p))

def raw : RawPP C where
  pred := h.Q
  latt := inferInstance
  bound := inferInstance
  map f := Quotient.map (S.map f) (fun _ _ => h.map f)
  pre f := Quotient.map (S.pre f) (fun _ _ => h.pre f)

def cls : S.Hom h.raw :=
  ⟨h.mkQ, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

include h in
/-- Quotient existence. -/
public theorem exists_quotient :
    ∃ (T : PP C) (f : S.Hom T), f.Surjective ∧
      ∀ {X} (p q : S.pred X), f p = f q ↔ r p q :=
  ⟨⟨h.raw, h.cls.sound_of_surjective (fun y => h.surj y) S.sound⟩, h.cls,
    fun _ y => h.surj y, fun _ _ => Quotient.eq⟩

end Congruence

end OAI.NumberTheory.Langlands.PP
