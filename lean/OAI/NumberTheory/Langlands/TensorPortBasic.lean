module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Tensor ports

A port from X to Y identifies Y with X tensored by a passive object;
equality is modulo isomorphism on the passive factor. This way,
in specifying coherent placement systems, we needn't also make coherent
choices of complements. A port can act e.g. on predicates, lattices, or
endomorphisms by passive extension.

Write `Port.mk P e` for `e : IsoA (X ⊗ₒ P) Y`.
See `Port.mk_eq_mk`. Use `Port.ind`, `Port.lift`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] {X Y Z : C}

/-- Presentation of a tensor port. -/
structure PortRep (X Y : C) where
  passive : C
  iso : IsoA (X ⊗ₒ passive) Y

def PortRep.rel (p q : PortRep X Y) : Prop :=
  ∃ e : IsoA p.passive q.passive, X ◁ₐ e.hom ≫ₐ q.iso.hom = p.iso.hom

instance PortRep.setoid (X Y : C) : Setoid (PortRep X Y) where
  r := rel
  iseqv := {
    refl p := ⟨.refl _, by simp⟩
    symm := by
      rintro p q ⟨e, h⟩
      refine ⟨e.symm, ?_⟩
      rw [← h, ← Mor.seq_assoc, ← wl_seq, IsoA.symm_hom, IsoA.inv_hom, tMap_aid, Mor.aid_seq]
    trans := by
      rintro p q r ⟨e, h⟩ ⟨e', h'⟩
      exact ⟨e.trans e', by rw [IsoA.trans_hom, wl_seq, Mor.seq_assoc, h', h]⟩
  }

/-- Tensor port from X to Y. -/
def Port (X Y : C) := Quotient (PortRep.setoid X Y)

namespace Port

def mk (P : C) (e : IsoA (X ⊗ₒ P) Y) : Port X Y := Quotient.mk _ ⟨P, e⟩

theorem mk_eq_mk {P Q : C} {f : IsoA (X ⊗ₒ P) Y} {g : IsoA (X ⊗ₒ Q) Y} :
    mk P f = mk Q g ↔ ∃ e : IsoA P Q, X ◁ₐ e.hom ≫ₐ g.hom = f.hom :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

@[elab_as_elim, cases_eliminator, induction_eliminator]
theorem ind {motive : Port X Y → Prop} (mk : ∀ P f, motive (Port.mk P f))
    (p : Port X Y) : motive p :=
  Quotient.inductionOn p fun r => mk r.passive r.iso

theorem exists_mk (p : Port X Y) : ∃ P f, p = mk P f := by
  induction p
  exact ⟨_, _, rfl⟩

def lift {α : Sort*} (a : ∀ P : C, IsoA (X ⊗ₒ P) Y → α)
    (ha : ∀ P f Q g (e : IsoA P Q), X ◁ₐ e.hom ≫ₐ g.hom = f.hom → a P f = a Q g) :
    Port X Y → α :=
  Quotient.lift (fun r => a r.passive r.iso) (by
    rintro p q ⟨e, h⟩; exact ha _ _ _ _ e h)

@[simp] theorem lift_mk {α : Sort*} (a : ∀ P : C, IsoA (X ⊗ₒ P) Y → α)
    (ha) (P f) : lift a ha (mk P f) = a P f := rfl

def ofIso (e : IsoA X Y) : Port X Y :=
  mk (tUnit C) ((tRUnit X).trans e)

def refl (X : C) : Port X X :=
  ofIso (.refl X)

def inl (X Y : C) : Port X (X ⊗ₒ Y) :=
  mk Y (.refl _)

def inr (X Y : C) : Port Y (X ⊗ₒ Y) :=
  mk X (tBraid Y X)

/-- Sequential composition. -/
def trans (p : Port X Y) (q : Port Y Z) : Port X Z :=
  Quotient.liftOn₂ p q
    (fun a b => mk (a.passive ⊗ₒ b.passive) ((tAssoc ..).symm.trans
      ((a.iso.tensor (.refl _)).trans b.iso)))
    (by
      rintro a b a' b' ⟨e, he⟩ ⟨f, hf⟩
      refine mk_eq_mk.mpr ⟨e.tensor f, ?_⟩
      simp only [IsoA.tensor_hom, IsoA.trans_hom, IsoA.symm_hom, IsoA.refl_hom]
      rw [← Mor.seq_assoc, tAssoc_inv_nat, Mor.seq_assoc]
      congr 1
      rw [← Mor.seq_assoc, tMap_seq_tMap, he, Mor.seq_aid, ← wr_seq_wl, Mor.seq_assoc, hf])

theorem trans_mk (P Q : C) (f : IsoA (X ⊗ₒ P) Y) (g : IsoA (Y ⊗ₒ Q) Z) :
    (mk P f).trans (mk Q g) =
      mk (P ⊗ₒ Q) ((tAssoc ..).symm.trans ((f.tensor (.refl _)).trans g)) :=
  rfl

/-- Apply a tensor functor. -/
def map {D : Ac} [Tensor D] (p : Port X Y) (F : TFun C D) : Port (F X) (F Y) :=
  lift (fun P f => mk (F P) ((F.mul X P).trans (F.iso f)))
    (by
      intro P f Q g e h
      refine mk_eq_mk.mpr ⟨F.iso e, ?_⟩
      have he := F.mul_nat (aid X) e.hom
      rw [F.map_aid] at he
      change (F X) ◁ₐ F.map e.hom ≫ₐ (F.mul X Q).hom ≫ₐ F.map g.hom =
        (F.mul X P).hom ≫ₐ F.map f.hom
      rw [← Mor.seq_assoc, he, Mor.seq_assoc, ← F.map_seq, h]) p

theorem map_mk {D : Ac} [Tensor D] (P : C) (f : IsoA (X ⊗ₒ P) Y) (F : TFun C D) :
    (mk P f).map F = mk (F P) ((F.mul X P).trans (F.iso f)) :=
  rfl

end Port
end OAI.NumberTheory.Langlands
