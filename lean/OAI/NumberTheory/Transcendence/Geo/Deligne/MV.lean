module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Excise
public import OAI.NumberTheory.Transcendence.Geo.Cx.Cart
public import OAI.NumberTheory.Transcendence.Geo.Point.Limits

/-!
# Mayer–Vietoris for presheaves on finite-type schemes

`MV` expresses excision for open and proper squares. Empty and square axioms.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

namespace Cx

variable {J : Type*} [Category* J] {F : J ⥤ Cx} {G : J ⥤ Cx}

def IsGEF (F : J ⥤ Cx) (b : ℤ) : Prop := ∀ i, (F.obj i).IsGE b
def BoundedBelowF (F : J ⥤ Cx) : Prop := ∃ b, IsGEF F b

lemma IsGEF.boundedBelow {b : ℤ} (h : IsGEF F b) : BoundedBelowF F := ⟨b,h⟩

lemma NatX.naturality_H_apply (a : NatX F G) {i j} (f : i ⟶ j) {n : ℤ}
    (x : (F.obj i).H n) :
    (G.map f).H n ((a.app i).H n x) = (a.app j).H n ((F.map f).H n x) := by
  simp only [← AddMonoidHom.comp_apply, ← Hom.comp_H, a.naturality]

@[implicit_reducible] def NatX.fiberX (a : NatX F G) : J ⥤ Cx where
  obj i := fiber (a.app i)
  map f := fiber.map (F.map f) (G.map f) (a.naturality f).symm
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp


lemma BoundedBelowF.fiberX (a : NatX F G) (h : BoundedBelowF F) (h' : BoundedBelowF G) :
    BoundedBelowF a.fiberX := by
  obtain ⟨b,h⟩ := h
  obtain ⟨c,k⟩ := h'
  exact ⟨_, fun i => fiber.isGE (h i) (k i)⟩

end Cx

namespace Deligne

variable {S T : Scheme.{0}}
  {F : (SFT S)ᵒᵖ ⥤ Cx} {G : (SFT S)ᵒᵖ ⥤ Cx}
  {X Y Z W : SFT S} {i : Z ⟶ X} {f : Y ⟶ X} {a : W ⟶ Z} {b : W ⟶ Y}

structure MV (F : (SFT S)ᵒᵖ ⥤ Cx) : Prop where
  empty {X : SFT S} : IsEmpty X.X → (F.obj (op X)).Acyclic
  square {X Y Z W : SFT S} {i : Z ⟶ X} {f : Y ⟶ X} {a : W ⟶ Z} {b : W ⟶ Y}
    (e : IsMVExcision i.hom f.hom) (h : IsPullback a.hom b.hom i.hom f.hom) :
    Cx.IsCart (F.map i.op) (F.map f.op) (F.map a.op) (F.map b.op)

lemma square_comm (F : (SFT S)ᵒᵖ ⥤ Cx) (h : IsPullback a.hom b.hom i.hom f.hom) :
    (F.map a.op).comp (F.map i.op) = (F.map b.op).comp (F.map f.op) := by
  simp only [← Cx.comp_eq, ← F.map_comp, ← op_comp, (SFT.isPullback_of_hom h).w]

namespace MV

lemma fiber (u : Cx.NatX F G) (hF : MV F) (hG : MV G) : MV u.fiberX where
  empty {X} h := Cx.fiber.acyclic_iff.mpr fun i => by
    have := hF.empty h i
    have := hG.empty h i
    exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0,Subsingleton.elim ..⟩⟩
  square e h := Cx.IsCart.fibers (u.naturality _).symm (u.naturality _).symm
    (u.naturality _).symm (u.naturality _).symm (hF.square e h) (hG.square e h)

lemma cart_iff {u : Cx.NatX F G} (hu : u.Qiso)
    (h : IsPullback a.hom b.hom i.hom f.hom) :
    Cx.IsCart (F.map i.op) (F.map f.op) (F.map a.op) (F.map b.op) ↔
      Cx.IsCart (G.map i.op) (G.map f.op) (G.map a.op) (G.map b.op) :=
  Cx.isCart_iff_of_cube _ _ _ _ (u.naturality _).symm (u.naturality _).symm
    (u.naturality _).symm (u.naturality _).symm (square_comm F h) (square_comm G h)
    (hu _) (hu _) (hu _) (hu _)

lemma iff_qiso {u : Cx.NatX F G} (hu : u.Qiso) : MV F ↔ MV G :=
  ⟨fun h => ⟨fun e => (hu _).acyclic_iff.mp (h.empty e),
    fun e k => (cart_iff hu k).mp (h.square e k)⟩,
   fun h => ⟨fun e => (hu _).acyclic_iff.mpr (h.empty e),
    fun e k => (cart_iff hu k).mpr (h.square e k)⟩⟩

lemma baseChange (hF : MV F) (u : S ⟶ T) :
    MV ((SFT.baseChangeFunctor u).op ⋙ F) where
  empty {X} h := hF.empty ⟨fun x => h.false ((X.cart u).hom x)⟩
  square {_ _ _ _ i f _ _} e h := hF.square
    (e.baseChange (SFT.comm_baseChange i u).pb (SFT.comm_baseChange f u).pb)
    (SFT.isPullback_hom (SFT.isPullback_baseChange (SFT.isPullback_of_hom h) u))

end MV
end Deligne
end OAI.NumberTheory.Transcendence
