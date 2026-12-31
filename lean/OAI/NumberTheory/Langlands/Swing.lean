module

public import OAI.NumberTheory.Langlands.TransformationBasic
public import OAI.NumberTheory.Langlands.FunctorStrict
import OAI.NumberTheory.Langlands.LiftFrames

/-!
# Tensor functors up to natural tensor isomorphism
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {A B C D : Ac} [Tensor A] [Tensor B] [Tensor C] [Tensor D]

def Swing (F G : TFun A B) : Prop := Nonempty (TI F G)

namespace Swing

open scoped Ac

scoped infix:50 " ≋ₜ " => Swing
scoped infixr:75 " ⋙ₜ " => TFun.seq

@[refl] theorem refl (F : TFun A B) : F ≋ₜ F := ⟨.refl _⟩

variable {F G H : TFun A B}

@[symm] theorem symm (h : F ≋ₜ G) : G ≋ₜ F :=
  h.map TI.symm

theorem trans (h : F ≋ₜ G) (k : G ≋ₜ H) : F ≋ₜ H :=
  let ⟨i⟩ := h
  k.map (TI.trans i)

instance : Trans (Swing (A := A) (B := B)) Swing Swing := ⟨trans⟩

theorem pre (h : F ≋ₜ G) (K : TFun C A) : K ⋙ₜ F ≋ₜ K ⋙ₜ G :=
  h.map fun t => t.pre K

theorem post (h : F ≋ₜ G) (K : TFun B C) : F ⋙ₜ K ≋ₜ G ⋙ₜ K :=
  h.map fun t => t.post K

theorem assoc (X : TFun A B) (Y : TFun B C) (Z : TFun C D) :
    (X ⋙ₜ Y) ⋙ₜ Z ≋ₜ X ⋙ₜ Y ⋙ₜ Z := by rw [TFun.seq_assoc]

theorem of_full {K : TFun B C} (hk : K.Full) (hk' : K.Faithful)
    (h : F ⋙ₜ K ≋ₜ G ⋙ₜ K) :

    F ≋ₜ G := by
  obtain ⟨e⟩ := h
  obtain ⟨i,_⟩ := e.lift_faithful hk' fun X =>
    ⟨hk.preimageIso hk' (e.app X),hk.map_preimage _⟩
  exact ⟨i⟩

theorem lift_full {P : TFun A C} {K : TFun B C} (hk : K.Full) (hk' : K.Faithful)
    (h : ∀ X, ∃ Y, Nonempty (IsoA (K Y) (P X))) :
    ∃ F : TFun A B, F ⋙ₜ K ≋ₜ P := by
  let l : P.LiftFrames K.toAF := {
    has := fun _ _ _ => True
    exists_has X := by obtain ⟨Y,⟨i⟩⟩ := h X; exact ⟨Y,i,trivial⟩
    carries := by
      intro _ _ i _ _ j _ _ f
      obtain ⟨g,hg⟩ := hk (i.hom ≫ₐ P.map f ≫ₐ j.inv)
      exact ⟨g,by simp [AF.Carries,hg]⟩
  }
  obtain ⟨F,e,_⟩ := l.tensor (s := K) (g := P) hk' ⟨trivial, by intros; trivial⟩
  exact ⟨F,⟨e⟩⟩

structure Roofs (F : TFun A B) : Prop where
  cover : F.EssSurj
  lift : ∀ ⦃X Y⦄ (f : Mor (F X) (F Y)),
    ∃ (Z : A) (a : Mor Z X) (b : Mor Z Y), (F.map a).IsIso ∧ F.map a ≫ₐ f = F.map b

theorem Roofs.factor {P : TFun A C} {K : TFun C D} {Q : TFun B D}
    (h : Roofs F) (hk : K.Faithful) (j : P ⋙ₜ K ≋ₜ F ⋙ₜ Q)
    (inv : ∀ {X Y} (f : Mor X Y), (F.map f).IsIso → (P.map f).IsIso) :
    ∃ G : TFun B C, G ⋙ₜ K ≋ₜ Q ∧ F ⋙ₜ G ≋ₜ P := by
  obtain ⟨e⟩ := j
  have lift {X Y} (f : Mor (F X) (F Y)) :
      ∃ g, K.Carries (e.app X) (e.app Y) g (Q.map f) := by
    obtain ⟨Z,a,b,i,h⟩ := h.lift f
    refine ⟨(inv a i).iso.inv ≫ₐ P.map b, ?_⟩
    have comm {U V} (g : Mor U V) : K.map (P.map g) ≫ₐ (e.app V).hom =
        (e.app U).hom ≫ₐ Q.map (F.map g) := e.natural g
    unfold AF.Carries
    rw [← (K.map_isIso (inv a i)).cancel_left, ← Mor.seq_assoc, ← K.map_seq]
    have eq : P.map a ≫ₐ (inv a i).iso.inv ≫ₐ P.map b = P.map b :=
      (inv a i).iso.hom_inv_seq _
    rw [eq, comm, ← Mor.seq_assoc (K.map _), comm, Mor.seq_assoc, ← Q.map_seq, h]
  obtain ⟨G,e',k,_⟩ := e.lift_square h.cover hk lift
  exact ⟨G, ⟨e'⟩, ⟨k.symm⟩⟩

theorem Roofs.reflect {P Q : TFun B C} (h : Roofs F) (j : F ⋙ₜ P ≋ₜ F ⋙ₜ Q) : P ≋ₜ Q := by
  obtain ⟨e⟩ := j
  have ehr {X Y} (f : Mor (F X) (F Y)) :
      P.map f ≫ₐ (e.app Y).hom = (e.app X).hom ≫ₐ Q.map f := by
    obtain ⟨Z,a,b,i,h⟩ := h.lift f
    have k {X Y} (g : Mor X Y) : P.map (F.map g) ≫ₐ (e.app Y).hom =
        (e.app X).hom ≫ₐ Q.map (F.map g) := e.natural g
    rw [← (P.map_isIso i).cancel_left, ← Mor.seq_assoc, ← P.map_seq,
      ← Mor.seq_assoc (P.map (F.map a)), k, Mor.seq_assoc, ← Q.map_seq, h, k]
  let i := h.cover.iso
  let u X := (P.iso (i X)).symm.trans ((e.app _).trans (Q.iso (i X)))
  have un {W X} (f : Mor (F W) X) :
      P.map f ≫ₐ (u X).hom = (e.app W).hom ≫ₐ Q.map f := by
    change _ ≫ₐ P.map (i X).inv ≫ₐ (e.app _).hom ≫ₐ Q.map (i X).hom = _
    rw [← Mor.seq_assoc, ← P.map_seq, ← Mor.seq_assoc, ehr,
      Mor.seq_assoc, ← Q.map_seq, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
  have un' {W X} (f : Mor X (F W)) :
      P.map f ≫ₐ (e.app W).hom = (u X).hom ≫ₐ Q.map f := by
    rw [← (P.map_isIso (i X).hom_isIso).cancel_left, ← Mor.seq_assoc, ← P.map_seq, ehr,
      ← Mor.seq_assoc (P.map _), un, Mor.seq_assoc, Q.map_seq]
  have natural {X Y} (f : Mor X Y) :
      P.map f ≫ₐ (u Y).hom = (u X).hom ≫ₐ Q.map f := by
    rw [← (P.map_isIso (i X).hom_isIso).cancel_left, ← Mor.seq_assoc, ← P.map_seq, un,
      ← Mor.seq_assoc (P.map _), un, Mor.seq_assoc, Q.map_seq]
  have mul (X Y) :
      (P.mul (F X) (F Y)).hom ≫ₐ (u _).hom =
      (e.app X).hom ⊗ₐ (e.app Y).hom ≫ₐ (Q.mul _ _).hom := by
    rw [← (Q.map_isIso (F.mul X Y).hom_isIso).cancel_right,
      Mor.seq_assoc, ← un', ← Mor.seq_assoc, Mor.seq_assoc (_ ⊗ₐ _)]
    exact e.mul X Y
  refine ⟨{ app := u, natural := natural, mul := ?_, unit := ?_ }⟩
  · intro X Y
    have is : (P.map (i X).hom ⊗ₐ P.map (i Y).hom).IsIso :=
      ((P.iso _).tensor (P.iso _)).hom_isIso
    rw [← is.cancel_left, ← Mor.seq_assoc, P.mul_nat, Mor.seq_assoc, natural,
      ← Mor.seq_assoc, mul, Mor.seq_assoc, ← Q.mul_nat,
      ← Mor.seq_assoc, tMap_seq_tMap, ← un, ← un, tMap_seq, Mor.seq_assoc]
  · rw [← (Q.map_isIso F.unit.hom_isIso).cancel_right, Mor.seq_assoc, ← un', ← Mor.seq_assoc]
    exact e.unit

end Swing

end OAI.NumberTheory.Langlands
