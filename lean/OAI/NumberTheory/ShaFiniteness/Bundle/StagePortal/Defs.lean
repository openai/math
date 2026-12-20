module

public import OAI.NumberTheory.ShaFiniteness.Bundle.ScoreScale
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Motion

/-!
# Stage portals

An exact length-preserving portal from families of stage objects of bounded
volume to objects in a new stage. Many choices may be necessary: the type
`P.Link X x` parametrizes ways of linking the source family X to target x.
Each link `l` gives transfer of cuts `l.cut`; for links `l`, `m` there is also
transfer of morphisms `l.map m`. See `OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal` for API.
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj

variable {I : Type}

/-- Family of stage objects. -/
abbrev ObFam (C : I → Stage) := ∀ i, (C i).Obj

abbrev ObFam.Arrow {C : I → Stage} (X Y : ObFam C) := ∀ i, X i ⟶ₒ Y i
abbrev ObFam.Cuts {C : I → Stage} (X : ObFam C) := ∀ i, (X i).Cut

abbrev ScoreScale.Fits (s : ScoreScale I) {C : I → Stage} (X : ObFam C) :=
  s.Bound fun i => (X i).vol

/-- Portal preserving lengths and the positive primitive calculus, with
the new objects (up to isomorphism) and subobjects all accounted for by
representative families. -/
structure StagePortal (s : ScoreScale I) (C : I → Stage) (D : Stage) where
  base (X : ObFam C) : s.Fits X → D.Obj
  transCut {X} (h : s.Fits X) : X.Cuts → (base X h).Cut
  transMap {X Y} (h : s.Fits X) (k : s.Fits Y) : X.Arrow Y → (base X h ⟶ₒ base Y k)

  transCut_top {X} (h : s.Fits X) :
    transCut h (fun _ => ⊤) = ⊤
  transCut_bot {X} (h : s.Fits X) :
    transCut h (fun _ => ⊥) = ⊥
  transCut_inf {X} (h : s.Fits X) (U V : X.Cuts) :
    transCut h (fun i => U i ⊓ V i) = transCut h U ⊓ transCut h V
  transCut_sup {X} (h : s.Fits X) (U V : X.Cuts) :
    transCut h (fun i => U i ⊔ V i) = transCut h U ⊔ transCut h V
  transCut_len {X} (h : s.Fits X) (U : X.Cuts) :
    s.Reads (fun i => len (U i)) (len (transCut h U))
  transMap_id {X} (h : s.Fits X) :
    transMap h h (fun i => (X i).id) = (base X h).id
  transMap_add {X Y} (h : s.Fits X) (k : s.Fits Y) (f g : X.Arrow Y) :
    transMap h k (fun i => f i + g i) = transMap h k f + transMap h k g
  transMap_comp {X Y Z} (h : s.Fits X) (k : s.Fits Y) (d : s.Fits Z)
    (g : Y.Arrow Z) (f : X.Arrow Y) :
    transMap h d (fun i => (g i).comp (f i)) = (transMap k d g).comp (transMap h k f)
  transCut_map {X Y} (h : s.Fits X) (k : s.Fits Y) (f : X.Arrow Y) (U : X.Cuts) :
    transCut k (fun i => (f i).map (U i)) = (transMap h k f).map (transCut h U)

  transCut_comap {X Y} (h : s.Fits X) (k : s.Fits Y) (f : X.Arrow Y) (V : Y.Cuts) :
    transCut h (fun i => (f i).comap (V i)) = (transMap h k f).comap (transCut k V)
  transCut_surj {X} (h : s.Fits X) : Function.Surjective (transCut h)
  covers (x : D.Obj) : ∃ X h, Nonempty (base X h ≅ₒ x)

namespace StagePortal

variable {s : ScoreScale I} {C : I → Stage} {D : Stage} (P : StagePortal s C D)

/-- Identification of a target object with the object induced by
a source family. -/
structure Link (X : ObFam C) (x : D.Obj) where
  bound : s.Fits X
  iso : P.base X bound ≅ₒ x

def root {X : ObFam C} (h : s.Fits X) : P.Link X (P.base X h) :=
  ⟨h, Iso.refl _⟩

theorem has {X : ObFam C} (h : s.Fits X) : ∃ x, Nonempty (P.Link X x) :=
  ⟨_, ⟨P.root h⟩⟩

theorem lift (x : D.Obj) : ∃ X, Nonempty (P.Link X x) := by
  obtain ⟨X,h,⟨e⟩⟩ := P.covers x
  exact ⟨X, ⟨⟨h, e⟩⟩⟩

namespace Link

variable {P} {X Y : ObFam C} {x y : D.Obj}
variable (l : P.Link X x) (m : P.Link Y y)

def cut (U : X.Cuts) : x.Cut :=
  l.iso.symm.hom.comap (P.transCut l.bound U)

def map (f : X.Arrow Y) : x ⟶ₒ y :=
  (m.iso.hom.comp (P.transMap l.bound m.bound f)).comp l.iso.symm.hom

def relink (e : x ≅ₒ y) : P.Link X y :=
  ⟨l.bound, l.iso.trans e⟩

end Link

/-- Compatibility with motion; time t in every source component corresponds
to time t in the target. Makes no assumptions on units of volume. -/
structure Swing (M : ∀ i, (C i).Motion) (N : D.Motion) where
  mapSemi {X Y x y} (l : P.Link X x) (m : P.Link Y y)
    (s : ℝ) (f : ∀ i, X i → Y i) (hf : ∀ i, (M i).Semi s _ _ (f i)) : x →+ y
  semi {X Y x y} (l : P.Link X x) (m : P.Link Y y) (s f hf) :
    N.Semi s x y (mapSemi l m s f hf)
  mapSemi_zero {X Y x y} (l : P.Link X x) (m : P.Link Y y) (f : X.Arrow Y) :
    mapSemi l m 0 (fun i => f i) (fun i => (M i).zero.mpr (f i).isHom) = (l.map m f).toAdd
  mapSemi_comp {X Y Z x y z} (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)
    (s t : ℝ) (f : ∀ i, X i → Y i) (hf : ∀ i, (M i).Semi s _ _ (f i))
    (g : ∀ i, Y i → Z i) (hg : ∀ i, (M i).Semi t _ _ (g i)) :
    mapSemi l n (s+t) (fun i a => g i (f i a)) (fun i => without_expected_type (M i).comp (hf i) (hg i)) =
      (mapSemi m n t g hg).comp (mapSemi l m s f hf)

end StagePortal

/-- Existence interface, to be discharged separately. -/
class StagePortalTheory : Prop where
  motion {I : Type} (s : ScoreScale I) {C : I → Stage} [∀ i, (C i).Bounded]
    (M : ∀ i, (C i).Motion) (u : ℝ) (hu : 0 < u) :
    ∃ (D : Stage) (P : StagePortal s C D) (N : D.Motion),
      D.Bounded ∧ D.Strict ∧ (s.Free → D.Full) ∧ N.unit = u ∧ Nonempty (P.Swing M N)

theorem StagePortalTheory.create [StagePortalTheory] (s : ScoreScale I)
    (C : I → Stage) [∀ i, (C i).Bounded] :
    ∃ D : Stage, D.Bounded ∧ D.Strict ∧ (s.Free → D.Full) ∧ Nonempty (StagePortal s C D) := by
  obtain ⟨D,P,N,h,k,m,-⟩ :=
    StagePortalTheory.motion s (fun i => (C i).trivialMotion 1 one_pos) 1 one_pos
  exact ⟨D, h, k, m, ⟨P⟩⟩

end OAI.NumberTheory.ShaFiniteness
