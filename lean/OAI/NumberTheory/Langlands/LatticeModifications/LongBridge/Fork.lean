module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Orbit
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Merge

import OAI.NumberTheory.Langlands.EquivExact
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Back and forth between PB paths (seasonal snapshots) and year product.
The return functor depends only on S,T and final lens merger. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open Rees
variable [Serre.Available.{0}]
variable {V : Type} {E : V → V → Type} {I P J : Type}
variable {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D]
variable (S : UFrame I) (T : UFrame P)

abbrev combine (C : Ac.{0}) [Abel C] [Measured C] :
    AF (stage S (stage T C)) (stage (S.prod T) C) :=
  Merge.merge (Knit.prodIndex S T) (fun _ _ => C)

variable {S T}

lemma combine_map
    (X : I × P → Track E C)
    (q : ∀ i, Track.Fits T (fun r => X (i,r)))
    (h₁ : Track.Fits S fun i => Track.limit T _ (q i))
    (h₂ : Track.Fits (S.prod T) X)
    {v w} (e : E v w) :
    (combine S T C).map ((Track.limit S _ h₁).map e) =
      (Track.limit (S.prod T) X h₂).map e :=
  Merge.map (Knit.prodIndex S T) (fun _ _ => C)
    ((Track.limit S _ h₁).obj v) ((Track.limit S _ h₁).obj w)
    (fun i r => (X (i,r)).map e)

def postIso (F : AF C D) {x y : Track E C} (e : x.Iso y) :
    (x.post F).Iso (y.post F) where
  app v := F.iso (e.app v)
  natural edge := by
    dsimp only [AF.iso_hom, Track.post]
    rw [← F.map_seq, e.natural, F.map_seq]

def pullIso {F : AF C D} (hf : F.IsEquiv) {x : Track E C} {y : Track E D}
    (e : (x.post F).Iso y) :
    x.Iso (y.post hf.equiv.inverse) :=
  joinIso ⟨fun _ => hf.equiv.unit.app _, fun z => hf.equiv.unit.natural (x.map z)⟩
    (postIso hf.equiv.inverse e)

structure Ferry (F : AF (stage (S.prod T) C) D) : Prop where
  eqv : F.IsEquiv
  scales : F.Scales 1

namespace Ferry

variable {F : AF (stage (S.prod T) C) D} (f : Ferry F)

abbrev out (F : AF (stage (S.prod T) C) D) := (combine S T C).seq F

include f

lemma both : (out F).IsEquiv :=
  (Merge.prod_isEquiv ..).seq f.eqv

abbrev back := f.both.equiv.inverse

lemma exact : f.back.Exact :=
  f.both.equiv.symm.exact

lemma cost (x) : len _ (f.back x) = len _ x := by
  have k : (out F).Scales 1 := (Merge.scales ..).seq_one f.scales
  exact (k.len_eq _).symm.trans ((len _).iso (f.both.equiv.counit.app x))

variable {δ : J → Track E C} {X : J → Track E D}

lemma carries
    (run : ∀ j, ∃ (Y : I × P → Track E C) (h : Track.Fits (S.prod T) Y),
      (∀ i, Orbit T δ j (fun p => Y (i,p))) ∧
      Nonempty (((Track.limit (S.prod T) Y h).post F).Iso (X j))) :
    Carries T S δ (fun j => (X j).post f.back) := by
  intro j
  obtain ⟨Y,h,o,⟨top⟩⟩ := run j
  let r i := Track.limit T _ (o i).toLeashed.fits
  have a : Track.Fits S r := by
    intro v
    exact ⟨_, .of_forall fun i => (o i).toLeashed.bounded v⟩
  refine ⟨r, a, fun i => (o i).path, ?_⟩
  have e : ((Track.limit S r a).post (combine S T C)).Iso
      (Track.limit (S.prod T) Y h) := {
    app := fun _ => IsoA.refl _
    natural := by
      intro v w z
      change _ ≫ₐ aid _ = aid _ ≫ₐ _
      erw [Mor.seq_aid, Mor.aid_seq]
      exact combine_map _ _ _ _ z
  }
  have e' : ((Track.limit S r a).post (out F)).Iso (X j) :=
    joinIso (postIso F e) top
  exact ⟨pullIso f.both e'⟩

end Ferry
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
