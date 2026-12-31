module

import OAI.NumberTheory.Langlands.AG.PerfectionLocal
import OAI.NumberTheory.Langlands.AG.SpaceScheme

import OAI.NumberTheory.Langlands.AG.Space.External

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Knob
public import OAI.NumberTheory.Langlands.MeadowOpen
import OAI.NumberTheory.Langlands.LatticeModifications.Teich.TeichOpen
import OAI.NumberTheory.Langlands.AG.PerfectionScheme

/-!
# Wing parameter spaces
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space

namespace Roster
variable (R : Roster) {m : ℕ}

abbrev tt (m : ℕ) := teich R.p R.k R.n R.E m

def feedBase (m : ℕ) :
    R.knob m ≅ Space.pi (fun _ : R.I => (Teich.basic R.k R.n R.E m).onCore R.p) where
  hom := ⟨fun z i => ⟨((),_),z.2 i⟩,fun _ _ => rfl⟩
  inv := ⟨fun z => ⟨fun i => (z i.1).1.2 i.2,fun i => (z i).2⟩,fun _ _ => rfl⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

def feed (m : ℕ) : R.knob m ⟶ Space.pi (fun _ : R.I => R.tt m) :=
  (R.feedBase m).hom ≫ Space.pi.map fun _ => coreToPerf R.p _

instance : IsIso (R.feed m) := by
  unfold feed
  have := iso_coreToPerf R.p (Teich.isAffine R.k R.n R.E m)
  exact IsIso.comp_isIso' (by infer_instance) (Space.pi.map_iso _ (fun _ => this))

lemma feed_proj {A : R.Alg} (z : R.knob m A) (i) :
    ((perfection.proj ..).app ((R.feed m).app z i)).1.2 =
      fun j => core.proj R.p A (z.1 (i,j)) := by
  change (((coreToPerf R.p _ ≫ perfection.proj ..).app
    ((R.feedBase m).hom.app z i))).1.2 = _
  rw [coreToPerf_proj]; rfl

def tPin (m : ℕ) : R.tt m ⟶ R.meadow (Teich.Index R.n R.E m) :=
  (Teich.openSub ..).ι.perfection R.p ≫ inv (R.meadowPerf _)

lemma tPin_open (m : ℕ) : OpenImm (R.tPin m) :=
  ((Teich.openImm ..).perfection _).comp (OpenImm.of_isIso _)

instance : IsPerfect R.p (R.knob m) := by
  let T := (Teich.basic R.k R.n R.E m).onCore R.p
  have : IsScheme T := .of_iso (by
    have := iso_coreToPerf R.p (Teich.isAffine R.k R.n R.E m)
    exact (asIso (coreToPerf R.p (Teich.basic ..))).symm)
  have : IsPerfect R.p (Space.pi fun _ : R.I => T) := PerfectLocal.isPerfect _
  exact (OpenImm.of_isIso (R.feedBase m).hom).isPerfect _

lemma tPin_feed (i) :
    R.feed m ≫ pi.π _ i ≫ R.tPin m =
      R.dial m ≫ Ground.meadow.reindex (Prod.mk i) := by
  rw [← cancel_mono (R.meadowPerf _)]
  apply perfection.hom_ext
  simp only [Category.assoc,tPin,IsIso.inv_hom_id_assoc]
  apply Space.hom_ext; intro A z
  rw [comp_app,comp_app,comp_app (R.dial _),comp_app (Ground.meadow.reindex _),Ground.meadowPerf_app]
  exact Prod.ext rfl (R.feed_proj z i)

lemma dial_open (m : ℕ) : OpenImm (R.dial m) := by
  let i : Space.pi (fun _ : R.I => R.meadow (Teich.Index R.n R.E m)) ≅ R.meadow (R.Dial m) :=
    { hom := ⟨fun x d => x d.1 d.2,fun _ _ => rfl⟩
      inv := ⟨fun x i d => x (i,d),fun _ _ => rfl⟩
      hom_inv_id := rfl, inv_hom_id := rfl }
  have e : R.feed m ≫ pi.map (fun _ => R.tPin m) ≫ i.hom = R.dial m :=
    Space.hom_ext fun _ z => funext fun d =>
      congrArg (fun a => a.app z d.2) (R.tPin_feed d.1)
  have : IsIso i.hom := ⟨i.inv,i.hom_inv_id,i.inv_hom_id⟩
  rw [← e]
  exact (OpenImm.of_isIso _).comp
    ((pi.map_stable _ OpenImm.of_isIso OpenImm.comp (fun h pb => h.base pb) (fun _ => R.tPin_open m)).comp
      (OpenImm.of_isIso i.hom))

end Roster

instance (G : Ground) (ι : Type) : IsScheme (G.meadow ι) :=
  (G.meadow_affine _).scheme

instance (R : Roster) (m : ℕ) : IsScheme (R.knob m) :=
  (R.dial_open m).scheme


namespace Shape
variable {R : Roster} (S : Shape R) {m l : ℕ} {A : R.Alg}

variable (h : m ≤ l)

lemma plume_square :
    ∃ t : S.crow h ⟶ S.loft l, IsPullback t (S.plume h) (S.loftIncl l) (S.breeze h) := by
  refine ⟨⟨fun w => ⟨_,w.2⟩,fun φ w => Subtype.ext ((S.breeze h).naturality φ _)⟩,
    isPullback_of_app rfl (fun _ _ _ _ e => Subtype.ext e) ?_⟩
  intro A v w e
  change v.1 = _ at e
  exact ⟨⟨w,show Increment.Good _ from e ▸ v.2⟩,Subtype.ext e.symm,rfl⟩

variable [NeZero l]

instance : IsScheme (S.loft l) :=
  loft_open.1.scheme

lemma plume_open : OpenImm (S.plume h) :=
  loft_open.2.base (S.plume_square h).choose_spec

instance : IsScheme (S.crow h) :=
  (S.plume_open h).scheme

instance : IsPerfect R.p (S.crow h) :=
  (S.plume_open h).isPerfect _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
