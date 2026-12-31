module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge.SetSail

/-!
# A polynomial model on the landing
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

open Crewed ThinPatch

variable {b : TraitPoint S} {Y : Relative O b.backdrop} {Z : Landing Y}

structure Wharf (Y : Relative O b.backdrop) (M : Model O T) where
  leg : Y.space ⟶ M.space
  pb : IsPullback leg Y.map M.map (pb.fst ..)

abbrev Wharf.landing {M : Model O T} (w : Wharf Y M) : Landing Y :=
  ⟨_,M.map,w.leg,w.pb⟩

namespace Landing.Good
variable (z : Z.Good)
include z

lemma iso : IsoAbove Z.map O.generic := by
  rw [Layer.generic,generic_dial,← locus_over]
  exact (isoUnit_iff ..).mp z.projective.iso

lemma dense_nz : Dense Z.lift.job.nz := by
  rw [Job.Lift.nz,← O.generic_job]; exact z.dense

variable [AmpleAPI]

lemma grip : Z.lift.Grip :=
  ⟨z.projective.polarized.choose_spec.separated,by rw [← O.generic_job]; exact z.iso⟩

variable [LandAPI S] [ChartedAPI R.k]
  (s : Animation (O.reframe T) Z.lift)

lemma action : s.blend ≫ s.dst = s.play ≫ s.dst := by
  have a : Charted s.first.space ∧ Dense s.first.nz :=
    ⟨(loft_space _ z.charted _).1,Job.dense_up _ z.dense_nz (loft_space _ z.charted _).2⟩
  have c : s.second.Thin :=
    ⟨(loft_space _ a.1 _).1.reduced,Job.dense_up _ a.2 (loft_space _ a.1 _).2⟩
  refine z.grip.unique c ?_ rfl (by simpa only [Category.assoc] using s.sq)
  apply Job.away_of_t
  ext _ v : 2
  rw [comp_app,comp_app,comp_app,s.over]
  exact O.t_lift ..

omit [LandAPI S] in
lemma unit : Reframe.unit .. ≫ s.dst = 𝟙 _ := by
  refine z.grip.unique ⟨z.charted.reduced,z.dense_nz⟩ Z.lift.away ?_ rfl
  ext
  rw [comp_app,comp_app,s.over]
  exact Reframe.act_one ..

def model : Model O T where
  space := Z.space
  map := Z.map
  input := _
  act := {
    act := fun a x h => s.dst.app ⟨x,a,h⟩
    app_act := fun _ _ _ => s.inputs _
    map_act := fun _ _ _ _ => (s.dst.naturality ..).symm
    act_one := fun x => congrArg (·.app x) (z.unit s)
    act_mul := fun a b x ha hb => congrArg (·.app ⟨⟨x,b,hb⟩,a,ha⟩) (z.action s) }
  equivariant := Reframe.equivariant_mk (fun _ => rfl) (fun _ _ _ => s.over _)

lemma cylinder : (z.model s).Cylinder :=
  ⟨z.layer,z.charted,⟨_,z.projective.polarized.choose_spec⟩,z.projective.uc,z.iso,z.dense⟩

omit [LandAPI S] in
lemma proper : PQPProper Z.map := by
  have a := z.projective.polarized.choose_spec
  refine ⟨?_,a.separated,z.projective.uc⟩
  intro _ _ _ _ _ sq y
  obtain ⟨_,b⟩ := y.exists_ample
  obtain ⟨_,c⟩ := ((a.base sq).eventually_ample b).exists
  exact (z.charted.pullback y.charted z.layer.charted sq).perfectQP c

lemma enact (h : Steps T N Z.lift) :
    ∃ (M : Model O T) (w : Wharf Y M),
      w.landing.Good ∧ M.Cylinder ∧ M.Valid ∧ M.Loose N := by
  obtain ⟨m,d,r⟩ := h
  let u := Script.animation (Y := Z.lift) ⟨d,r⟩
  have v : (z.model u).Valid := ⟨z.layer,z.charted,z.proper,z.iso,z.dense⟩
  exact ⟨z.model u,⟨_,Z.cart⟩,z,z.cylinder u,v,v.loose_of_steps ⟨m,d,r⟩⟩

end Landing.Good
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge
