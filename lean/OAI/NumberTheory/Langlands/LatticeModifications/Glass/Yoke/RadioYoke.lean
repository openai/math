module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Chiming
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Yoke.Share
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.CrossPlugs

/-!
# Radio split
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Yoke

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]

open Crystal

variable [U.CI] {X : Role U r} (s : Yoke X Z)
  (N : Stand r.v Z)

lemma anthems
    (hl : s.c.left.Anthems f P v (s.left N))
    (hr : s.c.right.Anthems f P v (s.right N)) :
    X.Anthems f P v N where
  ready q := s.ready q.b N (hl.ready q) (hr.ready q)
  ring z hz h hp := by
    have xy := N.goodCone.toWing hz
    have x := proj_wing s.lmem xy
    have y := proj_wing s.rmem xy
    obtain ⟨p, pc, px⟩ := hl.wing x h hp
    obtain ⟨q, qc, qy⟩ := hr.wing y h hp
    refine ⟨Set.image2 (Capsule.plug (fun _ => Venue.Pose.zip s.c.cat)) p q,
      pc.image2 qc _, fun g => ?_⟩
    let L := hl.ready g
    let R := hr.ready g
    rw [s.duo g.b N L R xy 0, (s.pairing g.b).duo_nonneg hp.le]
    refine Capsule.plug_chimes ?_ (s.rectangle g.b N z 0).mass hp.le
      ((L.track x _).film hp.le le_rfl) (L.rich.sold x _ _)
      ((R.track y _).film hp.le le_rfl) (R.rich.sold y _ _) (px g) (qy g)
    refine .of_forall (fun i a b ha hb => ?_)
    have u := Venue.Pose.zip_left s.c.cat a b
    have w := Venue.Pose.zip_right s.c.cat a b s.apart
    exact ⟨(s.jobs N _ _ u w).mpr ⟨ha, hb⟩, s.c.merge g.b _ u w⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Yoke
