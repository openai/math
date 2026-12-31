module

public import OAI.NumberTheory.Langlands.LatticeModifications.NilReturn
public import OAI.NumberTheory.Langlands.LatticeModifications.LandmarkLaw
import OAI.NumberTheory.Langlands.LatticeModifications.ComposeLaws
import OAI.NumberTheory.Langlands.LatticeModifications.Soak

/-! A landmark in the empty-word fiber. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch
open AG Space _root_.OAI.NumberTheory.Langlands.Witt
open isoJet hiding pt lower comp_app

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {w : List (Step n E)}
   {a t l u : ℕ} {A B : CommAlgCat.{0} k}
  {f : pt k ⟶ marked p k σ ([] : List (Step n E))} {y : pt k ⟶ pt k}
  (r : MarkRange ([] : List (Step n E)) a t l) (hf : marked.MapsBounded f a)

open Bearing Depth
namespace Once


variable (p k n σ l) in
abbrev heel : uAtlas p k σ ([] : List (Step n E)) l ⟶ pt k ×ₛ latSpace p k n E :=
  prod.lift (toPt _) (returnLeg.base ..)

lemma prod_snd_iso {X : Space k} : IsIso (prod.snd : pt k ×ₛ X ⟶ X) :=
  ⟨prod.lift (toPt _) (𝟙 _),rfl,rfl⟩
attribute [local instance] prod_snd_iso

variable (p k n σ l) in
omit [Finite E] in
lemma shoe :
    IsPullback (𝟙 _) (heel p k n σ l) (returnLeg.base ..) prod.snd :=
  .of_horiz_isIso ⟨rfl⟩

variable (p k n σ l) in
omit [Finite E] in
lemma heel_pb :
    IsPullback (returnLeg.clutch ..) (heel p k n σ l) (ends ..)
      (prod.snd ≫ prod.lift (𝟙 _) (latSpace.F p k n 1 σ)) := by
  simpa only [Category.id_comp] using (shoe ..).paste_horiz (returnLeg.nil_pb ..)

variable {d : pt k ⟶ stand t l f y} (b : Bearing d)
-- center clutch d, gauge-shot proof

abbrev baseJet (d : pt k ⟶ stand t l f y) : pt k ⟶ isoJet p k n E l :=
  d ≫ pb.fst .. ≫ project .. ≫ returnLeg.clutch ..

variable (d) in
def sock : isoBundle.Pen l (latSpace.stdHom p k n E)
    (latSpace.stdHom .. ≫ latSpace.F p k n 1 σ) where
  a := latSpace.stdHom .. ≫ refl ..
  b := baseJet d
  a_src := by simp
  a_tgt := by simp; rfl
  b_src := Space.hom_ext fun _ x =>
    let z := (project ..).app (d.app x).val.1
    z.start.trans (stand_std _)
  b_tgt := Space.hom_ext fun _ x =>
    let z := (project ..).app (d.app x).val.1
    z.finish.trans (z.path.tgt_nil.trans (z.src.trans (congrArg _ (stand_std _))))

lemma base_shot [PerfectRing A p] :
    (baseJet d).app () = shot l ((Gauge.F σ (b.stone A))⁻¹ * b.stone A) := by
  rw [shot,map_mul,map_inv,ghostGauge.rat_F,stone,ghostGauge.rat_map,
      ← stand_std (d.app ())]
  exact Witness.clutch b.at_d

lemma sock_shot [PerfectRing A p] (x : teich p k n E l A) :
    (sock d).quill.app x =
      shot l (((Gauge.F σ (b.stone A))⁻¹ * b.stone A) * float x) := by
  change follow (follow ((isoJet.refl _ _ _ _ l).app (latSpace.std p n E A))
    ((teich.bead ..).app x) _) ((baseJet d).app ()) _ = _
  simp only [bead, ← ofGauge_one,follow_ofGauge,mul_one,base_shot b,shot,map_mul,rat_float]

variable [JetDigitIso p k n E] (d)

def step : teich p k n E l ⟶ uAtlas p k σ ([] : List (Step n E)) l :=
  (heel_pb ..).lift (sock d).quill (toPt _ ≫ prod.lift y (latSpace.stdHom ..)) (sock d).quill_pb.w

@[reassoc]
lemma step_clutch : step d ≫ returnLeg.clutch .. = (sock d).quill :=
  (heel_pb ..).lift_fst ..

lemma step_pb : IsPullback (step d) (toPt _) (heel ..) (prod.lift y (latSpace.stdHom ..)) :=
  .of_right (by rw [step_clutch]; exact (sock d).quill_pb)
    ((heel_pb ..).lift_snd ..) (heel_pb ..)

def knock : stand t l f y ⟶ teich p k n E l :=
  (step_pb d).lift (pb.fst .. ≫ project ..) (toPt _)
    ((Category.assoc ..).trans (pb.isPullback (portal ..) _).w)

lemma knock_pb : IsPullback (pb.fst ..) (knock d) (project ..) (step d) :=
  .of_bot (pb.isPullback (portal ..) _) (((step_pb _).lift_fst ..).symm) (step_pb _)

variable {d}

private lemma equation [PerfectRing A p] (x z : teich p k n E l A)
    (e : z = (landmark r hf d ≫ knock d).app x) :
    let B := (Gauge.F σ (b.stone A))⁻¹ * b.stone A
    shot l (B * float z) = shot l (((Gauge.F σ (float x))⁻¹ * B) * float x) := by
  dsimp only
  rw [← sock_shot b,e,← Space.comp_app, Category.assoc, ← step_clutch,
    ← (knock_pb d).w_assoc]
  refine (b.clutch_turn r hf x).trans ?_
  rw [roam,map_mul,mul_inv_rev,mul_assoc,mul_assoc,mul_assoc]

include b
lemma order [IsDomain A] [ValuationRing A] [PerfectRing A p]
    (x z : teich p k n E l A) (hx : ∀ i, ¬ IsUnit (teich.vector x i))
    (e : z = (landmark r hf d ≫ knock d).app x)
    (m : A) : Wet m x ↔ Wet m z := by
  apply contraction x z hx _ m
  intro w c g dvd
  have h := weaker dvd (high_F σ g.high)
  constructor
  · intro v
    exact detect (equation r hf b x z e) (by simp [h,v.high])
  · intro v
    exact detect (equation r hf b x z e).symm (by simp [h,v.high])

end Once
end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
