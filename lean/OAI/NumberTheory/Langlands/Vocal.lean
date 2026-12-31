module

public import OAI.NumberTheory.Langlands.Voice
public import OAI.NumberTheory.Langlands.LatticeModifications.VocalFlags
public import OAI.ArithmeticGeometry.Langlands.FoamSpray.Split
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FoamGLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.LocalMarks
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.SampleRay
import OAI.NumberTheory.Langlands.VoiceSound
import OAI.NumberTheory.Langlands.IsGeoLine.LineInfinity
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.VelocityLaws
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Vocal pennants are Foam

For a SkySample the direction induced by an arbitrary ray in the physical
fiber is a Foam score. We work at all positive times.

* Square: at each value of the ray we have dyadic squaring in the
  image forms. Hence the same holds for velocities.
* Split: the wire thermometer marks the thermal line through the origin.
  The ray of forms lies in the parallel set, hence its velocity also
  pairs additively with the line directions.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac
open ArithmeticIntersections Arith EN LatticeModifications

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C]
  [Measured C] [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)] [VelocityKit.{0}]

private theorem advance_zip {N : Ac.{0}} [Tensor N] (F : TFun N (FG C)) {X Y Z : N}
    (e : IsoA (X ⊗ₒ Y) Z) (x : CForm (F X)) (y : CForm (F Y))
    (f : F.wireSys.Flag X) (g : F.wireSys.Flag Y) {u : ℝ} (hu : 0 < u) :
    let z := (F.mul X Y).trans (F.iso e)
    CForm.advance (CForm.reframe z (CForm.tensor x y))
      ((F.wireSys.trans e (F.wireSys.tensor f g)).scale u) =
    CForm.reframe z (CForm.tensor (CForm.advance x (f.scale u)) (CForm.advance y (g.scale u))) := by
  intro z
  rw [← CForm.advance_tensor, ← FG.tensorFlag_scale _ _ hu]
  apply CForm.advance_reframe
  have eq (s) : (F.wireSys.trans e (F.wireSys.tensor f g)).ge s =
      z.sub ((FG.tensorFlag (P := F X) (Q := F Y) f g).ge s) := by
    rw [WireSys.ge_trans, Vocal.ge_tensor, IsoA.trans_sub]
    rfl
  intro s a
  rw [Score2.toScore_scale, Score2.toScore_scale, Score.ge_scale _ hu, Score.ge_scale _ hu,
    eq, z.mem_sub]
  simp

namespace ArithmeticIntersections.GLift

open ArithmeticGeometry.Langlands Geometry.Langlands

open Selection

variable {K : LabelKit} {R : Arith} [HaveSun] [Full R] {N : Sky K R}
  {v : R.Place} [v.Central] [SlopeTensor R]
  (G : GLift N) [G.Good] (t : Time) (s : SkySample v C) {A : Lab K}
  (ξ : Tits (State (N.fiber s.e) A))

local notation "V(" u ")" => G.vocalAt u s
local notation "L(" u ")" => KitRep.base (G.soloRep u s) A
local notation "F" => s.projection.seq (genT C)
local notation "S" => TFun.wireSys F

omit [G.Good] in
private theorem ray_of_score {u : ℝ} (hu : 0 ≤ u) :
    ((L(t)).velocity ((V(t)).score ξ)).ray ((V(t)).draw 0) u = (V(t)).draw (ξ.ray 0 u) := by
  let := BT.cat (L(t)).Cell
  have d : SimilarSq t ((V(t)).draw (A := A)) := G.vocalAt_dist_sq t s
  have h : IsGeoRay (fun z => (V(t)).draw (ξ.ray 0 z)) := by
    intro i j hi hj
    rw [d.dist_eq, ξ.isGeoRay 0 hi hj, mul_left_comm, ← d.dist_eq]
  rw [Vocal.score, IsometryEquiv.apply_symm_apply]
  simpa only [Tits.ray_zero] using h.titsEnd_ray hu

omit [G.Good] in
private theorem advance_of_score {u : ℝ} (hu : 0 ≤ u) :
    CForm.advance ((V(t)).draw 0).val (((V(t)).score ξ).scale u) =
      ((V(t)).draw (ξ.ray 0 u)).val := by
  rw [← ray_of_score G t s ξ hu]
  exact (LForm.velocity_ray_val ..).symm

omit [VelocityKit.{0}] in
private theorem draw_square (x : State (N.fiber s.e) A) :
    let e := ((G.spray t).square 0).app A
    let z := ((F).mul _ _).trans ((F).iso e)
    ((V(t)).draw x).val = CForm.reframe z
      (CForm.tensor ((V(t.half)).draw x).val ((V(t.half)).draw x).val) := by
  let e := ((G.spray t).square 0).app A
  let r := (G.square t).iso A
  have eq : ((F).mul _ _).trans ((F).iso e) = (Langlands.gen C).iso (s.zip r).toIsoA := by
    apply IsoA.ext
    let g := genT C
    let p := s.projection
    change ((g.mul ..).hom ≫ₐ g.map (p.mul ..).hom) ≫ₐ g.map (p.map e.hom) =
      g.map ((p.mul ..).hom ≫ₐ p.map e.hom)
    rw [g.map_seq, Mor.seq_assoc]
    exact Mor.aid_seq _
  show _ = CForm.reframe (((F).mul _ _).trans ((F).iso e)) _
  rw [eq, vocalAt_draw, ← G.squareFiber s.e t x]
  exact s.image_product r _ _

private theorem score_square :
    (S).trans (((G.spray t).square 0).app A)
      ((S).tensor ((V(t.half)).score ξ) ((V(t.half)).score ξ)) = (V(t)).score ξ := by
  let := BT.cat (L(t)).Cell
  apply (L(t)).velocity.injective
  refine Tits.unique ((V(t)).draw 0) fun u hu => ?_
  rcases hu.eq_or_lt with rfl | hu
  · rw [Tits.ray_zero, Tits.ray_zero]
  rw [ray_of_score G t s ξ hu.le]
  apply EBT.Cell.ext
  erw [LForm.velocity_ray_val, draw_square G t s 0, draw_square G t s (ξ.ray 0 u),
      ← advance_of_score G _ s ξ hu.le]
  exact advance_zip F _ _ _ _ _ hu

private theorem score_gauss :
    ((V(t)).score ξ).law = ProbabilityTheory.gaussianReal 0
      (dist ((V(t)).score ξ) 0 ^ 2).toNNReal := by
  let := BT.cat (L(t)).Cell
  rw [← LForm.velocity_displacement_one (L(t)) ((V(t)).draw 0),
    ray_of_score _ _ _ _ zero_le_one, G.vocalAt_disp]
  rw [← (L(t)).velocity.dist_eq, LForm.velocity_zero, ← G.vocalAt_dist_sq t s,
    dist_comm ((V(t)).draw 0), ← ray_of_score _ _ _ _ zero_le_one,
    Tits.dist_ray_base _ _ zero_le_one, one_mul]

omit [VelocityKit.{0}] [HaveSun] in
public theorem sky_sample_mass : (s.projection.seq (genT C)).wireSys.mass = len R.N := by
  funext X
  apply Eq.trans (Sb.rk_top ((F).obj X))
  have a := v.nSampleGen_scales s.h.toLocalExact s.e s.k
  exact (a.len_mul X).trans (one_mul _)

omit [VelocityKit.{0}] in
private theorem meter_eq :
    (G.spray t).meter S (sky_sample_mass s) A = G.sampleMeter t s.h s.e s.k A := by
  let m := (G.thermometer t).m A
  let J := v.nSampleGen s.h.toLocalExact
  refine Meter.ext fun r _ => ?_
  rw [sampleMeter, Meter.cell_push, FoamSpray.meter, Meter.cell_inWire]
  show (J.map (m.proj r)).push ⊤ = J.sub (m.cell r)
  have a := v.nSampleGen_scales s.h.toLocalExact s.e s.k
  rw [Mor.push_top, ← Meter.proj_range, a.exact.sub_range]

variable [EvalRank]

public theorem marks_vocalAt (A : Lab K) :
    ((G.spray t).meter (s.projection.seq (genT C)).wireSys (sky_sample_mass s) A).Marks
      (fun u => (G.vocalAt t s).draw (anchor (N.fiber s.e) A u)) := by
  rw [meter_eq]
  exact G.marks_sampleMeter t s.h s.e s.k A

private theorem score_split :
    (G.spray t).Split S (A := A) ((V(t)).score ξ) := by
  let := BT.cat (L(t)).Cell
  let E := (L(t)).velocity
  let f : ℝ → (L(t)).Cell := G.sampleLine t s.h s.e s.k A
  let p : Score2 (Sb ((G.soloRep t s).fiber.wire A)) := (G.spray t).pos S (sky_sample_mass s) A
  let n : Score2 (Sb ((G.soloRep t s).fiber.wire A)) := (G.spray t).neg S (sky_sample_mass s) A
  let x := (V(t)).score ξ
  have h : ((G.spray t).meter S (sky_sample_mass s) A).Marks f := marks_vocalAt G t s A
  have hp : E p = titsEnd f :=
    E.eq_symm_apply.mp (Score2.toScore_injective
      (((G.spray t).pos_toScore S _).trans h.pos.symm))
  have hn : E n = titsBack f :=
    E.eq_symm_apply.mp (Score2.toScore_injective
      (((G.spray t).neg_toScore S _).trans h.neg.symm))
  have pa (y) : GeoParallel f ((V(t)).draw y) :=
    G.parallel_sample t s.h s.e s.k y
  have r : ConeParallel (titsEnd f) (titsBack f) (E x) :=
    IsGeoLine.coneParallel_of_ray (X := (L(t)).Cell) (f := f) h.line (pa 0) fun u hu => by
      unfold E x
      rw [ray_of_score _ _ _ _ hu]
      exact pa _
  have pair (a) : pairing x a = pairing (E x) (E a) := by
    unfold pairing
    have eq : E 0 = 0 := LForm.velocity_zero _
    rw [← eq, E.dist_eq, E.dist_eq, E.dist_eq]
  erw [FoamSpray.split_iff_pairing _ _ (sky_sample_mass s)]
  change pairing p x + pairing n x = 0
  rw [pairing_comm p, pairing_comm n, pair, pair n, hp, hn]
  exact r.eq

public theorem foam_vocalAt :
    (G.spray t).Foam (s.projection.seq (genT C)).wireSys (A := A) ((G.vocalAt t s).score ξ)
    where
  roots := ⟨fun n => (G.vocalAt (t.dyadic n) s).score ξ, rfl,
    fun _ => score_square G _ s ξ⟩
  gauss := score_gauss G _ s ξ
  split := score_split G _ s ξ

public theorem foam_pennant (x : RayBeam (State (N.fiber s.e) A)) :
    (G.spray t).Foam (s.projection.seq (genT C)).wireSys (A := A) ((G.vocalAt t s).pennant x) :=
  G.foam_vocalAt t s x.dir

end ArithmeticIntersections.GLift
end OAI.NumberTheory.Langlands
