module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal.VocalScore
public import OAI.NumberTheory.Langlands.VelocityTensor
public import OAI.NumberTheory.Langlands.Lot
import OAI.NumberTheory.Langlands.VelocityLaws
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Score.RankedLaw

/-!
# Algebra of physical velocity scores

Ray scale, gate, tensor and rank-law formulas. The tensor/gate formulas
are given on all threshold values; thus they determine the score itself.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open EN Lab

private lemma rk_iso {N : Ac.{0}} [Abel N] [Measured N] {X Y : N}
    (e : IsoA X Y) (S : Sb X) : rk (e.sub S) = rk S :=
  (len N).sb_push_monic e.hom_monic S

private lemma rk_tens {N : Ac.{0}} [Abel N] [Measured N] [Tensor N]
    [TensorMeasured N] {X Y : N} (S : Sb X) (T : Sb Y) :
    rk (S.tensor T) = rk S * rk T := by
  change (len N).rk _ = _
  rw [(len N).rk_monic (S.incl_monic.tensor T.incl_monic), len_tObj]
  rfl

variable {K : LabelKit}

def RayBeam.push {G : Geo K} {A B : Lab K} (x : RayBeam (State G A)) (g : Gate A B) :
    RayBeam (State G B) where
  point t := EN.push g (x.point t)
  variance := x.variance
  start := by simp [x.start]
  ray hs ht := by rw [dist_push]; exact x.ray hs ht

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q : FG C}

private def isoFlag (e : IsoA P Q) (F : Score2 (Sb P)) : Score2 (Sb Q) :=
  let f : RankHom (Sb P) (Sb Q) := {
    toFun := e.sub
    map_bot' := map_bot _
    map_top' := map_top _
    map_sup' := map_sup e.sub
    map_inf' := map_inf e.sub
    scale := 1
    scale_nonneg := zero_le_one
    rk_apply' S := by simpa only [one_mul] using rk_iso e S
  }
  f.toRankLip.mapScore2 F

private lemma ge_iso (e : IsoA P Q) (F : Score2 (Sb P)) (t : ℝ) :
    (isoFlag e F).ge t = e.sub (F.ge t) := by
  unfold isoFlag
  dsimp only
  rw [RankLip.toScore_mapScore2,RankLip.ge_mapScore]
  rfl

variable [VelocityKit.{0}]

private lemma advance_iso (e : IsoA P Q) (x : CForm P) (F : Score2 (Sb P))
    {t : ℝ} (ht : 0 < t) :
    CForm.advance (CForm.reframe e x) ((isoFlag e F).scale t) =
      CForm.reframe e (CForm.advance x (F.scale t)) := by
  apply CForm.advance_reframe
  intro s a
  rw [Score2.toScore_scale, Score2.toScore_scale, Score.ge_scale _ ht, Score.ge_scale _ ht,
      ge_iso,e.mem_sub]
  simp

namespace Vocal.Good

open CategoryTheory.Langlands

variable [LocalCore C] [SemTensor C] [TailTensor C] [BT.AptAPI.{0}]
variable {R : KitRep K (FB C)} {G : Geo K} {V : Vocal R G}
  (h : V.Good) {A B : Lab K}

include h

private lemma criterion (x : RayBeam (State G A)) (F : Score2 (Sb (R.fiber.wire A)))
    (he : ∀ t, 0 < t → CForm.advance (V.draw (x.point 0)).val (F.scale t) =
      (V.draw (x.point t)).val) :
    V.score x.dir = F := by
  apply h.advance_dir_inj
  intro t ht
  rcases ht.eq_or_lt with rfl | ht
  · rw [← LForm.velocity_ray_val,Tits.ray_zero]
  · exact he t ht

lemma score_scale (x : RayBeam (State G A)) (t : ℝ) :
    V.score (x.scale t).dir = (V.score x.dir).scale |t| := by
  apply h.criterion
  intro s hs
  have e : ((V.score x.dir).scale |t|).scale s = (V.score x.dir).scale (|t| * s) := by
    apply Score2.toScore_injective
    rw [Score2.toScore_scale,Score2.toScore_scale,Score.scale_scale _ (abs_nonneg t) hs.le,
      Score2.toScore_scale,mul_comm]
  rw [e,RayBeam.start,h.advance,x.dir_ray (by positivity)]
  rfl

lemma score_push (x : RayBeam (State G A)) (g : Gate A B) (s : ℝ) :
    (V.score (x.push g).dir).ge s = (R.fiber.gate g).sub ((V.score x.dir).ge s) := by
  have eq : V.score (x.push g).dir = isoFlag (R.fiber.gate g) (V.score x.dir) := by
    apply h.criterion
    intro t ht
    simp only [RayBeam.push]
    rw [h.gate,h.gate,advance_iso _ _ _ ht,h.advance,x.start,x.dir_ray ht.le]
  rw [eq,ge_iso]

lemma score_tens (x : RayBeam (State G A)) (y : RayBeam (State G B)) (s : ℝ) :
    (V.score (x.tens y).dir).ge s = (R.fiber.tensIso A B).sub
      ((FG.tensorFlag (V.score x.dir) (V.score y.dir)).ge s) := by
  have eq : V.score (x.tens y).dir = isoFlag (R.fiber.tensIso A B)
      (FG.tensorFlag (V.score x.dir) (V.score y.dir)) := by
    apply h.criterion
    intro t ht
    simp only [RayBeam.tens]
    rw [h.tens,h.tens,advance_iso _ _ _ ht,FG.tensorFlag_scale _ _ ht,CForm.advance_tensor,
      h.advance,h.advance,x.start,y.start,x.dir_ray ht.le,y.dir_ray ht.le]
  rw [eq,ge_iso]

lemma rankLaw [Subsingleton (Eval C)] {p : Nat.Primes} {r : RateAtlas K}
    (q : Choir r G p) (t : Tuner) :
    (V.vox q t).RankLaw where
  weave := by
    change R.fiber.sub.Factorizes fun x => rk x
    constructor
    · rw [KitRep.sub_unit, Sb.rk_top]
      exact h.length _
    · intro X Y x y
      rw [KitRep.sub_mul,rk_iso,rk_tens]
    · intro X Y e x
      rw [KitRep.sub_act,rk_iso]
  score {A} x := by
    change (V.score x.dir).IsLaw _
    rw [← x.speed, ← h.law]
    exact Score.isLaw _

end Vocal.Good

end OAI.NumberTheory.Langlands.LatticeModifications
