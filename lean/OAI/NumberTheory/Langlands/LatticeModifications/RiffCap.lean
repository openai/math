module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mesh.Riff
public import OAI.NumberTheory.Langlands.LatticeModifications.Mesh.Moment
public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal.VocalScore

import OAI.NumberTheory.Langlands.LatticeModifications.VocalLaws
import OAI.NumberTheory.Langlands.Score.SbScore
import OAI.NumberTheory.Langlands.IsoA.MapFlag
import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.NumberTheory.Langlands.Score2.Gaussian
import OAI.NumberTheory.Langlands.Tits.TitsCone
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Exponential enclosure of generic scores
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open ProbabilityTheory EN Real
open scoped Ac

variable [GenericKit.{0}] [VelocityKit.{0}] [BT.AptAPI.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C]
variable {K : LabelKit} {G : Geo K} {r : KitRep K (FB C)} {V : Vocal r G}

namespace Vocal.Good

open Langlands

variable (h : V.Good) {A : Lab K}
include h

lemma pair (ξ η : Tits (State G A)) :
    ∃ c, GaussianPair ((V.score ξ).pairLaw (V.score η)) (dist ξ 0^2) (dist η 0^2) c ∧
      dist ξ η ^ 2 = dist ξ 0^2 + dist η 0^2 - 2*c := by
  rw [← h.score_isometry.dist_eq ξ η,
    ← h.score_isometry.dist_eq ξ 0,← h.score_isometry.dist_eq η 0,h.score_zero]
  have cen (z : Tits (State G A)) : (V.score z).mean = 0 := by simp [Score.mean,h.law]
  refine ⟨pairing (V.score ξ) (V.score η),
    Score2.gaussianPair (Score2.isGaussian_pairLaw ?_) (cen _) (cen _),?_⟩
  · intro t ht ht'
    rw [← h.score_isometry.interp ξ η t,h.law]
    infer_instance
  · unfold pairing; ring

end Vocal.Good

namespace Mesh
open Riff _root_.MeasureTheory

variable {X : Type*}

/-- A score envelope with prescribed law. -/
def Riff.Covers (u : Riff G X) (V : Vocal r G) (μ : Measure ℝ) : Prop :=
  ∃ A, (∀ i, (V.score (u.beam i).dir).toScore ≤ A) ∧ A.law = μ

def Cover (V : Vocal r G) (S : Song G X) (μ : Measure ℝ) : Prop :=
  ∃ u : Riff G X, u.song = S ∧ u.Covers V μ

def Cap (V : Vocal r G) (S : Song G X) (v k : ℝ) : Prop :=
  ∃ μ, Cover V S μ ∧ EBound μ v k

namespace Cover

variable {u : Riff G X} {μ : Measure ℝ}

omit [BT.AptAPI] in
lemma mk (h : u.Covers V μ) : Cover V u.song μ := ⟨u,rfl,h⟩

theorem open_cover (h : Cover V u.song μ) (v : V.Good) : u.Covers V μ := by
  obtain ⟨y,e,A,ha,rfl⟩ := h
  obtain ⟨g,_,q⟩ := Riff.song_eq.mp e
  refine ⟨(r.fiber.gate g).score A,?_,by simp [IsoA.score]⟩
  intro i s
  have d : ((y.beam i).push g).dir = (u.beam i).dir :=
    congrArg titsEnd (funext (q i))
  rw [←d,v.score_push,IsoA.ge_score]
  exact (r.fiber.gate g).sub.monotone (ha i s)

omit [BT.AptAPI] in
lemma finite {S : Song G X} (h : Cover V S μ) : IsFiniteMeasure μ := by
  obtain ⟨_,_,A,_,rfl⟩ := h
  infer_instance

omit [VelocityKit] [BT.AptAPI] in
private lemma tensorFlag_eq [Subsingleton (Eval C)]
    {P Q : FG C} (A : Score2 (Sb P)) (B : Score2 (Sb Q)) :
    (FG.tensorFlag A B).toScore = A.toScore.tensor B.toScore := by
  rfl

theorem add [Subsingleton (Eval C)] {S T : Song G X} {ν : Measure ℝ}
    (v : V.Good) (h : Cover V S μ) (k : Cover V T ν) :
    Cover V (S+T) ((μ.prod ν).map (fun x => x.1 + x.2)) := by
  obtain ⟨x,rfl,A,ha,rfl⟩ := h
  obtain ⟨y,rfl,B,hb,rfl⟩ := k
  rw [←Riff.song_tens]
  unfold Riff.tens
  refine mk ⟨(r.fiber.tensIso x.lab y.lab).score (A.tensor B), ?_,?_⟩
  · intro i t
    change (V.score ((x.beam i).tens (y.beam i)).dir).ge t ≤ _
    rw [v.score_tens,IsoA.ge_score,tensorFlag_eq]
    apply (r.fiber.tensIso x.lab y.lab).sub.monotone
    have z := (Sb.pair (r.fiber.wire x.lab) (r.fiber.wire y.lab)).tensor_mono (ha i) (hb i)
    have z' := z t
    exact z'
  · rw [IsoA.score,RankHom.law_mapScore,IsoA.scale_rankHom,
      ENNReal.ofReal_one,one_smul,Score.tensor,IndepPair.law_tensor]

theorem const (v : V.Good) (ξ : Tits (State G u.lab)) (w : ℝ)
    (hw : dist ξ 0 ^ 2 = w) (hc : ∀ i, (u.beam i).dir = ξ) :
    Cover V u.song (gaussianReal 0 w.toNNReal) := by
  apply mk
  refine ⟨(V.score ξ).toScore,fun i => by rw [hc],by rw [v.law,hw]⟩

theorem rank (v : V.Good) (h : Cover V u.song μ) (t : ℝ) :
    rk (⨆ i, (V.score (u.beam i).dir).ge t) ≤ μ.real (Set.Ici t) := by
  obtain ⟨A,ha,rfl⟩ := open_cover h v
  rw [A.law_real_Ici]
  exact rk_mono (iSup_le (fun i => ha i t))

end Cover

namespace Cap

variable {S T : Song G X} {v w a b : ℝ}

theorem zero (hv : V.Good) : Cap V (0 : Song G X) 0 1 := by
  let u : Riff G X := 0
  let ξ : RayBeam (State G u.lab) := 0
  exact ⟨_,Cover.const (u := u) hv ξ.dir 0 ξ.speed (fun _ => rfl),EBound.gaussian le_rfl⟩

omit [BT.AptAPI] in
lemma mono (h : Cap V S v a) (e : a ≤ b) : Cap V S v b := by
  obtain ⟨μ,k,r⟩ := h
  exact ⟨μ,k,r.mono e⟩

theorem path (u : Riff G X) (hv : V.Good)
    {Y : Type*} (ξ : Y → Tits (State G u.lab))
    (s : Finset Y) (hn : s.Nonempty) (z : Y → ℝ) (a b e v : ℝ)
    (hz : ∀ i ∈ s, z i ∈ Set.Icc a b)
    (hw : ∀ i ∈ s, dist (ξ i) 0 ^ 2 = v)
    (hs : ∀ i ∈ s, ∀ j ∈ s, dist (ξ i) (ξ j) ≤ |z j - z i| + e)
    (hp : ∀ x, ∃ i ∈ s, (u.beam x).dir = ξ i) :
    Cap V u.song v (1 + (b-a + (s.card-1:ℝ) * e) / √(2*π)) := by
  have hpairs : ∀ i ∈ s, ∀ j ∈ s, ∃ c d,
      GaussianPair ((V.score (ξ i)).pairLaw (V.score (ξ j))) v v c ∧
      0 ≤ d ∧ d ^ 2 = v + v - 2*c ∧ d ≤ |z j - z i| + e := by
    intro i hi j hj
    obtain ⟨c,hc⟩ := hv.pair (ξ i) (ξ j)
    rw [hw i hi,hw j hj] at hc
    exact ⟨c,_,hc.1,dist_nonneg,hc.2,hs i hi j hj⟩
  have bnd i (hi : i ∈ s) : EBound (V.score (ξ i)).law v 1 := by
    rw [hv.law,←hw i hi]
    exact EBound.gaussian (sq_nonneg _)
  obtain ⟨A,ha,hA⟩ := moment_path (fun i => (V.score (ξ i)).toScore)
    s hn z a b e v hz bnd hpairs
  refine ⟨_,Cover.mk ⟨A,?_,rfl⟩,hA⟩
  intro x
  obtain ⟨i,hi,h⟩ := hp x
  rw [h]; exact ha i hi

variable [Subsingleton (Eval C)]

theorem add (hv : V.Good) (h : Cap V S v a) (k : Cap V T w b) :
    Cap V (S+T) (v+w) (a*b) := by
  obtain ⟨μ,h,e⟩ := h
  obtain ⟨ν,k,f⟩ := k
  have := h.finite
  have := k.finite
  exact ⟨_,Cover.add hv h k,e.add f⟩

theorem sum (hv : V.Good) {ι : Type*} (s : Finset ι)
    {S : ι → Song G X} {v a : ι → ℝ} (h : ∀ i, Cap V (S i) (v i) (a i)) :
    Cap V (∑ i ∈ s, S i) (∑ i ∈ s, v i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (X := X) hv)
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.prod_insert hi]
    exact add hv (h _) ih

omit [GenericKit] [VelocityKit] [BT.AptAPI] in
private lemma tail {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : EBound μ v a) (m : Micro) (hw : 0 < w) (he : v + w = m.peak ^ 2)
    (s : ℝ) :
    (((μ.prod (gaussianReal 0 w.toNNReal)).map
      (fun x => x.1 + x.2))).real (Set.Ici (m.peak^2 + s)) ≤
      m.tail * exp (-s) * (m.peak / √w * a) := by
  let c := Normal.leading (√w) * exp (-(v+s))
  have hc : 0 ≤ c := mul_nonneg (Normal.leading_pos (by positivity)).le (by positivity)
  let E := (fun x : ℝ × ℝ => x.1 + x.2) ⁻¹' Set.Ici (m.peak^2 + s)
  have hs : MeasurableSet E := measurableSet_Ici.preimage (by fun_prop)
  have hi : Integrable (E.indicator (1 : ℝ × ℝ → ℝ))
      (μ.prod (gaussianReal 0 w.toNNReal)) :=
    (integrable_const (1 : ℝ)).indicator hs
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, ←integral_indicator_one hs, integral_prod _ hi]
  calc
    _ ≤ ∫ x, c * exp x ∂μ := by
      refine integral_mono hi.integral_prod_left (hμ.integrable.const_mul c) fun x => ?_
      have e : (fun y : ℝ => E.indicator (1 : ℝ × ℝ → ℝ) (x,y)) =
          (Set.Ici (√w ^ 2 + (v+s-x))).indicator 1 := by
        ext y
        simp [Set.indicator,E,←he,sq_sqrt hw.le]
        split_ifs <;> first | rfl | exfalso; linarith
      rw [e,integral_indicator_one measurableSet_Ici,
        show w.toNNReal = (√w ^ 2).toNNReal by rw [sq_sqrt hw.le],
        Normal.gaussian_sq_Ici (by positivity)]
      apply (Normal.tail_peak (by positivity) _).trans_eq
      unfold c
      rw [mul_assoc, ←exp_add]
      ring_nf
    _ ≤ c * (exp (v/2)*a) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hμ.bound hc
    _ = _ := by
      rw [Micro.tail_eq_leading]
      unfold c Normal.leading Normal.density
      rw [sq_sqrt hw.le,←he]
      field_simp
      rw [←exp_add, ←exp_add,mul_assoc a,←exp_add]
      ring_nf

theorem rank_bound {u : Riff G X}
    (hv : V.Good) (e : u.song = S + T)
    (m : Micro) (hw : 0 < w) (he : v + w = m.peak ^ 2)
    (h : Cap V S v a) (g : Cover V T (gaussianReal 0 w.toNNReal))
    (s : ℝ) :
    rk (⨆ i, (V.score (u.beam i).dir).ge (m.peak^2+s)) ≤
      m.tail * exp (-s) * (m.peak / √w * a) := by
  obtain ⟨μ,h,k⟩ := h
  have := h.finite
  apply le_trans _ (tail k m hw he s)
  apply Cover.rank hv
  rw [e]
  exact Cover.add hv h g

end Cap

end Mesh

end OAI.NumberTheory.Langlands.LatticeModifications
