module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.ColorAPI.Color
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Receiver
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.Prism.PrismRebaseProof
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.EN.ReadLine
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.EN.CapAlg
import OAI.NumberTheory.Langlands.EN.Solar
import OAI.NumberTheory.Langlands.SelAPIRoots
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Flag
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Echo in the passive register
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open EN Lab Passive ArithmeticIntersections Arith Meters

variable {p : Nat.Primes} [HaveSun] [EvalRank]
    {B : Base} [B.R.Full] {v : B.R.Place} {N : Sky finiteKit B.R}
    (G : GLift N) [G.Good] (e : v.Eval)

def echo {D : Lab finiteKit} (x : State (N.fiber e) D) : e.Total (G.row 1 D) :=
  ⟨G.fiber 1 e x⟩

attribute [local instance] BTMetric.rankCC BT.cat

omit [EvalRank] [G.Good] in
lemma echo_iso {D} : Isometry (echo G e (D := D)) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [Weight.dist_eq]
  change Real.sqrt (G.row 1 D).dim * dist (G.fiber 1 e x) (G.fiber 1 e y) = _
  rw [G.dim,Real.sqrt_one,one_mul]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [Print.dist_sq]
  exact one_mul _

private lemma echo_spec {D} (x : State N.gen D) :
    (v.canSpec.prismEval e (G.row 1 D)).send (G.flag 1 x).toScore =
      echo G e (N.fiberSun e x) := by
  exact Weight.ext (G.fiber_spec 1 e x)

variable {ℓ m : ℕ} {T : ℝ} {D E : ALab finiteKit}

private def turn (a : D →+ E) := shear (A := D.lab) E ⟨a,trivial⟩

private lemma echo_graph (a : D →+ E) {t : ℝ} (ht : 0 ≤ t) :
    (v.canSpec.prismEval e (G.row 1 (D.prod E).lab)).send
        (((markers G).mark (graph D E a)).toScore.scale t) =
      echo G e (push (turn a).symm
        ((0 : State (N.fiber e) D.lab) ⊗ₑ anchor (N.fiber e) E.lab (speed E*t))) := by
  let := G.blue
  change (v.canSpec.prismEval e (G.row 1 (D.prod E).lab)).send
      (((G.flag 1 (readLine N.gen (graph D E a) (speed E))).scale t).toScore) = _
  rw [←Score2.dilate_eq,←G.flag_dilate,dilate_readLine _ _ _ ht,
    echo_spec,Solar.map_readLine,graph,readLine_pull,readLine_snd,mul_comm t]
  rfl

open _root_.Filter

lemma echo_receiver [SensorAPI] {S : PhysicalModel p (N.fiber e)}
    (hv : S.Valid 1) (hm : 0 < m) (hT : 0 < T)
    (hD : Killed (ℓ^m) D)
    {o : e.Total (G.row 1 (D.prod E).lab)}
    (ho : echo G e (melody S ℓ m T D E 0) = o)
    {Q : Prism (G.row 1 (D.prod E).lab).bdl.Cut o}
    (hq : (v.canSpec.prismEval e (G.row 1 (D.prod E).lab)).Rebases Q)
    {J : Ink p (e.Total (G.row 1 (D.prod E).lab))}
    (teeth : ∀ {V}, p.val = ℓ → Drawing (D.prod E) V →
      (∃ d, ∀ z, ‖z‖ < 1 →
        dist (melody S ℓ m T D E 0) (S.read (D.prod E) (V z)) = d) →
        Teeth J o (fun z => echo G e (S.read (D.prod E) (V z))))
    {K : GField} (a : K.G → D →+ E) :
    Receiver S ℓ m T D E a J o
      (tones (G.row 1 (D.prod E).lab).bdl Q (plot G D E a)) (echo G e) := by
  let := G.blue
  let x := melody S ℓ m T D E
  let y i t := push (turn (a i⁻¹)).symm (x t)
  have hx s t : dist (x s) (x t) =
      |s-t| * (speed E * √(rate (N.fiber e) E.lab)) := by
    unfold x melody
    rw [dist_tens_tens_left,dist_anchor,←mul_sub, abs_mul, abs_of_nonneg (speed_nonneg E)]
    ring
  have hy i : IsGeoRay (fun t => echo G e (y i t)) :=
    .of_dist _ (fun _ _ _ _ =>
      ((echo_iso G e).dist_eq ..).trans ((dist_push ..).trans (hx ..)))
  have ok := SensorAPI.ok S hv (ℓ := ℓ) hm hT
  have fixed i t (h : push (turn (a i⁻¹)) (x t) = x t) :
      y i t = x t :=
    (congrArg (push _) h).symm.trans (push_symm_push ..)
  have h0 i : echo G e (y i 0) = o := by
    suffices y i 0 = x 0 by rwa [this]
    apply fixed
    unfold x melody
    rw [mul_zero]
    exact (((ok.caps hD).low.all E _).emit).eq
  have eq i {t} (ht : 0 ≤ t) :
      tones (G.row 1 (D.prod E).lab).bdl Q (plot G D E a) i t = echo G e (y i t) := by
    let P := v.canSpec.prismEval e (G.row 1 (D.prod E).lab)
    let F := plot G D E a i
    change Q.send (F.toScore.scale t) = _
    rw [←Q.ray_rayEnd F.l2 ht,←hq.rayEnd F.l2]
    symm
    rw [← h0 i]
    refine (hy i).asymptotic_bounded (P.rayEnd F.toScore) 0
      (dist (sensor S ℓ m T D) 0) ?_ ht
    filter_upwards [eventually_ge_atTop 0] with s hs
    rw [P.ray_rayEnd F.l2 hs]
    have hh := echo_graph G e (a i⁻¹) hs
    change P.send (F.toScore.scale s) = _ at hh
    unfold y x melody
    rw [hh, (echo_iso G e).dist_eq, dist_push, dist_tens_tens_right]
  refine {
    valid := hv
    iso := echo_iso G e
    base := ho
    earlier := ?_
    ray := ?_
    literal := eq
    away := ?_
    teeth := teeth
  }
  · have ray : IsGeoRay (echo G e ∘ x) :=
      .of_dist _ (fun _ _ _ _ => ((echo_iso G e).dist_eq ..).trans (hx ..))
    intro s t hs ht
    rw [← ho]
    exact ray.interp_zero hs.le ht
  · intro i s t hs ht
    rw [eq i (hs.le.trans ht),eq i hs.le,← h0 i]
    exact (hy i).interp_zero hs.le ht
  · intro hp i t ht h
    rw [eq i ht]
    refine congrArg _ (fixed _ _ ?_)
    unfold x melody
    rw [ok.away hp D]
    exact (emit_anchor _ _ _ h).eq

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
