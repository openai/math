module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SolarModel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.PrismCarries
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Counter
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.RawBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.PhysicalVenue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.PhysicalStencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mark
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.ArithmeticGeometry.Langlands.Marker.Tag.AmpBasic
import OAI.NumberTheory.Langlands.ScoreCAT
public import OAI.NumberTheory.Langlands.Digit.API
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Valid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.Valid.ScreenBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarEval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Flag

/-!
# The physical venue in one evaluation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open ArithmeticIntersections Arith EN Annuli BLine Meters

variable [HaveSun] {B : Base} [B.R.Full]
  {p : Nat.Primes} (e : (B.prime p).Eval)
  {N : Sky finiteKit B.R} (G : GLift N)


namespace Showroom

open ArithmeticGeometry.Langlands

variable (m : Marking B)

/-- Venue of passive readings in the evaluation. -/
def venue : Venue p where
  geo := N.fiber e
  admits x f :=
    ∀ S : Study (TiltK p), S.RegOn Set.univ id →
    Markable S (m p e) x (fun z => G.fiber 1 e (f z))




open Digit

variable [G.Good]

/-- Read a ticket in the model furnished by the screen. -/
theorem physical [Digit.API] {T : PlaceTower}
    {M : Sky.Screen B N (Physical.script T)}
    (hv : M.Valid Set.univ Physical.rate 1)
    (h : M.mark G Physical.stencil ≤ m) :
    (venue e G m).Physical := by
  refine ⟨Physical.model (M.eval e), 1, Physical.valid
    (hv.good_eval (Set.mem_univ _) e) hv.pos (hv.rate_fiber e), ?_⟩
  intro A _ _ D _ g u hu L motion x hx S hs
  refine ⟨u,hu,hx,fun O ho d => ?_⟩
  have move := motion S O d.isOpen ho d.sub (hs.mono (Set.subset_univ O))
  let i (z) : (Physical.script T).samples.Name p := ⟨D, L z⟩
  have print (z) :
      (M.run G 1).eval e (i z) =
        G.fiber 1 e ((Physical.model (M.eval e)).read D (L z)) :=
    G.eval 1 e _ (hv.reg (Set.mem_univ _) (i z))

  have le : (M.run G 1).mark Physical.stencil ≤ m :=
    (le_iSup (fun t => (M.run G t).mark Physical.stencil) 1).trans h
  change Jensen.Expr e.system (HarmOn O) (m p e S O)
    (fun z => G.fiber 1 e (push g ((Physical.model (M.eval e)).read D (L z))))
  simp_rw [(G.fiber 1 e).map_push, ← print]
  apply Rack.Word.act
  apply Rack.Word.var
  apply le p e S O _
  exact Stencil.Gen.mk (d := Physical.stencil) (S := S) (U := O) (A := D.lab)
    (T := e.system) (f := G.row 1) (sample := (M.run G 1).eval e)
    (fun z => .mk (i z)) (Physical.Motion.mk D L move)



variable {A : Lab finiteKit}

/-- Put a passive point into the total register. -/
def put (x : State (N.fiber e) A) : e.Total (G.row 1 A) :=
  ⟨G.fiber 1 e x⟩

omit [G.Good] in
lemma iso : Isometry (put e G (A := A)) := by
  refine isometry_iff_dist_eq.mpr (fun x y => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_)
  rw [Weight.dist_sq]
  change (G.row 1 A).dim * dist (G.fiber 1 e x) (G.fiber 1 e y)^2 = _
  rw [(G.fiber 1 e).dist_sq, G.dim, show (1:PosReal).val = 1 from rfl, one_mul, one_mul]

omit [G.Good] in
lemma zero : put e G (A := A) 0 = 0 :=
  Weight.ext ((G.fiber 1 e).map_zero A)


omit [G.Good] in
lemma rank (x : State (N.fiber e) A) : rk (put e G x) = 0 := by
  rw [Weight.rk_def]
  exact mul_eq_zero_of_right _ ((G.fiber 1 e).centered x).rk_eq

open ProbabilityTheory

lemma centered (x : State (N.fiber e) A) :
    displacement 0 (put e G x) = gaussianReal 0 (dist x 0 ^ 2).toNNReal := by
  rw [← zero e G, Weight.rescaled_displacement]
  change ENNReal.ofReal (G.row 1 A).dim • displacement (G.fiber 1 e 0) (G.fiber 1 e x) = _
  rw [G.fiberLaw, dist_comm 0, G.dim, ENNReal.ofReal_one, one_smul,
    show (1:PosReal).val = 1 from rfl, one_mul]

variable [EvalRank]

/-- Specialization to a fiber. -/
lemma sends (x : State N.gen A) :
    ((B.prime p).canSpec.prismEval e (G.row 1 A)).Sends (G.flag 1 x)
      (put e G (N.fiberSun e x)) := by
  have := G.blue
  have h := (B.prime p).canSpec.sends_evalApp e (G.gen 1 x)
  have hloc := G.solar 1 (B.prime p) x
  change (B.prime p).canSpec.app _ = _ at hloc
  rw [← Specialization.rep_app, hloc, G.eval _ _ _ (Sky.Good.reg_sun _ _),
      Sky.Good.eval_sun] at h
  exact h



variable {ι W : Type} [Fintype ι] [AddCommGroup W] [Finite W]
  (M : ℕ) (u : Marker.Tag ι W)

/-- The raw slit marker in a fiber. -/
lemma sends_tag {t : ℝ} (ht : 0 ≤ t) :
    ((B.prime p).canSpec.prismEval e (tagRow G ι W M)).Sends
      ((tagScore G M u).scale t)
      (put e G (u.amp (N.fiber e) M t)) := by
  have := G.blue
  have h := sends e G (u.amp N.gen M t)
  rw [solar_amp _ _ _ ht] at h
  unfold tagScore
  rw [← Score2.toScore_scale, ← Score2.dilate_eq, ← GLift.flag_dilate, u.dilate_amp _ _ _ ht,
    mul_one]
  exact h

lemma carries [B.R.Excess] {S : Score (tagRow G ι W M).bdl.Cut}
    (hs : (tagRow G ι W M).bdl.ClearRay S) :
    ((B.prime p).canSpec.prismEval e (tagRow G ι W M)).Carries
      (S.pairGrid (tagScore G M u)) :=
  ((B.prime p).canSpec.prismEval_model e _).carries (G.neutral ..)
    (hs.pairGrid (tagScore_clear G M u) (G.neutral ..))

end Showroom
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
