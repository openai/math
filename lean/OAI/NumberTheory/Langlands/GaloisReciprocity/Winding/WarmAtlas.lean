module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.WarmAPI
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WireAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Down
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalEval
import OAI.NumberTheory.Langlands.Base.Dual.DualArtin
import OAI.NumberTheory.Langlands.ArtinLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.ReverseMotionValid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PostKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.GalCompatible
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProjBasic

/-!
# Atlas wires by reversal
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Arith FundamentalCurve Filter

variable {B E : Base} [B.Valid] [E.Valid]
    {T : Tower B} [T.Valid]
    (A : T.Atlas) [A.Valid]
    {r : Reversal B.R E.R} (hr : B.Dual E r)
    {F : GField} {q : LieQuotient T.K}
    (h : LieQuotient.artin T.K F ≤ q)

omit [B.Valid] in
theorem handoff :
    (T.motion q).Transition (B.artin F) (TimeGroup.map (LieQuotient.toArtin h)) := by
  apply ((T.proj_motion q).transition_iff (T.proj_artin F) (T.isLevel q) _).mpr
  ext x : 1
  exact Prod.ext rfl (LieQuotient.toArtin_proj h x.2)

variable [EvalSimplex] [HaveGroupingKit]

include hr in
theorem off_sparse {m : PrimeMotion E.P q.G}
    (z : m.ReverseOf (T.motion q) r) (hq : m.retained ∈ cosparse) :
    ∀ᶠ p in cosparse, p ∈ m.retained ∧
      (m.map (LieQuotient.toArtin h)).h p = (E.artin F).h p := by
  filter_upwards [hq, (handoff h).event] with p hp ht
  refine ⟨hp, ?_⟩
  funext f
  let e := (hr.prime p).symm.eval f
  have ef : (hr.prime p).Matches e f := (hr.prime p).matches_iff.mpr ((hr.prime p).eval_symm_eval f)
  change LieQuotient.toArtin h (m.h p f) = _
  rw [z.eq_h p hp e f ef, ← hr.artin_matches ef F]
  exact congrArg Prod.snd (ht e)

variable [HaveTapeWire] [HaveCanSpec]

include hr in
public theorem warm_lie :
    ∃ m : PrimeMotion E.P q.G, m.Valid ∧ m.Horizon ∧
      ∀ w : ℝ, 0 < w →
      ((A.proj (.lie q)).wire r w).Wide m w ∧
      GoodWire E F (((A.proj (.lie q)).wire r w).down (LieQuotient.toArtin h)) w := by
  let m := (T.motion q).reverse E.P r (fun p _ => hr.prime p)
  have z : m.ReverseOf (T.motion q) r := PrimeMotion.reverse_reverseOf ..
  have v := A.phase q
  have hm : m.Valid := v.motion.reverse (E.valid_P.mono (Set.subset_univ _)) r _
  refine ⟨m, hm, z.horizon v.motion hm v.horizon, fun w hw => ?_⟩
  have u := v.wide (G := q.G) z hm hw
  have u' := u.down (LieQuotient.toArtin h) (LieQuotient.toArtin_surjective h)
  refine ⟨u, _, u'.toGood, mem_cosparse.mp ?_⟩
  exact off_sparse hr h z (T.isLevel q).retained_mem

public theorem warm_aux : WarmAPI where
  warm {B E} _ _ {T} _ A _ {r} hr F w hw := by
    let q := LieQuotient.artin T.K F
    let h : LieQuotient.artin T.K F ≤ q := le_rfl
    obtain ⟨_, _, _, ok⟩ := warm_lie A hr h
    let l : A.tape.Label q.G := A.proj (.lie q)
    let φ := LieQuotient.toArtin h
    have eq : A.label.post (GalCompact.artin T.K F) = l.post φ := by
      change _ = (A.label.post q.proj).post φ
      rw [Tape.Label.post_post, show φ ∘ q.proj = _ from
        funext (LieQuotient.toArtin_proj h)]
    have slot : (fun f => r.cut ((l.post φ).kernel w f)) =
        ((l.wire r w).down φ).slot := by
      funext f
      have vl : l.Valid := (A.phase q).label
      rw [vl.kernel_post A.tapeValid φ (LieQuotient.toArtin_surjective h)]
      rfl
    rw [eq, slot]
    exact (ok w hw).2

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
