module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactNative
public import OAI.NumberTheory.Transcendence.MumfordTate.M.PeriodODE
import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactConn

/-!
# The native cohomology as a journey
-/

open Matrix Polynomial

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH Betti

open scoped Matrix.Norms.Operator in
lemma runs_reciprocal {B : L.Base} {n : Type} [DecidableEq n] [Fintype n]
    (J : Journey B n) (q) (N)
    (h : SolutionOn (·⁻¹) (X * q) N J.P) :
    J.Runs (reciprocal B q N) := by
  intro r
  have k := (h r r.z⁻¹ (inv_inv _).symm).scomp _ (hasDerivAt_inv r.z_ne)
  simp only [Function.comp_def, inv_inv] at k
  simp only [reciprocal, Matrix.smul_mul, inv_pow]
  rwa [smul_neg] at k

variable [Geo.Comparison] [NcfFacts] [LogFam.DiskTheorem]
    {B : L.Base} {D : Fort B}

attribute [local irreducible] LogFam.DR Cell.coh

omit [Geo.Comparison] [NcfFacts] [LogFam.DiskTheorem] in
lemma unique_period [StiffGeometry] (S : Setup) {e : S.AffFrame} {A A' : S.ComparisonData}
    (h : S.Describes e A) (h' : S.Describes e A') {z : S.base.plane}
    (γ : πpath S.base.anchor z) : A γ = A' γ := by
  have hx : RingHom.id ℂ (z : ℂ) = (z : ℂ) := rfl
  rw [← h.frames_period hx, ← h'.frames_period hx]
  congr 1
  apply Cell.Frames.ext
  · rw [h.frames_b, h'.frames_b]
  · apply DFunLike.ext
    intro i
    rw [h.frames_d, h'.frames_d]

omit [Geo.Comparison] [NcfFacts] [LogFam.DiskTheorem] in
lemma denominator (S : Setup) :
    ∃ q, S.C.inv.d = X * q ∧ InvDenom S.base q := by
  obtain ⟨q,hq⟩ := X_dvd_iff.mpr S.C.inv.coeff_zero
  refine ⟨_,hq,⟨?_, fun z => ?_⟩⟩
  · have h := S.C.inv.coeff_one
    rwa [hq, coeff_X_mul, coeff_zero_eq_eval_zero] at h
  have h : evQ (z : ℂ)⁻¹ S.C.inv.d ≠ 0 :=
    ((S.at_inv (S.on_complex z)).isUnit (S.on_complex z)).ne_zero
  rw [hq, map_mul] at h
  exact right_ne_zero_of_mul h

omit [LogFam.DiskTheorem] in
lemma horizontal_total [StiffGeometry] (S : Setup)
    (J K : Journey S.base S.indices) (f g : S.TotalFrame)
    (hf : J.P = (S.periods f).along) (hg : K.P = (S.periods g).along)
    {N M} (hj : J.Runs N) (hk : K.Runs M) :
    ∃ T : GL S.indices S.R, Horizontal N M T.val := by
  refine ⟨glBetween S.R f g,
    Strand.Connects.horizontal (f := ⟨1,_⟩) (fun r => ?_) hj hk⟩
  dsimp only
  rw [hf, hg, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  exact S.periods_transform f g (f.formsBasis.expresses g.formsBasis) r.path

lemma mkFacts (h : D.Ok) : D.NativeFacts := by
  obtain ⟨_,w⟩ := h.strong
  have ep : D.native.P = (D.S.affPeriods D.e).along :=
    funext fun _ => unique_period _ h.describes (D.S.describes _) _
  have hj : D.native.Runs (finiteConn _ D.matrix) := by
    rw [Journey.Runs, ep]
    exact D.S.solution D.e
  refine ⟨fun p r => ?_, hj, D.S.canonical D.e, ?_⟩
  · rw [ep]
    exact congrArg Units.val (D.S.periods_mon _ w.toPrepared p r.path)
  obtain ⟨b⟩ := D.S.exists_frame D.S.second
  obtain ⟨q,hq,hqd⟩ := denominator D.S
  let f := D.S.restrict D.S.first D.e
  let g := D.S.restrict D.S.second b
  let K : Journey D.S.base D.S.indices := ⟨D.native.mon, (D.S.periods g).along⟩
  refine ⟨q, hqd, D.S.matrix b, horizontal_total D.S D.native K f g ep rfl hj
    (runs_reciprocal _ _ _ ?_)⟩
  rw [← hq]
  exact D.S.solutionOn D.S.second b D.S.param_inv

public theorem Native.assemblyStep : Native :=
  ⟨fun h => mkFacts h⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
