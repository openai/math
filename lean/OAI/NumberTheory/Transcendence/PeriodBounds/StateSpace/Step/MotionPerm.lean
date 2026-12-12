module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Dial
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Surface
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Core
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Ambient
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Realify

/-!
# Exact restrictions by eventual crop equivariance; sign
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace RoundTrip

open AmbientSpace (embed embed_lives restrict_le_embed restrict_lim)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- Compare Mesh.Generators wrap_int (here avoiding that dependency).
lemma det_int {g : Matrix ι ι ℤ} (hg : IsUnit g.det) :
    |(g.map (Int.cast : ℤ → ℝ)).det| = 1 := by
  rw [← Int.cast_det]
  exact_mod_cast Int.isUnit_iff_abs_eq.mp hg

lemma tri_neg {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
    {e : X ≃ Q × K} (he : GoodChart e) :
    Triangular e e (Equiv.neg X).symm (Equiv.neg Q).symm (Equiv.neg K).symm :=
  he.triangular he (AddEquiv.neg X).toAddMonoidHom (-·) (-·)
    (fun _ => map_neg _ _) (fun _ => (map_neg _ _).symm)

variable [Digit] {A : Arena}

omit [Fintype ι] [DecidableEq ι] in
lemma crop_tri [Arena.Facts]
    {C B : DigitBand ι} (h : C ≤ B)
    (p : Equiv.Perm (Labels B)) (q : Equiv.Perm (Labels C))
    (d : Equiv.Perm (Labels (B.low C.lo))) (w : Equiv.Perm (Labels (B.high C.lo)))
    (u : Equiv.Perm (Labels (B.high C.hi)))
    (f : Triangular (B.cut C.lo).split (B.cut C.lo).split p.symm d.symm w.symm)
    (g : Triangular (DigitBand.finish h).split (DigitBand.finish h).split w.symm q.symm u.symm)
    {x : A (Labels B)} {l r : ℝ} (hx : Arena.Caps l r x) :
    DigitBand.crop h (run p x) = run q (DigitBand.crop h x) := by
  rw [DigitBand.crop, Arena.gradeK_section (B.cut C.lo).good _ _ _ _ f hx,
    Arena.gradeQ_section (DigitBand.finish h).good _ _ _ _ g (hx.gradeK (B.cut C.lo).good)]
  rfl

variable [AmbientSpace.AmbientLaw] [CoreLaw] [CodeFacts] [RunLaw]
variable [A.FlagInterpolation] [A.Fold] {t : Therm}

lemma restrict_via {g : Matrix ι ι ℤ} (hg : IsUnit g.det) (C : DigitBand ι)
    (q : Equiv.Perm (Labels C)) (x : StateSpace A t ι)
    (hq : ∀ n (h : C ≤ radial n) (y : A (box ι n)), Arena.Caps t.l t.u y →
      DigitBand.crop h (run ((Region.radius n).aut hg).toEquiv y) =
        run q (DigitBand.crop h y)) :
    (x.act (g.map Int.cast)).restrict C = run q (x.restrict C) := by
  refine tendsto_nhds_unique
    (restrict_lim C (lives _) (implement (det_int hg) (CodeLaw.integral hg) x)
      (.of_forall fun _ => embed_lives _))
    (((isometry_run q).continuous.continuousAt.tendsto.comp
      (restrict_lim C (lives x) (tendsto_rho x) (.of_forall fun _ => embed_lives _))).congr' ?_)
  filter_upwards [C.eventually_radial] with n h
  rw [Function.comp_apply, restrict_le_embed h, restrict_le_embed h]
  exact (hq n h _ (caps_restrict _ x)).symm

variable [Arena.Facts]

lemma restrict_neg_one (x : StateSpace A t ι) (B : DigitBand ι) :
    (x.act (-1)).restrict B = run (Equiv.neg _) (x.restrict B) := by
  have m : IsUnit (-1 : Matrix ι ι ℤ).det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one.neg)
  have e : (-1 : Matrix ι ι ℤ).map (Int.cast : ℤ → ℝ) = -1 := by
    ext; simp [Matrix.one_apply]
  rw [← e]
  apply restrict_via m
  intro n h y hy
  have f (J : Region) : (J.aut m).toEquiv = Equiv.neg _ := by
    apply Equiv.ext; intro z
    change J.op (-1) z = -z
    rw [Region.op_eq, Matrix.map_neg, Matrix.map_one _ (map_zero _) (map_one _)]
    exact (Matrix.neg_mulVec (α := Word J) _ _).trans (congrArg Neg.neg (Matrix.one_mulVec _))
    exact map_neg _
  rw [f]
  exact crop_tri h _ _ _ _ _ (tri_neg (DigitBand.Parts.good _)) (tri_neg (DigitBand.Parts.good _)) hy

end RoundTrip

theorem SignLaw.of_prerequisites [AmbientSpace.AmbientLaw] [CoreLaw] [CodeFacts] [RunLaw]
    [Arena.Facts] [ActLaw] : SignLaw where
  restrict_neg_one := RoundTrip.restrict_neg_one
  act_dial hg s x := by
    rw [dial, dial, ← act_mul hg (dialMatrix_det_ne _ _),
      ← act_mul (dialMatrix_det_ne _ _) hg, dialMatrix_eq]
    simp

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
