module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Runs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Dais

/-!
# Kindling a run

Using optimal pencil rates, build runs by the factorial trail.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open ED Division ArithmeticIntersections Arith FundamentalCurve Forms _root_.CategoryTheory Filter
open scoped Ac

namespace ArithmeticIntersections.Arith.Brief

variable {R : Arith} {k : Type} [Field k] [Division] [Algebra K0 k]
  {s : k →+* R.k} (x : Brief s)

/-- Promote to glint by specifying chart lattices. -/
@[implicit_reducible] def kindle (f : Width Unit → x.act.carrier.Chart) : Glint s where
  toBrief := x
  D := {
    obj W := (f W).val.rep
    rel a := (x.act.hom (x.frame.eval a)).asRel
  }
  e _ := .refl _

variable (f : Width Unit → x.act.carrier.Chart)

lemma eval_kindle {U W} (a : Arrow U W) :
    (x.kindle f).eval a = x.act.hom (x.frame.eval a) := by
  change aid _ ≫ₐ x.act.hom (x.frame.eval a) ≫ₐ aid _ = _
  simp

variable {x} (hx : x.Good)

include hx

lemma good_kindle : (x.kindle f).Good where
  brief := hx
  rat W := chart_rat (f W)
  rel a := by rw [eval_kindle]; rfl

lemma integral_kindle {U W} (a : Arrow U W) :
    (x.kindle f).Integral a ↔ x.frame.eval a ∈ hx.dais.reach (f U) (f W) := by
  rw [Glint.Integral, eval_kindle]
  rfl

lemma slope_kindle (U) : (x.kindle f).slope U = hx.dais.d (f U) := rfl

omit hx

variable [Points k] [Points.FramesAPI k]

def Lit (hx : x.Good) : Prop :=
  Edifice.Wide k x.A ∧ x.frame.Rate hx.dais (2*x.cost)

/-- Every brief matches a lit brief of the same rank. -/
def Kindling (s : k →+* R.k) : Prop :=
  ∀ (x : Brief s), x.Good → ∃ (y : Brief s) (hy : y.Good) (f : x.A ⟶ y.A),
    Lit hy ∧ x.act.Matches y.act f ∧ Phi.map f x.pt = y.pt ∧ x.rank = y.rank

end ArithmeticIntersections.Arith.Brief

namespace FundamentalCurve

def PhiAmp (k : Type) [Field k] [Division] [Laws] [Algebra K0 k]
    [Points k] [Points.FramesAPI k] : Prop :=
  ∀ {A : CommAlgCat.{0} k} (p : Framed k Unit A) (n : ℕ),
    (p.amp n).phi 1 = n.factorial • p.phi 1

namespace Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  [SecondCountableTopology T.K] [Division] [Laws] [UnaryLaw] [Algebra K0 B.k]
  [Points B.k] [Points.FramesAPI B.k]
  {L : T.Level} [L.CoreScores]

lemma kindle_lit (ha : PhiAmp B.k) {x : Brief L.scalarHom} (hx : x.Good)
    (hl : Brief.Lit hx) {δ : ℝ} (hd : 0 < δ) : ∃ g, Run x δ g := by
  obtain ⟨f,hf⟩ := x.frame.trail hx.dais hl.1 hl.2 (show 0 < 2*δ by positivity)
  let y (n : ℕ) : Brief _ := ⟨x.A,x.frame.amp n,x.act⟩
  let g (n : ℕ) := (y n).kindle (f n)
  have pt n : (y n).pt = n.factorial • x.pt := ha x.frame n
  have gh n : (y n).Good := hx
  have cost n : (g n).cost = (n.factorial:ℝ)^2 * x.cost := by
    change x.act.q (y n).pt = _ * x.act.q x.pt
    rw [pt]
    simpa [Nat.cast_smul_eq_nsmul] using! x.act.q.smul n.factorial x.pt
  refine ⟨g, fun n => Brief.good_kindle _ (gh n), fun _ => rfl, cost, ?_, ?_, ?_, ?_⟩
  · intro n
    change L.route x.act (y n).pt = _ • L.route x.act x.pt
    rw [pt, map_nsmul, Nat.cast_smul_eq_nsmul]
  · intro n
    change (f n 0).val.rep = (f 0 0).val.rep
    rw [hf.base]
  · intro W
    filter_upwards [hf.degree W] with n e
    rw [cost]
    rw [abs_mul, abs_of_nonneg (sq_nonneg (n.factorial:ℝ)), abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at e
    change |hx.dais.d (f n W) - hx.dais.d (f n 0) - _| ≤ _
    convert e using 1
    · congr 1
      ring
    · ring
  · intro U W a
    filter_upwards [hf.integral a] with n e
    exact (Brief.integral_kindle _ (gh n) a).mpr e

theorem hasRuns [Points.HeightAPI B.k] [L.Routes] [L.Stable]
    (ha : PhiAmp B.k) (h : Brief.Kindling L.scalarHom) : L.HasRuns := by
  intro x hx δ hd
  obtain ⟨y,hy,f,hl,he,hp,hr⟩ := h x hx
  obtain ⟨g,hg⟩ := kindle_lit ha hy hl hd
  have ev : image x = image y := by
    rw [image, image, ← hp]
    exact L.route_echo.matches_eq hx hy he _
  have ec : x.cost = y.cost := by
    rw [Brief.cost, Brief.cost, ← hp]
    exact (he.q hx hy _).symm
  refine ⟨g, ⟨hg.good, ?_, ?_, ?_, hg.base, hg.slope, hg.integral⟩⟩
  · intro n; rw [hr, hg.rank]
  · intro n; rw [ec, hg.cost]
  · intro n; rw [ev, hg.flash_eq]

end Tower.Level
