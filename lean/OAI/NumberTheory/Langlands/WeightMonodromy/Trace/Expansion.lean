module

public import OAI.NumberTheory.Langlands.WeightMonodromy.CompareAPI
public import OAI.NumberTheory.Langlands.FRep.Recognized
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.FRep.FRepDensity

/-!
# Expanding into simple types
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Trace

open _root_.Filter

noncomputable section

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
variable {X V : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
  {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'}
variable {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

/-- A decomposition, grouping like terms. -/
structure Expansion (X : FRep (QpBar p) (AbsGal F)) where
  I : Type
  [finite : Fintype I]
  U : I → FRep (QpBar p) (AbsGal F)
  m : I → ℕ
  pos i : 0 < m i
  iso : X.Iso (FRep.pi fun i => (U i).copies (m i))
  simple i : (U i).Simple
  pair : Pairwise fun i j => ¬ (U i).Iso (U j)
  embeds i : (U i).Embeds X
  ok : X.TraceOK

attribute [instance] Expansion.finite

namespace Expansion

variable (c : Expansion X)

abbrev wt (i : c.I) := (c.U i).dim

def support : FRep (QpBar p) (AbsGal F) :=
  FRep.pi fun i => (c.U i).copies (c.wt i)

/-- Virtual expansion, omitting zeros. -/
def chorus (a : c.I → ℚ) :
    Chorus (QpBar p) (AbsGal F) {i : c.I // a i ≠ 0} :=
  ⟨fun i => c.U i, fun i => a i⟩

/-- Multiplication by multiplicity. -/
def mult (i : c.I) : ℚ := c.m i

theorem mult_ne (i) : c.mult i ≠ 0 := Nat.cast_ne_zero.mpr (c.pos i).ne'

theorem traceOK (i) : (c.U i).TraceOK := c.ok.of_embeds (c.embeds i)

theorem wt_pos (i) : 0 < c.wt i := (c.simple i).dim_pos

theorem chorusOK (a) : (c.chorus a).OK where
  full :=
    { density := FRep.span_range_simple (fun i : {i : c.I // a i ≠ 0} => c.U i)
        (fun _ => c.simple _) (fun _ _ h => c.pair (Subtype.coe_injective.ne h))
      dim_pos := fun i => c.wt_pos i
      ne := fun i => Rat.cast_ne_zero.mpr i.property }
  cont i := (c.traceOK i).isContinuous
  ram i := (c.traceOK i).finitelyRamified

theorem chorusGood (a) {v} (h : X.BigGood v) : (c.chorus a).Good v :=
  fun w hw => ⟨(h w hw).1, fun i => (h.of_embeds (c.embeds i) w hw).2⟩

theorem sum_supp {B : Type} [AddCommMonoid B] (a : c.I → ℚ)
    (f : c.I → B) (h : ∀ i, a i = 0 → f i = 0) :
    ∑ i : {i // a i ≠ 0}, f i = ∑ i, f i := by
  conv_rhs => rw [← Fintype.sum_subtype_add_sum_subtype (fun i => a i ≠ 0) f]
  refine (add_zero _).symm.trans (congrArg (_ + ·) (Finset.sum_eq_zero ?_).symm)
  exact fun i _ => h i.val (not_not.mp i.property)

theorem char_chorus (a g) :
    (c.chorus a).char g = ∑ i, (a i : QpBar p) * (c.U i).char g :=
  c.sum_supp a (fun i => (a i : QpBar p) * (c.U i).char g) fun i hi => by simp [hi]

theorem char (g) :
    X.char g = ∑ i, (c.mult i : QpBar p) * (c.U i).char g := by
  rw [c.iso.char]
  simp [mult]

theorem char_mult : (c.chorus c.mult).char = X.char :=
  funext fun g => (c.char_chorus _ g).trans (c.char g).symm

theorem char_support (g) :
    c.support.char g = ∑ i, (c.wt i : QpBar p) * (c.U i).char g := by
  simp [support]

def test (ι : AlgClosure ℚ →+* QpBar p) (v : FinPlace F)
    (f : Polynomial (AlgClosure ℚ)) (i : c.I) : ℕ := (c.U i).testRank v.aFrob (f.map ι)

variable (ι)

theorem testRank (v : FinPlace F) (f : Polynomial (AlgClosure ℚ)) :
    X.testRank v.aFrob (f.map ι) = ∑ i, c.m i * c.test ι v f i := by
  rw [c.iso.testRank, FRep.testRank_pi]
  simp only [FRep.testRank_copies, test]

theorem testRank_support (v : FinPlace F) (f : Polynomial (AlgClosure ℚ)) :
    c.support.testRank v.aFrob (f.map ι) = ∑ i, c.wt i * c.test ι v f i := by
  simp only [support, FRep.testRank_pi, FRep.testRank_copies, test]

theorem rank (a v f) :
    (c.chorus a).rank ι v f =
      ∑ i : {i // a i ≠ 0}, c.wt i * c.test ι v f i := rfl

theorem rank_mult (v f) :
    (c.chorus c.mult).rank ι v f = c.support.testRank v.aFrob (f.map ι) := by
  rw [rank, testRank_support]
  exact c.sum_supp c.mult (fun i => c.wt i * c.test ι v f i) fun i h => (c.mult_ne i h).elim

end Expansion

end

end OAI.NumberTheory.Langlands.WeightMonodromy.Trace
