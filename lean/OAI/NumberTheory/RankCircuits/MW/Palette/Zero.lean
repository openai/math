/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Palette.Shop
public import OAI.NumberTheory.RankCircuits.MW.Tango.Panel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Palette

open NSA Growth HX HX.Obj Square Cabinet Tango
open EmbedStd (up)
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} {R : Rotor C S} {ι : Type} [Fintype ι] [DecidableEq ι]
  (P : Palette R ι)

open Basin Assembly
variable {P} {B : Basin R}

private theorem add_allowed {z w : ι → ℝ} (a : Allowed C z) (b : Allowed C w) :
    Allowed C (z+w) := by
  intro i; rw [Pi.add_apply,mul_add]; exact (pigment C.E).add_mem (a i) (b i)

private theorem pair_push (W : Mark ι) (L : Pole ι) (y z : ι → ℝ) :
    W + push L y + push L z = W + push L (y + z) := by
  ext; simp [push,mul_add,add_assoc]

theorem free_push (br : R.Brokers) (zero : P.ρ = 0)
    {X : B.Pt} (g : P.Reg X) {W} (v : Permits C W) (L)
    {z} (a : Allowed C z) {h} (p : P.spot W X h) :
    P.spot (W + push L z) X h := by
  let D : Set ℝ := {k | ∃ y, Allowed C y ∧ P.spot (W + push L y) X k}
  have b : BddBelow D := ⟨0,by rintro _ ⟨_,_,q⟩; exact Price.nn q⟩
  have d : h ∈ D := by
    refine ⟨0,Admits.zero,?_⟩
    rw [show push L 0 = 0 by ext; simp [push],add_zero]; exact p
  apply (B.epi _).closed; intro ε e
  obtain ⟨k,⟨y,r,q⟩,l⟩ := exists_lt_of_csInf_lt
    (show D.Nonempty from ⟨_,d⟩) (show sInf D < sInf D + ε/2 by linarith)
  have b' := add_allowed r.neg a
  obtain ⟨u,w,r₁,r₂,t⟩ := split br (v.add (r.push L)) b' g q (Capped.st (has_sts (g L false)))
  rw [pair_push,add_neg_cancel_left] at r₁
  rw [pair_push] at r₂
  refine ⟨X,u,r₁,by rwa [dist_self],?_⟩
  have : w ∈ D := ⟨_,add_allowed r b'.neg,r₂⟩
  rw [zero,zero_mul,zero_mul,add_zero,mul_left_comm 2] at t
  linarith only [csInf_le b this,l,csInf_le b d,(mul_le_mul_iff_right₀ B.pos).mp t]

/-- Each mark can be bought for no extra cost. -/
theorem collapsed (br : R.Brokers) (zero : P.ρ = 0)
    {X : B.Pt} (g : P.Reg X) {h} (p : P.spot 0 X h)
    {W} (v : Permits C W) :
    P.spot W X h := by
  let d i := push (.single i) (W i)
  have s (m : Finset ι) : Permits C (∑ i ∈ m, d i) ∧ P.spot (∑ i ∈ m, d i) X h := by
    induction m using Finset.induction_on with
    | empty => simpa using And.intro (show Permits C (0 : Mark ι) from Valid.zero) p
    | @insert i m e ih =>
      rw [Finset.sum_insert e,add_comm]
      exact ⟨ih.1.add ((v i).push _),free_push br zero g ih.1 _ (v i) ih.2⟩
  rw [← panel_push .straight W]; exact (s _).2
