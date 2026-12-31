module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Threshold.Answer
public import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-!
# Threshold cost, category statement
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Threshold
open MeasureTheory Set Filter _root_.Topology Meter WireSys
open scoped Ac

open ArithmeticIntersections Arith

variable {C D : Ac.{0}}
  [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
  [Tensor D] [Abel D] [Measured D] [TensorMeasured D]

private def inclusion (f : TFun C D)
    (hf : f.Exact) (h : ∀ Z, len D (f Z) = len C Z) :
    (ofCategory C).EmbOver f (ofCategory D) where
  app := f.sub
  app_top := f.sub_top
  app_bot := f.sub_bot
  app_sup := hf.sub_sup
  app_inf := hf.sub_inf
  app_map := hf.sub_push
  app_pre := hf.sub_pull
  app_cyl Y X p := by
    have h := f.sub_tensor hf.rightExact p (⊤ : Sb Y)
    rw [AF.sub_top, Sb.tensor_top, Sb.tensor_top] at h
    exact h
  rk_app p := ((len D).rk_monic (hf.map_monic p.incl_monic)).trans (h _)

variable {R : Arith} [R.NeutralTensor] [R.Coherent]
  {X Y : C} {G : Type*} [MeasurableSpace G]

/-- `fc:C:threshold-cost` including extension case.
g realizes C in ambient; f goes to an extension D.
The generic-category case takes g and f both identity.
The scalar-system case uses attainment (Y a neutral wire).

The tagging hypothesis uses subobjects of images under f; tags land
in f(X⊗Y) using f's tensor identification. -/
theorem category (price : R.Pricing)
    (g : TFun C R.G) (hg : g.Exact) (hl : ∀ Z, len R.G (g Z) = len C Z)
    (f : TFun C D) (hf : f.Exact) (hk : ∀ Z, len D (f Z) = len C Z)
    (ha : (ofCategory C).Attained ∨ ∀ Z, ∀ x : Sb (f Z), ∃ y, f.sub y = x)
    (pos : 0 < len C Y)
    (u : Meter (Sb (f X)) G)
    (x : G → Sb (f Y)) (hm : Measurable fun z ↦ rk (x z))
    (t : Sb (X ⊗ₒ Y)) (ht : u.IsTag (f.wireSys.pair X Y) x (f.sub t))
    (N M : R.N) (q : Sq (R.ofN N).gen (g X)) (e : IsoA (g Y) (R.ofN M).gen) :
    let lift := (q.tensor (.refl _)).pull ((g X ◁ₐ e.hom).push
      ((g.mul X Y).inv.push (g.sub t)))
    ∃ v : ℝ → Sb X,
      (∀ b, f.sub (v b) = u.cell {z | b < rk (x z) / len C Y}) ∧
      let w b := cost (Z := N) (q.pull (g.sub (v b)))
      Measurable w ∧ (∫⁻ b in Icc (0:ℝ) 1, w b)
        ≤ cost (Z := N ⊗ₒ M) lift / ENNReal.ofReal (len C Y) := by

  intro lift
  let i : (ofCategory C).Emb f.wireSys := (inclusion f hf hk).toEmb
  have hc : i.range.AttainClosed := by
    rcases ha with ha | ha
    · exact i.attainClosed_range
    · intro Z y _
      exact ha _ _
  rw [← mass_ofCategory] at pos ⊢
  let r : Round i (X := X) u Y := ⟨t, pos, x, hm, ht⟩
  exact ⟨r.cell hc, r.recover_cell hc, measurable_cost (inclusion g hg hl) q price r hc,
    threshold_cost (inclusion g hg hl) q price r hc ⟨M, e⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Threshold
