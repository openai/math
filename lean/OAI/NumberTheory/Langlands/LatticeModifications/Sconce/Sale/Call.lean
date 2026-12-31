module
public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Sale.Range
public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Hall.Blaze.Booth
import OAI.NumberTheory.Langlands.LatticeModifications.SplitFacts

/-! # Request early with slack in Crew capacity -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Sale

open FieldSetup Wall Insertion
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p} {h : Hall u l}
  {x : h.Blaze}

open Hall.Blaze Engine Filter _root_.Topology Garland

structure Wide (r : Sale x) (B : ℝ) : Prop where
  big : 1 ≤ B
  more (k) : (1+B⁻¹) * r.y k < x.G.full x.width k
  room : (Fintype.card x.Dock : ℝ) / B ≤ r.ε / 4
  taxes (i) : 0 < r.tax i → r.tax i ∈ Set.Icc B⁻¹ B

variable {r : Sale x}

lemma Pre.wide (hr : r.Pre) : ∀ᶠ B in atTop, r.Wide B := by
  have room := (tendsto_const_nhds (x := (Fintype.card x.Dock : ℝ))).div_atTop
    (tendsto_id (α := ℝ))
  have more (k) : ∀ᶠ B in atTop, (1+B⁻¹) * r.y k < x.G.full x.width k :=
    (((tendsto_const_nhds.add tendsto_inv_atTop_zero).mul_const
      (r.y k)).eventually (gt_mem_nhds (by simpa using (hr.wage k).2)))
  have tx (i) : ∀ᶠ B in atTop, 0 < r.tax i → r.tax i ∈ Set.Icc B⁻¹ B :=
    eventually_all.mpr fun ht =>
      (tendsto_inv_atTop_zero.eventually (ge_mem_nhds ht)).and (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop 1, eventually_all.mpr more,
    room.eventually (ge_mem_nhds (show 0 < r.ε / 4 by have := hr.gap; positivity)),
    eventually_all.mpr tx] with _ a b c d
  exact ⟨a,b,c,d⟩

lemma Ready.calls {c} (hr : r.Ready c)
    {v : PieSeason} (w : r.Wide v.B)
    (k : r.a.knot) (d : x.Dock) :
    ∀ᶠ i in u.U.f, Request v r.L (sign d i) (r.orders k d) Empty 0 := by
  have fast : Tendsto (micro d) u.U.f (comap Micro.M atTop) :=
    tendsto_comap_iff.mpr (big d)
  have plenty (j : x.G.Socket) : ∀ᶠ i in u.U.f,
      (1+v.B⁻¹) * (wing d j * r.y j) ≤ capacity S.clock (sign d i) j.1 := by
    by_cases e : j.1 = d
    · subst d
      filter_upwards [(tendsto_capacity j.1).eventually (le_mem_nhds (w.more j))]
        with i hi
      simpa [wing] using hi
    · simp only [wing, e, ↓reduceIte, zero_mul,mul_zero]
      exact .of_forall fun i => (booth d).capacity_nn ..
  filter_upwards [fast.eventually (booth d).few, eventually_all.mpr plenty]
    with i few cap
  have sum : ∑ _ : k.paid, r.a.c.σ ≤ 1 := by simpa using Baste.dose hr.sound k
  refine ⟨few h.r.x, fun j => ⟨⟨hr.sound.small.sigma.le,w.taxes _ (hr.tax_pos _)⟩,
    hr.wages,wing_bounds d⟩, sum.trans w.big, fun j => ?_,
    by simpa using zero_le_one.trans w.big, by rintro ⟨e⟩; cases e⟩

  refine le_trans ?_ (cap j)
  simp only [orders,send,Order.use,Pi.mul_apply,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    (mul_nonneg (wing_bounds ..).1 (hr.wage j).1.le) sum)
    (add_nonneg zero_le_one (inv_nonneg.mpr (zero_le_one.trans w.big)))

end OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Sale
