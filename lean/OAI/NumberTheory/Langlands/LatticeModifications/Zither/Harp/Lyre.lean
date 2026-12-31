module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Tune
public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Debit
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Banner
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Coin
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab
public import OAI.NumberTheory.Langlands.LatticeModifications.Rise
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face
public import OAI.NumberTheory.Langlands.LatticeModifications.Pigment

/-!
# Static terms for the XP lease

Left slot false, right true.
Units here native terrain: no division by the volume; at rank station
divide the excursion polynomial `xi` by the square of the appointment volume.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Zither

set_option autoImplicit false

open Wall Supply Mandate _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ArithmeticShtukas

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {q : Nat.Primes} {l : S.Scope q}
  (g : Rise l Unit)
  (t : Terrain l (fun _ => g.y ())) (θ : Choreo.Tune l (g.y ()))

/-- Public static geometry and pitches for a Lease, without impulses or approval.
High tier exactly the one for `j` in the KH width claim. -/
structure Harp (g : Rise l Unit) (t : Terrain l (fun _ => g.y ()))
    (θ : Choreo.Tune l (g.y ())) where
  j : ℚ
  a : ℚ
  B : Brocade (g.shape g.base)

variable {g t θ}

namespace Harp

variable (p : Harp g t θ)

abbrev P (_p : Harp g t θ) := θ.site t

abbrev strait := θ.high p.j

/-- Native width vector of the appointment, from the Qty of the pair or either face. -/
def spanQty : PIT.Qty →ₗ[ℚ] (S.clock.Panel → ℝ) :=
  ((p.P.span p.P.F).restrictScalars ℚ).comp (qr.comp p.P.F.pack)

lemma balanced : p.P.s.q.Balanced false := g.neutral () false

def xi (v : S.FanMap) (x : PIT.Qty) (z : ℚ) (Ω : Anchor.Plaque S) : ℝ :=
  Anchor.area Ω *
    (Ribbon.gross p.P.s p.j (p.spanQty x) -
      Ribbon.debit (b := p.balanced) p.B v.mass θ.w p.j (p.spanQty x) z)

/-- Carrier from slot b escrowed image into opposite escrow; plaque in b larger. -/
def cross (v : Bool → S.FanMap) (b : Bool) (_x : PIT.Qty) (z z' : ℚ)
    (Ω : Anchor.Plaque S) : Prop :=
  (∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ (∀ i, γ ≤ θ.w i) ∧
    (p.j : ℝ) ≤ ((z : ℝ) - z') * γ) ∧
  ∀ d ∈ closure (Ω : Set _), (v (!b)).Slides (v b) (if b then d else d⁻¹)

lemma continuous_spanQty : Continuous p.spanQty := by
  change Continuous fun x : PIT.Qty => p.P.span p.P.F (fun i => ↑(x i))
  exact (p.P.span p.P.F).continuous_of_finiteDimensional.comp
    (continuous_pi fun i => Rat.continuous_coe_real.comp (continuous_apply i.1))

lemma spanQty_of_support {G : Face} (h : G ⊆ p.P.F) {x : PIT.Qty}
    (hx : G.supports x) : p.spanQty x = p.P.span G (qr (G.pack x)) := by
  change S.clock.span _ = S.clock.span _
  refine congrArg _ (funext fun j => ?_)
  let f (i : Col) : ℝ := ↑(x i) * S.clock.len (t.colors i) j
  change (∑ i : p.P.F, f i) = ∑ i : G, f i
  refine (Finset.sum_attach p.P.F f).trans (Eq.trans ?_ (Finset.sum_attach G f).symm)
  exact (Finset.sum_subset h (fun i _ a => by simp [f, hx i a])).symm

lemma continuous_gross : Continuous (Ribbon.gross p.P.s p.j) := by
  suffices Continuous (fun x => S.clock.contact θ.w x (↑p.j : ℝ)) from
    this.comp (S.clock.signed (R := ℝ)).continuous_of_finiteDimensional
  unfold ClockData.contact ClockData.contactRed ClockData.ctCoeff ClockData.ctPanel
  exact continuous_const.mul (continuous_finsetSum _ fun _ _ => continuous_const.mul
    (continuous_const.mul (continuous_finsetProd _ fun i _ => (continuous_const.mul
      (((continuous_apply i).pow _).div_const _)).mul continuous_const)))

lemma continuous_xi {X : Type*} [TopologicalSpace X] (v : S.FanMap)
    {x : X → PIT.Qty} {z : X → ℚ} (Ω : Anchor.Plaque S)
    (hx : Continuous x) (hz : Continuous z) :
    Continuous fun a => p.xi v (x a) (z a) Ω := by
  have hc := p.continuous_spanQty.comp hx
  exact continuous_const.mul ((p.continuous_gross.comp hc).sub
    (Ribbon.debit_continuous _ _ _ continuous_const hc (Rat.continuous_coe_real.comp hz)))

lemma price (x : PIT.Qty) :
    (θ.dial p.j).price t x = Ribbon.gross p.P.s p.j (p.spanQty x) := by
  have h : ((θ.dial p.j).patch t x).polar = p.P.polar p.P.F (qr (p.P.F.pack x)) :=
    funext fun i =>
      (Finset.sum_attach p.P.F (fun a => (x a : ℝ) * S.clock.len (t.colors a) i)).symm
  unfold Oasis.Dial.price Link.Patch.volume
  rw [h]
  rfl

lemma span_bleed {G : Face} (h : G ⊆ p.P.F) {x : PIT.Qty}
    (hx : G.supports x) :
    S.clock.span (S.clock.bleed (t.sched.paint G (qr (G.pack x)))) = p.spanQty x := by
  rw [p.spanQty_of_support h hx]
  unfold Schedule.paint
  rw [S.clock.bleed_tint]
  rfl

end Harp
end OAI.NumberTheory.Langlands.LatticeModifications.Zither
