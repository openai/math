module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sprit.Log
public import OAI.NumberTheory.Langlands.LatticeModifications.WallSpan
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import OAI.NumberTheory.Langlands.LatticeModifications.Vol.Formula
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Rigging a sail; direction quotient specification
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sprit

open AG Space _root_.CategoryTheory GD DirSpace

section
variable {R : Roster} {S : Shape R} {l : ℕ}

open Shape

variable {A : R.Alg}

abbrev step (i : S.Panel) := (S.profile i.1).step i.2

abbrev FinPanel (i : S.Panel) := Fin ((S.profile i.1).size i.2)

/-- At active factor, source change of coordinates (zeroth Witt digit). -/
def mast (h : (1 : ℕ∞) ≤ l) (i : S.Panel) (a : S.Actor l A) :
    Matrix (FinPanel i) (FinPanel i) A :=
  .of fun r c => core.proj R.p A
    (JetRing.coeff ((((a i.1).1 i.2).1 (step i).factor).val r c)
      0 (zero_lt_one.trans_le h))

/-- Action matrix for Hom(high,low). -/
def vane (h : (1 : ℕ∞) ≤ l) (i : S.Panel) (a : S.Actor l A) :
    Matrix (S.Seat i) (S.Seat i) A :=
  .of fun r c =>
    mast h i a⁻¹ c.1 r.1 *
    mast h i a r.2 c.2

/-- High-level action on the quotient lines accounting for direction component
of the fee. -/
structure Rigging (W : Wind S) (h : (1 : ℕ∞) ≤ l) where
  line (i : S.Panel) :
    Eiger.Thread (W.high h).gd ((S.sailLine i).pull prod.snd)
  lower (i : S.Panel) {A} (a : (S.gd l).arr A) (r c : FinPanel i) :
    (step i).High (step i).factor r → ¬ (step i).High (step i).factor c →
      mast h i a.actor r c = 0
  square (i : S.Panel) {A} {x y} {a} (e : (W.high h).gd.Edge (A := A) a x y) (z) :
    (S.sailQ i).app y.2 ((vane h i (((W.high h).map).arr.app a).actor).mulVec z) =
    (line i).act e ((S.sailQ i).app x.2 z)
  fee (p g : S.Panel → ℝ) :
    W.fee h p g =
      linePull (W.high h).map (linePull (S.forgetMap h) (S.widthPrice p)) +
      ∑ i, g i • EPicR.cls (line i).line

variable (h : (1 : ℕ∞) ≤ l) (i : S.Panel) (a : (S.gd l).arr A)

private lemma mast_eq :
    mast h i a.actor = (S.activePane i).src.mat ((S.forgetMap h).arr.app a) := by
  apply Matrix.ext
  intro r c
  let x := ((((a.actor i.1).1 i.2).1 (step i).factor).val r c)
  change _ = core.proj R.p A (JetRing.residue zero_lt_one (JetRing.lower h x))
  rw [JetRing.residue_eq, JetRing.coeff_lower]
  rfl

private lemma vane_eq :
    vane h i a.actor = (S.cotangent i).mat ((S.forgetMap h).arr.app a) := by
  apply Matrix.ext
  intro r c
  rw [vane, Matrix.of_apply, S.cotangent_mat, mast_eq]
  rw [show a.actor⁻¹ = ((S.gd l).inv.app a).actor from rfl, mast_eq]
  refine congrArg (· * _) ?_
  exact congrArg
    (fun b => R.redMat (step i).factor ((S.srcLead i.1 i.2).act b) c.1 r.1)
    (map_inv (Actor.lower h) a.actor)

theorem rig (W : Wind S) (h : (1 : ℕ∞) ≤ l) : Nonempty (Rigging W h) := by
  let l₁ := fun i => (eO1 S.shoots i).pull W.agrees.map
  let l₂ := fun i => (l₁ i).pull (W.act.equivariant_whisker (S.forgetMap h)).map
  refine ⟨⟨fun i => Fan.Skysail.takeThread (l₂ i), ?_, ?_, ?_⟩⟩
  · intro i A a r c hr hc
    rw [mast_eq]
    exact (S.activePane i).src_zero _ _ hr _ hc
  · intro i A x y a e z
    rw [vane_eq]
    rfl
  intro p g
  unfold Wind.fee Wind.axes Action.lineWhisker
  simp only [map_sum, map_smul]
  refine congrArg (_ + ·) <| Finset.sum_congr rfl fun i _ => ?_
  congr 1
  change EPicR.pull _ (EPicR.pull _ _) = _
  rw [EPicR.pull_cls, EPicR.pull_cls]; rfl

end

/-! ## Applying the rig to the contact forecast -/

open MeasureTheory Filter

structure Scanner (B : Ground) (Leg : Type) where
  arr : Arrangement B.n B.E Leg
  neutral : Neutral B.σ arr.profile.word

abbrev roster (B : Ground) : Roster where
  toGround := B
  I := Unit

namespace Scanner

variable {B : Ground} {Leg : Type} (a : Scanner B Leg)

abbrev shape : Shape (roster B) := ⟨fun _ => a.arr.profile, fun _ => a.neutral⟩

abbrev clock := a.arr.clock

/-- Use names in the scanner (leg names and auxiliary indices). -/
def name : a.shape.Panel ≃ a.clock.Panel where
  toFun i := a.arr.panelEquiv i.2
  invFun i := ⟨(), a.arr.panelEquiv.symm i⟩
  left_inv := by rintro ⟨⟨⟩,i⟩; simp
  right_inv := by intro i; simp

/-- Panel widths corresponding to jump weights `x`. -/
def width (x : a.clock.Jump → ℝ) (i : a.shape.Panel) : ℝ :=
  a.arr.wallWidth x i.2

variable [Fintype Leg]

/-- Comparing shape, name labels, and slot price. -/
structure Chart : Prop where
  rank : a.shape.RankOne
  dims (i : a.shape.Panel) : a.clock.dim (a.name i) = a.shape.panelDim i
  jump (x : a.clock.Jump → ℝ) :
    a.shape.widthPrice (a.width x) =
      a.shape.slotPrice () (a.arr.wallWidth x)
  bare (x : a.clock.Jump → ℝ) :
    a.shape.volume (a.width x) = a.clock.volume (a.clock.span x)

theorem chart : a.Chart := by
  have dim (i : a.shape.Panel) : a.clock.dim (a.name i) = a.shape.panelDim i :=
    (a.arr.panelDim_eq i.2).symm
  refine ⟨?_, dim, ?_, ?_⟩
  · intro _ s hs
    change s ∈ a.arr.order.map a.arr.step at hs
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
    exact a.arr.rank_one i
  · intro x
    change (∑ i : Unit, a.shape.slotPrice i (a.arr.wallWidth x)) = _
    simp
  · intro x
    unfold Shape.volume ClockData.volume
    refine Fintype.prod_equiv a.name _ _ fun i => ?_
    rw [dim]
    rfl

variable [ChowBM B.k] [Biv (Space B.k)] [Orientation B.k] [ChartChow B.k] [Good (pt B.k)]

/-- Degree interpretation of forecast, including identification of
polarization input via the slot price. Integrating in shape coordinates. -/
structure Flight : Prop extends a.Chart where
  voyage : Voyage a.shape
  continuity (v : a.clock.Panel → ℝ) (x : a.clock.Jump → ℝ) :
    Continuous (a.clock.contact v (a.clock.signed (a.clock.span x)))
  measured :
    ∀ᶠ l : ℕ in atTop, ∃ h : (1 : ℕ∞) ≤ l, ∀ W : Wind a.shape,
      Nonempty (Rigging W h) ∧
      ∀ {v : a.clock.Panel → ℝ}, (∀ i, 0 < v i) → ∀ (x : a.clock.Jump → ℝ) {j}, 0 ≤ j →
        IntegrableOn (W.rate h (a.width x)) (Vol.region (v ∘ a.name) j) ∧
        a.clock.contact v (a.clock.signed (a.clock.span x)) j =
          ∫ g in Vol.region (v ∘ a.name) j, W.rate h (a.width x) g

theorem flight [LogAPI (roster B)] (hp : ∀ i, 0 < a.clock.dim i) :
    a.Flight := by
  have dim := a.chart.dims
  have voyage : Voyage a.shape :=
    LogAPI.voyage _ a.chart.rank fun i => dim i ▸ hp _
  refine ⟨a.chart, voyage, ?_, ?_⟩
  · intro v x
    unfold ClockData.contact ClockData.contactRed
    fun_prop
  · obtain ⟨r, measure, ev⟩ := voyage.often
    filter_upwards [ev] with l hl
    obtain ⟨h, wh⟩ := hl
    refine ⟨h, fun W => ⟨rig W h, fun {v} hv x {j} hj => ?_⟩⟩
    have signed : a.shape.signed (a.width x) =
        (a.clock.signed (a.clock.span x)) ∘ a.name := by
      funext i
      rcases i with ⟨_,i|i⟩ <;> rfl
    rw [(wh W).2.2.2]
    refine ⟨(measure.1 _).continuousOn.integrableOn_compact
      (Vol.isCompact_region (fun i => hv (a.name i)) _), ?_⟩
    rw [measure.2 a.clock a.name.symm (fun i => by rw [← dim, Equiv.apply_symm_apply])
      (a.width x) (v := v ∘ a.name) (fun _ => hv _) hj, signed]
    simp [Function.comp_assoc]

end Scanner

/-! ## Horizontal volume calibration (bare payload) -/

variable {R : Roster}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChartChow R.k] [Good (pt R.k)]

open Payload

/-- Raw degree with horizontal width price. Includes data for traversal applicability. -/
def Bare (S : Shape R) : Prop :=
  (bare R.k).Valid ∧
    ∀ᶠ l : ℕ in atTop, ∃ h : (1 : ℕ∞) ≤ l,
      (bare.here S l).Valid ∧
      (bare.here S l).gd.Tiled ∧
      (bare.here S l).gd.TileBase ∧
      ∀ w, (bare.here S l).nominal
        (linePull (S.forgetMap h) (S.widthPrice w)) = S.volume w

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sprit
