module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Projection
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.MarkerFee
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Diorama
import OAI.NumberTheory.Langlands.FuelChain
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.FilmQuiet

/-!
# Price at transverse tests
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


section
open Entangle

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  {n : ℕ} {J : Type} [Fintype J]

lemma climb (c : Chart L J) (F : FlagChain L n) (m : c.IsGrade F)
    {x} (h : c.reg x) (e : c.deg x = 0) :
    let g := c.grade F m
    let y := fun j => RankIcc.cut (F.le j) x
    g.reg y ∧ ∀ A ∈ tests J, 0 ≤ g.deg y A := by
  intro g y
  refine ⟨fun j => c.reg_sup (c.reg_inf h (m _)) (m _), ?_⟩
  intro A hA
  have k := F.le_sum_cellD (c.goodRaw hA) m h
  simp only [Chart.d,e,LinearMap.zero_apply] at k
  simp only [g,Chart.grade,Chart.pi,LinearMap.sum_apply]
  exact k

end


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

variable {w : Tree} {J : Type} [Fintype J]

variable {D : Ac.{0}} [Abel D] [Measured D] [Tensor D]
namespace Camera.Harbor
variable {a : Camera U Λ H} {Z : D} (p : a.Harbor Z)

variable [LengthComplete D]
variable [Fintype Λ] [TopologicalSpace Λ] [DiscreteTopology Λ] [MeasurableSpace Λ] [BorelSpace Λ]
open _root_.MeasureTheory Reactor
variable [U.CI] [Axial S] [EnergyTheory.{0}] [LimAPI.{0,0,0}]

variable {c : Col}

lemma price_marker (v : ∀ i, a.venue w c i)
    (m : ∀ i, Print.Ideal (a.spool w i).s c (v i))
    (z : w.channel → ℤ) (d)
    (h : p.exhibit.Mass w c v (a.quota w d z)) :
    p.studio.Bid w c z (p.land w c v) := by
  rw [p.land_record]
  classical
  let x := recs v
  have move (r : Phase M w) i :
      let g := a.high (canvas U r) c i
      g.reg (x i) ∧ ∀ A ∈ tests w.channel, 0 ≤ g.deg (x i) A := by
    obtain ⟨t,e⟩ := a.free_pre (canvas U r) c i (v i) (m i)
    exact climb _ _ (a.qualified _ _ _).reg t e
  have k : p.reg w c (p.gallery w c x) := by
    rw [← p.payroll_reg]
    exact Match.reg (p.crew_all w c) one_interior
      (Eventually.of_forall fun i => (move 1 i).1)
      ⟨0,Eventually.of_forall fun i => (move 1 i).2 _ (interior_subset one_interior)⟩
  refine ⟨k,fun r u e => le_antisymm (p.nonpos _ k (probe_mem _ _)) ?_⟩
  have b : a.Sound (a.array x) := fun i => (note_reg _ r i).mpr (move r i).1
  have f := (p.marker_fee v z d h u e).neg
  rw [neg_zero] at f
  refine (p.cap b k (still U r) (probe_mem 0 u)).ge f (Eventually.of_forall fun i => ?_)
  have l := (move r i).2 _ (probe_mem 0 u)
  rw [split_income] at l
  exact neg_le_iff_add_nonneg.mpr l

def diorama : Diorama M Λ a.X Z := ⟨p.studio,p.ledger,p.grand⟩

lemma ready : p.exhibit.Ready a.τ p.diorama.Free p.diorama.s.Bid where
  ker i := (a.fits i).ker
  dom i := (a.fits i).dom
  ideal w := fun i c K => a.free_pre (broadcast M U w) c i K
  price _ _ := p.price_marker

end Camera.Harbor

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
