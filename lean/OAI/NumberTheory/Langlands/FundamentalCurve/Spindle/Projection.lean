module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.Payroll
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Grand
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Witness

/-!
# Projecting to broadcast tests and Grand
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


section narrow

open Entangle
variable {L : Type} [CompleteLattice L]
variable {J K : Type} [Fintype J] [Fintype K]

def narrow (f : J → K) (c : Chart L J) : Chart L K where
  reg := c.reg
  reg_bot := c.reg_bot
  reg_top := c.reg_top
  reg_inf := c.reg_inf
  reg_sup := c.reg_sup
  deg x := (c.deg x).comp (cutback f)
  deg_bot := by ext; simp [c.deg_bot]
  deg_sym h _ := c.deg_sym h _
  bounded _ h := c.bounded _ (cutback_pos _ h)
  supermod _ h := c.supermod _ (cutback_pos _ h)

lemma chart_eq {c d : Chart L J} (e : c.reg = d.reg)
    (h : ∀ u A, c.deg u A = d.deg u A) : c = d := by
  have : c.deg = d.deg := funext fun u => LinearMap.ext (h u)
  cases c; cases d; congr

variable [Ranked L] {I : Type} {U : UFrame I} {R : I → Type}
  [∀ i, CompleteLattice (R i)] [∀ i, Ranked (R i)]
  {s : I → ℝ} {q : RankLimit U R s L}
  {c : ∀ i, Chart (R i) J} {d : Chart L J}

lemma testimony (f : J → K) (h : WitnessPost q c d) :
    WitnessPost q (fun i => narrow f (c i)) (narrow f d) where
  upper _ hx := h.upper _ (cutback_pos _ hx)
  intervalRec hx hy m := by
    obtain ⟨a,b,x,y,g,k,z,v⟩ := h.intervalRec hx hy m
    exact ⟨a,b,x,y,⟨g.regular,g.reg,fun _ => g.tendsto _⟩,
      ⟨k.regular,k.reg,fun _ => k.tendsto _⟩,z,fun _ hA => v _ (cutback_pos _ hA)⟩

end narrow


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

open Hull

variable (w)

def grand : Grand (fun i => w.eval (a.X i)) (w.eval Z) where
  pre i c := a.primary w c i
  post c := narrow Prod.snd (p.payroll w c)
  land := p.land w

lemma witness (c) :
    WitnessPost (p.gallery w c) (a.high (broadcast M U w) c) ((p.grand w).post c) := by
  have e : a.high (broadcast M U w) c =
      fun i => narrow Prod.snd (a.high (crew M U w) c i) := by
    funext i
    exact chart_eq rfl (fun u A => (a.high_format (w := w) 1 Prod.snd c i u A).symm)
  rw [e]
  exact testimony _ (WitnessPost.ofLimAll (p.crew_all w c))

lemma shows : (p.grand w).Shows U M.a⁻¹ (p.ledger.cost M.a⁻¹ w) := by
  have e : p.ledger.cost M.a⁻¹ w = a.cost w := by
    funext σ
    rw [Ledger.cost,p.publicity]
  rw [e]
  intro l r σ
  exact ⟨_,a.chain w r,fun i => (a.primary_ok w r i).reg, M.kappa,rfl,
    a.budget w l r σ, p.gallery w r,p.witness w r,fun u => (p.land_record u).symm⟩

lemma salaried (c) : p.ledger.Salaried p.studio w c ((p.grand w).post c) where
  common := p.payroll_reg
  wage hk := by
    obtain ⟨x,rfl,h⟩ := p.matinee hk
    refine ⟨(audience x).toMeasure, fun _ ht => p.share _ ht,fun Y => ?_⟩
    simp_rw [← LeafBox.repeat_test]
    exact p.salary _ h (Ledger.repeatTest w Y)

end Camera.Harbor

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
