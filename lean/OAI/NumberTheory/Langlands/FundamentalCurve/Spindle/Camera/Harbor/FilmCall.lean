module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.FilmQuiet
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stability.Price
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Rim

/-!
# Localization by positive intersection charges
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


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
open scoped NNReal
namespace Camera.Harbor
variable {a : Camera U Λ H} {Z : D} (p : a.Harbor Z)
variable [U.CI] [LengthComplete D] [Axial S] [EnergyTheory.{0}] [LimAPI.{0,0,0}]

def jaw {L : Type} (x y : L) (m : ℝ≥0) : CutTilt L := [(m,x),(m,y)]

variable {c : Col} (t : Angle M U w) {A : Test w.channel}

def ticket (A : Test w.channel) (K L : Studio.cut Z w c) (m : ℝ≥0) (z : ℝ) :=
  Office.call ⟨(p.film t c).reg,(p.film t c).d A⟩ (jaw K L m) (z+m)

lemma ticket_limit (h : A ∈ tests w.channel)
    {x y : a.cord w c} (hx : p.reg w c (p.q x)) (hy : p.reg w c (p.q y)) (m z) :
    Tendsto (fun i => ((a.drum w c i).price (a.aim t.beam A i)).call
      (jaw (x i) (y i) m) (z+m)) U.f
        (𝓝 (p.ticket t A (p.q x) (p.q y) m z)) := by
  have g : (jaw x y m).Uses (fun u => (p.film t c).reg (p.q u)) := by
    simp [jaw,p.common,hx,hy]
  simpa only [one_mul] using! (p.all t c).charge _ h _ g (z+m)

open Var.Stability
private def paying (h : A ∈ tests w.channel) : Price (Studio.cut Z w c) where
  R := (p.film t c).reg
  d := (p.film t c).d A
  bot := (p.film t c).reg_bot
  top := (p.film t c).reg_top
  inf := (p.film t c).reg_inf
  sup := (p.film t c).reg_sup
  semistable k := p.nonpos t (p.tilt_reg k _) h
  origin := by simp [Chart.d,Chart.deg_bot]
  total := by simp [Chart.d,p.top]
  supermod := (p.film t c).supermod _ h
  usc := rim (fun _ => zero_le_one) (p.all t c) h

variable {K L T : Studio.cut Z w c} {z u : ℝ}

lemma ticket_anchor (h : A ∈ tests w.channel)
    (hk : p.reg w c K) (hl : p.reg w c L) (kl : K ≤ L)
    (hu : ∀ B ∈ Set.Icc K L, p.reg w c B → (p.film t c).deg B A - z * rk B ≤ u)
    {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℝ≥0, p.ticket t A K L m z ≤ u + m * rk K + ε := by
  apply (p.paying t h).anchor [] z (p.tilt_reg hk t) (p.tilt_reg hl t) kl _ he
  intro B k l r
  simpa [Price.q] using! hu B ⟨l,r⟩ (p.tilt_reg k _)

lemma ticket_dom (h : A ∈ tests w.channel)
    (hr : T ∈ Set.Icc K L) (ht : p.reg w c T) (m : ℝ≥0) (z : ℝ) :
    (p.film t c).deg T A - z * rk T + m * rk K ≤ p.ticket t A K L m z := by
  have h' := (p.paying t h).dom (Price.pin [] m K L) (z+m) (p.tilt_reg ht t)
  rw [Price.q_pin] at h'
  simpa [Price.q, gap,hr.1,hr.2] using! h'

end Camera.Harbor

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
