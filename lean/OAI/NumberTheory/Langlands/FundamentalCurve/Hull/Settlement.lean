module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Bazaar
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Landing

/-!
# Settlement turns a post incidence with market into a landing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull

open Entangle Reactor ED MeasureTheory
open scoped Ac Matrix.Norms.Elementwise

variable {Ω : Type} [MeasurableSpace Ω]

def cash (g : Ω → Mat3) (v : Ω → ℝ) (p : Ω → Prices) (t : Stamp) (w : Ω) : Pay :=
  dividend (g w) (v w) ((p w).width t)

def payout (μ : Measure Ω) (g : Ω → Mat3) (v : Ω → ℝ) (p : Ω → Prices)
    (t : Stamp) (u : Test₂) : ℝ :=
  ∫ w, (p w).count t * cash g v p t w u ∂μ

/-- The arithmetic of offers. -/
structure Settlement (σ : Bool) (μ : Measure Ω) (g : Ω → Mat3) (v : Ω → ℝ)
    (p : Ω → Prices) (ν : Measure Ω) (pay : Ω → Pay) : Prop where
  pos (j) : payout μ g v p (.pos j) (plus σ j) = 0
  neg (k) : payout μ g v p (.neg k) (minus σ k) = 0
  weight (f : Ω → ℝ) : ∫ w, ((p w).count .middle : ℝ) * f w ∂μ = ∫ w, f w ∂ν
  income : cash g v p .middle = pay

variable {Z : Type} [CompleteLattice Z] [Ranked Z] {b : Chart Z (Fin 2)}

/-- Global offer as an income law in a column chart. -/
abbrev Paid (μ : Measure Ω) (g : Ω → Mat3) (v : Ω → ℝ) (p : Ω → Prices)
    (b : Chart Z (Fin 2)) (t : Stamp) (K H : Z) : Prop :=
  Returns μ (fun w ↦ (p w).count t) (cash g v p t) b K H

variable {σ : Bool} {μ ν : Measure Ω} {g : Ω → Mat3} {v : Ω → ℝ}
    {p : Ω → Prices} {pay : Ω → Pay} {t : Stamp} {K H P : Z}

lemma Paid.bottom (hp : Paid μ g v p b t ⊥ P) (u) :
    b.d u P = payout μ g v p t u := by
  simpa [payout, Chart.d, b.deg_bot] using hp.value u

lemma Paid.parallel (hp : Paid μ g v p b t ⊥ P)
    (hk : Paid μ g v p b t K H) (u) :
    b.d u H = b.d u P + b.d u K := by
  rw [← sub_eq_iff_eq_add, hk.value, hp.bottom]
  rfl

lemma Paid.rank [CutOK Z] (hp : Paid μ g v p b t ⊥ P)
    (hk : Paid μ g v p b t K H) :
    rk H = rk P + rk K := by
  rw [← sub_eq_iff_eq_add, hk.mass, ← hp.mass, rk_bot, sub_zero]

namespace Settlement

variable (s : Settlement σ μ g v p ν pay) (hp : Paid μ g v p b .middle K H)
include s

lemma total :
    ∫ w, ((p w).count .middle : ℝ) ∂μ = ν.real Set.univ := by
  simpa [integral_const] using s.weight (fun _ ↦ 1)

include hp

lemma rank : rk H - rk K = ν.real Set.univ :=
  hp.mass.trans s.total

lemma value (u) : b.d u H - b.d u K = ∫ w, pay w u ∂ν := by
  rw [hp.value, s.income]
  exact s.weight (fun w ↦ pay w u)

lemma calls : Income ν pay b hp.le := by
  intro u hu r
  rw [hp.call u hu, s.income]
  exact s.weight (fun w ↦ max (pay w u - r) 0)

end Settlement

lemma Settlement.landed [CutOK Z] (s : Settlement σ μ g v p ν pay)
    {a : Incidence Z} (hb : Bazaar a (Paid μ g v p b)) :
    Landed σ ν pay b a where
  disjoint := hb.disjoint
  regP j := (hb.pos j).regH
  regJ k := (hb.neg k).regH
  costP j := le_of_eq ((Paid.bottom (hb.pos j) _).trans (s.pos j))
  costJ k := le_of_eq ((Paid.bottom (hb.neg k) _).trans (s.neg k))
  edge {j k} e := by
    obtain ⟨Y, r, t, right, jt, y, kp, jy⟩ := hb.cross e
    refine ⟨Y, ?landing, fun _ _ ↦ s.calls jy⟩
    case landing =>
      have d := Paid.parallel (hb.pos j) jt
      exact {
        le := jy.le
        leR := inf_eq_left.mp r
        regY := jy.regH
        regT := jt.regH
        leT := inf_eq_left.mp t
        right := right
        rkT := Paid.rank (hb.pos j) jt
        rkY := by linarith [s.rank jy]
        ker := by linarith [s.rank kp]
        sup_deg := Paid.parallel (hb.pos j) y
        crossing := d
        strict u := by linarith [s.value jy u, s.value kp u, d u]
        total u := by linarith [s.value jy u] }

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull
