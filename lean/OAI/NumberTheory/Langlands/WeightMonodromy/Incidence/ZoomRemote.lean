module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Probe
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Climate
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Auxiliary probes for fine low vertices

As in `Probe`. All we need for higher mesh counts
is a larger horizon, so this just adapts the very end of that file.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Restr Real Finset

section

variable {V A G L : Type} [Fintype V] [Fintype A]
variable {C : Ac} [Abel C] [Measured C]

def Remote (D : Diagram C V A G) (W : World V A G) (lab : G → L)
    (P : Route V L) (anchor : V) (d : ℝ) : Prop :=
  ∃ Z ≥ P.R ^ 2, P.R * d ≤ Z ∧
    ∃ active, Stage D W lab (P.far Z active) anchor ∧
      Weather (P.far Z active) (fun _ => True)

variable {ι : Type} [Fintype ι]
variable {D : Diagram C V A G} {W : World V A G} {lab : G → L}
variable {P : Route V L} {anchor : V} {Reg : Finset L → Prop} {d : ℝ}

theorem Platform.probes_remote [Finite L] [Finite G] [Nonempty G]
    (h : Platform D W lab P anchor Reg)
    (r : Remote D W lab P anchor d)
    {x a} (hx : width x = P.H) (ha : W.degree a = P.d)
    {Q : Meshed L ι} (l : P.Soft Q.toSide) (m : Q.Good)
    (q : Q.Quality (P.R * d) P.η) :
    ∃ (t : V → ℝ) (b : Q.Vert → V → ℝ),
      Affordable W P.R t ∧ (∀ z, 0 ≤ b z) ∧ (∀ z, b z ≤ t) ∧
      (∀ z, Q.breadth (Q.lowOrd P.d) z * W.dot (b z) ≤ Q.lowMass P.vol z) ∧
      P.vol - P.price ≤
        rk (univ.sup fun z => vertex D W x a lab (Q.lowOrd P.d) Q (b z) z) := by
  let := Fintype.ofFinite L
  obtain ⟨Z, hz, hd, active, g, w⟩ := r
  obtain ⟨S, p, hS, hp⟩ := Scale.launch h.toValid l hz h.anchor_min h.anchor_max
  have high : (P.far Z active).High S :=
    ⟨p.good, p.lo.ge, show S.I.hi ≤ Z by linarith only [p.ten, p.one, p.hi], p.fit⟩
  have hc : (Nat.card ι : ℝ) ≤ exp (100 * Z) :=
    q.count.trans (exp_le_exp.mpr (by gcongr))
  obtain ⟨B, d, cut⟩ := g.high_board hc p.good high.lo high.hi Q
  have e : Explore D W lab (P.far Z active) anchor x a Q (B.high S) P.trim :=
    { scene := ⟨g, hx, ha, high, d.neat⟩
      mesh := m
      lowFine := q.fine.mono (h.η_le.trans (by
        growth unfold [Scale.trim] [h.one, h.τ_pos]))
      highFine := d.resolution.mono (g.η_le.trans p.lower)
      labels := hS
      period := hp
      cut := cut
      lower := p.lower
      upper := h.trim_le
      weather := w
      away := p.away
      close := p.close
      errLow := p.errLow
      errHigh := p.errHigh
      strong := p.strong
      step := p.step }
  exact ⟨e.probe Q.I, fun z => e.probe (Q.seg z),
    ⟨e.nonneg _, (e.cost l.pos le_rfl).trans p.cost⟩, fun _ => e.nonneg _,
    fun z => e.mono (m.seg_le z), e.cap, (sub_le_sub_left p.price _).trans e.lower_bound⟩

end

variable {K : GField} {bad : Finset Nat.Primes} {s : Scale}

def Scale.distant (s : Scale) (Z : ℝ) : Scale :=
  { s with R := Z, τ := exp (-Z / 4) }

lemma Scale.Valid.distant (h : s.Valid) {Z} (hr : s.R ≤ Z) :
    (s.distant Z).Valid := by
  have hb := exp_le_exp.mpr hr
  have ha := exp_le_exp.mpr (neg_le_neg hr)
  have hz := h.large.trans hr
  have hτ : exp (-Z / 4) * Z ^ 5 ≤ 1 := by growth [hz]
  exact ⟨hz, exp_le_exp.mpr (show -Z ≤ -Z / 4 by linarith only [hz]), hτ,
    ha.trans h.H_min, h.H_max.trans hb, ha.trans h.d_min, h.d_max.trans hb⟩


/-- The same anchor works at the larger lookahead:
it was already excluded below the old horizon. -/
theorem Platform.remote [PNT.SharpChebotarev]
    {C : Ac} [Abel C] [Measured C]
    {r : Request K K} {D : Diagram C r.V r.A K.G} {anchor Reg}
    (h : Platform D r.world id (route r bad s id) anchor Reg)
    {d Z : ℝ} (hz : s.R ≤ Z) (hsq : s.R ^ 2 ≤ Z)
    (hd : s.R * d ≤ Z) (hk : (K.d : ℝ) ≤ Z)
    (hl : log (NumberField.rootDiscr K) ≤ Z)
    {b} (hr : Ready PNT.chebC b r bad (s.distant Z))
    (hb : D.Bounded r.world (r.budget b)) :
    Remote D r.world id (route r bad s id) anchor d := by
  have p := hr.platform h.diagram hb le_rfl hl
  rw [GField.res_refl] at p
  obtain ⟨_, p⟩ := p
  have eqReg : RegularSet K (s.distant Z).R = fun _ => True := by
    funext S
    apply eq_true
    refine ⟨K, le_rfl, hk, ?_⟩
    rw [GField.res_refl]
    exact fun g g' (e : g = g') => e ▸ Iff.rfl
  rw [eqReg] at p
  refine ⟨Z, hsq, hd, _, ?_, p.weather⟩
  exact { p.stage with
    anchor_ord := h.anchor_ord
    anchor_excluded := fun g => h.anchor_excluded ⟨g.1, h.anchor_max.trans
      (le_mul_of_one_le_left h.R_pos.le (by norm_num))⟩
    anchor_min := h.anchor_min
    anchor_max := h.anchor_max.trans hz }

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
