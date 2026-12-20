module

public import OAI.NumberTheory.RankCircuits.Freeze.Facet
public import OAI.NumberTheory.RankCircuits.Freeze.Quartz
public import OAI.NumberTheory.RankCircuits.Freeze.TiltCut

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square Arena Harp St
open scoped Surf

variable {E : Env}
variable {g : Scale} {A : Arena g} {V : A.Obj}

namespace Reef

variable {n : Type} [Fintype n] [DecidableEq n]

/-- All cheap probes in a direction are affordable. -/
def Priced (R : Reef E V) (r : g.R) (Y : Panel n → V.Pt) (x : n → ℝ) (a : SensorDial E) :=
  ∀ t, Blue t → BelowPrice Y x (R.loss r (query a t))

variable [A.BoxCompact]

/-- Two-axis tilt plane. r multiplies leakage (not d₁). -/
structure Diamond (R : Reef E V) (r : g.R) (Y : Panel n → V.Pt)
    (x e : n → ℝ) (a b : SensorDial E) : Prop where
  rate : 0 ≤ r
  nonzero : x ≠ 0
  unit : e ⬝ᵥ e = 1
  ortho : x ⬝ᵥ e = 0
  mirror : Mirror Y
  calm (P) : ∃ δ, R.Calm (Y P) δ ∧ r*δ ≺ 1
  target : R.Priced r Y x a
  beam (q : ℕ) : 0 < q → R.Priced r Y ((q:ℝ) • e) (std q • b)
  tilt (p q : ℕ) : 0 < p → 0 < q →
    R.Priced r Y ((q:ℝ) • e - (p:ℝ) • x) (std q • b - std p • a)
  pulse (q : ℕ) : 0 < q → ∃ t, Blue t ∧
    Mine.Burst (Y 0) (q^2) (R.loss r (query (std q • b) t))

variable {R : Reef E V} {r : g.R} {Y : Panel n → V.Pt}
    {x e : n → ℝ} {a b : SensorDial E}

private theorem slope (h : R.Diamond r Y x e a b) {t} (ht : Blue t)
    (P : Panel n) {z S : ℝ} (hz : 0 < z) (hzp : z ≤ P.price x)
    (s : (g.ofReal (Real.exp 3 / z) • R.loss r (query a t)).envelope.D (Y P)
      ≤ₐ[2] g.ofReal S)
    (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (hs : (q:ℝ)^2 < p^2*z) :
    (q:ℝ)^2 * (5/2) ≤ (p^2+1)*z*S + Real.exp 3 * (2 * (z+1)) := by
  obtain ⟨Q,i,j,k⟩ := Mine.facet h.nonzero h.unit h.ortho
    (by exact_mod_cast hp) hs (residue_pos (tiltDeg p))
  obtain ⟨δ,calm,hδ⟩ := h.calm Q
  obtain ⟨u,hu,w⟩ := h.pulse q hq
  obtain ⟨v,hc⟩ := tilt_cut p a (std q • b - std p • a) t u
  have e' : std p • a + (std q • b - std p • a) = std q • b := by
    standardize; abel
  rw [e'] at hc
  have td : (tiltDeg p:ℝ) = p^2+1 := by unfold tiltDeg; push_cast; rfl
  rw [← td]
  have cheap (s) := (h.tilt p q hp hq _ (basic_blue _ s) Q).trans
    (.of_le ((cast_le ..).mpr k))
  refine R.cut_std h.rate (query_buoy _ ht) (query_buoy _ (basic_blue ..))
    (query_buoy _ (basic_blue ..)) (query_buoy _ (basic_blue ..))
    (query_buoy _ hu) hc calm hδ (by positivity) hz (by positivity)
    (by rw [td]; linarith) ?_ ?_ ?_ (cheap _) (cheap _)
  · exact AlmostLE.trans w
      (Mine.horo h.mirror (h.beam q hq _ hu) (by positivity) i)
  · exact (Mine.horo h.mirror (h.target _ ht)
      (by positivity) (j.trans hzp)).trans s
  · exact (h.target _ (basic_blue ..) Q).trans (.of_le ((cast_le ..).mpr j))

theorem Diamond.burst (h : R.Diamond r Y x e a b)
    {t} (ht : Blue t) (P : Panel n) :
    Mine.Burst (Y P) (P.price x) (R.loss r (query a t)) := by
  have hz := P.price_pos h.nonzero
  have m := Mine.envelope_price (h.target _ ht)
    (a := Real.exp 3 / P.price x) (by positivity) P
  let y := (g.ofReal (Real.exp 3 / P.price x) • R.loss r (query a t)).envelope.D (Y P)
  have b := has_sts (show y ≼ 1 by unfold y; trop)
  refine ((HasSt.le ?_ b).mp (Mine.slope_limit hz
    (slope h ht P hz le_rfl (AlmostEq.le b))))
  exact (HasSt.ofNat _).div (.ofNat _) (by norm_num)

theorem Diamond.calibrated (h : R.Diamond r Y x e a b) {t} (ht : Blue t) :
    Calibrated Y x (R.loss r (query a t)) :=
  Mine.calibrated_of_burst h.mirror h.nonzero (h.target _ ht) (h.burst ht)

end Reef
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
