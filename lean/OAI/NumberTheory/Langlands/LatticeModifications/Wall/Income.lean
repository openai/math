module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canvas.Continue
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTProgram.InjectBound.Inject
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac.Program
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Licensed
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.IncomeFunds

/-!
Wider income agrees on the generators and yields a charge.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space _root_.CategoryTheory DG Lab MeasureTheory

section

variable {R : Roster} {D : Setting R} {S : Shape R} {w : List (Step R.n R.E)}
    [ChowBM R.k] [Biv (Space R.k)] [MarkProper R.p R.k R.n R.E] [Good (pt R.k)]
    {A : Ordnance S} {σ : Type} [Finite σ]
    {d : Dial S σ} [WTProgram R] {V : Venue (orthant σ)}
    {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}
    {μ : (A.alcove d).Stamp}

namespace WTProgram.InjectBound

lemma regular (ib : InjectBound A d i j e) (t : (A.alcove d).Trusted μ) :
    Canvas.Regular (run A d i j e μ) := by
  intro a x
  obtain ⟨T, y, m, hy, h⟩ := t.affords
  obtain ⟨r, hr, le⟩ : ∃ r : ℝ, 0 < r ∧ ∀ k, r ≤ y k := by
    cases isEmpty_or_nonempty σ
    · exact ⟨1, one_pos, isEmptyElim⟩
    · obtain ⟨k, hk⟩ := Finite.exists_min y
      exact ⟨_, hy k, hk⟩
  obtain ⟨c, _, hc⟩ := ib.bound x T
  exact ((run A d i j e μ ∘ₗ MarkCH.inject _ x).mkContinuous _
    (hc t h hr le)).continuous

variable [ChowPointAPI R.k] [ProperCancel (Space R.k)]

lemma continues (ib : InjectBound A d i j e) (t : (A.alcove d).Trusted μ)
    (C : Canvas A.D) :
    C.Continues (run A d i j e μ) (wide A d i j e C μ) :=
  C.continues (ib.regular t)

lemma smooth (ib : InjectBound A d i j e) (t : (A.alcove d).Trusted μ) :
    wide A d i j e (.smooth A.D) μ = run A d i j e μ :=
  (ib.continues t _).unique (Canvas.Regular.continues_smooth (ib.regular t))

/-- The inject estimate survives, uniformly over canvases. -/
lemma wide_bound (ib : InjectBound A d i j e) {a}
    (x : Op (bounded R.p R.k R.σ (S.profile i).word a).toPt) (T : Tariff) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ ⦃μ y m r⦄, (A.alcove d).Trusted μ → μ.Affords T y m →
      0 < r → (∀ u, r ≤ y u) →
      ∀ (C : Canvas A.D) z,
        ‖wide A d i j e C μ (MarkCH.inject C.rep x z)‖ ≤ c * m / r ^ j * ‖z‖ := by
  obtain ⟨c, nn, hc⟩ := ib.bound x T
  refine ⟨c, nn, fun μ y m r t h hr le C z => ?_⟩
  induction z using C.dense.induction_on with
  | hp =>
    exact isClosed_le ((ib.continues t C).continuous x).norm
      (continuous_const.mul continuous_norm)
  | ih u =>
    rw [(ib.continues t C).inject]
    exact hc t h hr le u

lemma charge (ib : InjectBound A d i j e) (st : State A d i j e)
    {p : (A.alcove d).Bounty V} {T} (hp : p.Pays T) (v : V.Staffed)
    (C : Canvas A.D) (α) :
    IsCharge (C := V.C.triCat) (p.wide i j e C α) := by
  intro X Y Z h
  have c X := ib.continues (hp.trusted X v) C
  have he : run A d i j e (p.stamp Y) =
      run A d i j e (p.stamp X) + run A d i j e (p.stamp Z) :=
    LinearMap.ext fun β => hp.income_isCharge st β v h
  have e' := c Y
  rw [he] at e'
  exact LinearMap.congr_fun (e'.unique ((c X).add (c Z))) α

lemma bound_wide (ib : InjectBound A d i j e)
    (C : Canvas A.D) (α) (T : Tariff) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ ⦃μ y m r⦄, (A.alcove d).Trusted μ → μ.Affords T y m →
      0 < r → (∀ u, r ≤ y u) →
        ‖wide A d i j e C μ α‖ ≤ c * m / r ^ j := by
  -- The generator argument as in 'WT.Chamber.bound'.
  induction α using WT.induction_inject C with
  | g a x z =>
    obtain ⟨c, h, e⟩ := ib.wide_bound x T
    exact ⟨c * ‖z‖, by positivity, fun _ _ _ _ t f hr b =>
      (e t f hr b C z).trans_eq (by ring)⟩
  | z => exact ⟨0, le_rfl, by intros; simp⟩
  | add x y h k =>
    obtain ⟨c, hc, h⟩ := h
    obtain ⟨d, hd, k⟩ := k
    exact ⟨c+d, add_nonneg hc hd, fun _ _ _ _ t f hr b => by
      rw [map_add, add_mul, add_div]
      exact (norm_add_le ..).trans (add_le_add (h t f hr b) (k t f hr b))⟩
  | smul s x h =>
    obtain ⟨c, hc, h⟩ := h
    exact ⟨‖s‖ * c, by positivity, fun _ _ _ _ t f hr b => by
      rw [map_smul, norm_smul, mul_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (h t f hr b) (norm_nonneg _)⟩

lemma wide_uniform (ib : InjectBound A d i j e)
    (C : Canvas A.D) (α) (T : Tariff) {y} (hy : (orthant σ).Pos y) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ⦃V : Venue (orthant σ)⦄ ⦃p : (A.alcove d).Bounty V⦄,
    p.Pays T → V.Staffed → V.Funds (ic y) c (p.wide i j e C α) := by
  obtain ⟨c, hc, b⟩ := ib.bound_wide C α T
  obtain ⟨r, hr, le⟩ : ∃ r : ℝ, 0 < r ∧ ∀ u, r ≤ y u := by
    cases isEmpty_or_nonempty σ
    · exact ⟨1, one_pos, isEmptyElim⟩
    · obtain ⟨u, m⟩ := Finite.exists_min y
      exact ⟨_, hy u, m⟩
  refine ⟨c / r ^ j, by positivity, fun _ _ h v X => ?_⟩
  rw [div_mul_eq_mul_div]
  exact b (h.trusted X v) (h.affords X v hy.nn) hr le

lemma wide_through (ib : InjectBound A d i j e) (st : State A d i j e)
    {p : (A.alcove d).Bounty V} {T} (hp : p.Pays T) (v : V.Staffed)
    (C : Canvas A.D) (α) {y} (hy : (orthant σ).Pos y) :
    V.Through (ic y) (p.wide i j e C α) :=
  ((ib.wide_uniform C α T hy).choose_spec.2 hp v).through (ib.charge st hp v C α)

lemma wide_smooth (ib : InjectBound A d i j e)
    {p : (A.alcove d).Bounty V} {T} (hp : p.Pays T) (v : V.Staffed) :
    p.wide i j e (.smooth _) = p.income i j e :=
  LinearMap.ext fun α => funext fun X =>
    LinearMap.congr_fun (ib.smooth (hp.trusted X v)) α

end WTProgram.InjectBound

end

namespace WT.Almanac.Good

variable {R : Roster} {D : Setting R} {S : Shape R} {w : List (Step R.n R.E)}
    [ChowBM R.k] [Biv (Space R.k)] [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    [ChowPointAPI R.k] [ProperCancel (Space R.k)]
    {A : Ordnance S} {σ : Type} [Finite σ]
    {d : Dial S σ} {V : Venue (orthant σ)}
    (i : R.I) (j : ℕ) (e : (S.profile i).Aux → ℕ)
    {μ : (A.alcove d).Stamp} {p : Almanac R} [R.Valid]

/-- For the concrete Almanac program the wider run equals the measurement already
defined by the prescription on the larger coefficient space. This ensures the
continued trace formula refers to *that* measurement. -/
lemma wide_eq_strike (g : p.Good A) (hd : d.Valid)
    (t : (A.alcove d).Trusted μ) (C : Canvas A.D) :
    letI := p.program
    WTProgram.wide A d i j e C μ = strike C (p.sign A d i j e) μ := by
  let := p.program
  apply ((g.injectBound d hd i j e).continues t C).unique
  have r := g.room d hd i j e
  constructor
  · intro a x
    simp_rw [r.strike_inject C t]
    exact (WT.wide _ _ C x).continuous
  · intro a x u
    change _ = strike (.smooth A.D) (p.sign A d i j e) μ
      (MarkCH.inject _ x ((Canvas.smooth A.D).inc u))
    rw [r.strike_inject C t, r.strike_inject (Canvas.smooth A.D) t,
      wide_inc, wide_inc]


lemma wide_apply (g : p.Good A) (hd : d.Valid)
    {q : (A.alcove d).Bounty V} {T} (hp : q.Pays T) (v : V.Staffed)
    (C : Canvas A.D) (α) (X) :
    letI := p.program
    q.wide i j e C α X = strike C (p.sign A d i j e) (q.stamp X) α :=
  LinearMap.congr_fun (g.wide_eq_strike i j e hd (hp.trusted X v) C) α

end WT.Almanac.Good

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
