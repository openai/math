module
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.CauchyBound
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.TailLimit

/-!
# The Cauchy estimate lifted to ultralimits

The mask return tests restrict to finitely many masks, each involving only
finitely many different permutations. If the tests hold at an ultralimit point,
they hold with slightly larger allowances on representatives, so
`CauchyBound` bounds leakage. In particular:

* No tightness assumption on the representatives; tail fees at the ultralimit
  suffice.
* No need for a full door action on the pointed component; we only require that
  the specified visits to good arcs lie there.
* We keep the conclusion *uniform over targets* satisfying `AnalyticData`, as
  would be useful e.g. if matrices vary along the ultrafilter.
* There is no need to define leakage on the ultralimit.

See `RowMaps.eventually_estimate`.
-/
@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open CAT Circuit Presentation Filter Set
open scoped Topology

variable {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w} {V : ThermalReg w}
  {ν : Type*} {U : Ultrafilter ν} [UL.Free U] {base : ν → E V}

namespace Mask

def LiftSuccess (m : Mask V) (x y : UL U base) (B τ ω : ℝ) : Prop :=
  ∃ visit : Circle → UL U base, m.Success x y visit B τ ω ∧
    ∀ z ∈ m.good, UL.Lim (fun n => run (MatrixIso.perm (m.perm z)) (x.rep n)) (visit z)

variable {m : Mask V} {x y : UL U base} {B τ ω : ℝ} {xx yy : ν → E V}

/-- Build `LiftSuccess` using any representatives. -/
lemma Success.liftSuccess (hx : UL.Lim xx x) {visit : Circle → UL U base}
    (hs : m.Success x y visit B τ ω)
    (hv : ∀ z ∈ m.good, UL.Lim (fun n => run (MatrixIso.perm (m.perm z)) (xx n)) (visit z)) :
    m.LiftSuccess x y B τ ω :=
  ⟨_, hs, fun z hz => (hv z hz).congr_dist (by simpa using hx.dist x.lim_rep)⟩

lemma LiftSuccess.eventually_success (h : m.LiftSuccess x y B τ ω)
    (hx : UL.Lim xx x) (hy : UL.Lim yy y)
    {B' τ' : ℝ} (hB : B < B') (hτ : τ < τ') :
    ∀ᶠ n in (U : Filter ν), m.Success (xx n) (yy n)
      (fun z => run (MatrixIso.perm (m.perm z)) (xx n)) B' τ' ω := by
  obtain ⟨v, ⟨hω, f, hf, hs, hv⟩, hl⟩ := h
  obtain ⟨ff, hff⟩ := UL.exists_limC f
  have he : ∀ᶠ n in (U : Filter ν), ∀ p ∈ m.perm '' m.good, ∀ z ∈ m.good,
      m.perm z = p → dist (ff n z) (run (MatrixIso.perm p) (xx n)) ≤ τ' := by
    apply (eventually_all_finite m.finite).2
    rintro _ ⟨a, ha, rfl⟩
    have l : UL.Lim (fun n => run (MatrixIso.perm (m.perm a)) (xx n)) (v a) :=
      (hl a ha).congr_dist (by simpa using x.lim_rep.dist hx)
    have d := hff.tendstoUniformly_dist l.limC_const f.continuous continuous_const
    filter_upwards [Metric.tendstoUniformly_iff.mp d _ (sub_pos.mpr hτ)] with n hn z hz eq
    have : v z = v a := (eq ▸ hl z hz : UL.Lim _ _).unique (hl a ha)
    specialize hv z hz
    rw [this] at hv
    specialize hn z
    rw [Real.dist_eq, abs_lt] at hn
    linarith
  filter_upwards [he, (hff.wCenter.dist hy).eventually_lt_const (hf.trans_lt hτ),
    hff.eventually_lt hx.limC_const (fun z => (hs z).trans_lt hB)] with n he hc hb
  exact ⟨hω, ff n, hc.le, fun z => (hb z).le, fun z hz => he _ ⟨z,hz,rfl⟩ z hz rfl⟩

end Mask

theorem RowMaps.eventually_estimate [CauchyBound] [TightFix E] [HasHol E]
    [∀ A, Tail (E A)] (P : RowMaps E.cold) (tail : P.Tailed tailNorm)
    {η t T B ζ τ ω : ℝ} (q : ErrorBudget η t T B ζ τ ω)
    {menu : Bool → Finset (Mask V)}
    {o x y : UL U base}
    (short : tailNorm x o t ≤ η/2)
    (deep : tailNorm x o T ≤ ζ/2)
    (liftSuccess : ∀ b, ∀ m ∈ menu b, m.LiftSuccess x (if b then y else x) (B/2) (τ/2) ω)
    {oo xx yy : ν → E V}
    (ho : UL.Lim oo o) (hx : UL.Lim xx x) (hy : UL.Lim yy y) :
    ∀ᶠ n in (U : Filter ν), ∀ {D : ι → ℕ} [∀ i, NeZero (D i)]
      {band : ∀ i, Band (V i)} {H : ℝ} {target : ∀ i, ModeMat (V i) (D i)},
      AnalyticData V D band η H menu target → Tuned w D η H → P.BandInvariant band (oo n) →
      P.leak (E.cold (mode w D) ⊠ xx n) (E.cold (mode w D) ⊠ yy n) target ≤ 10^6 * η := by
  have h : ∀ᶠ n in (U : Filter ν), ∀ b, ∀ m ∈ menu b,
      m.Success (xx n) (if b then yy n else xx n)
        (fun z => run (MatrixIso.perm (m.perm z)) (xx n)) B τ ω := by
    refine eventually_all.mpr fun b => (eventually_all_finite (menu b).finite_toSet).mpr ?_
    intro m hm
    apply (liftSuccess b m hm).eventually_success hx _ (half_lt_self q.B_pos)
      (half_lt_self q.tau_pos)
    cases b
    · exact hx
    · exact hy
  filter_upwards [h,
    (hx.tailNorm ho t).eventually_lt_const (short.trans_lt (half_lt_self q.eta_pos)),
    (hx.tailNorm ho T).eventually_lt_const (deep.trans_lt (half_lt_self q.zeta_pos))]
    with n success h₁ h₂ D _ band H target blue tune safe
  apply CauchyBound.estimate P tail blue tune q (oo n) (xx n) (yy n) safe _ _ success
  · exact max_le h₁.le ((tailNorm_comm ..).trans_le h₁.le)
  · exact max_le h₂.le ((tailNorm_comm ..).trans_le h₂.le)

end OAI.NumberTheory.Transcendence.Schanuel.Leakage
