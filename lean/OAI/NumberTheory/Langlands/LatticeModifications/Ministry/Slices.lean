module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.RampYear

/-!
# Returning to wheel tests

Summing over outer dates uses year tests and then tests on the wheel
itself. Holding fixed the requested width works almost everywhere:
to reflect all coordinates at once use strict slack in ordinary-test
padding.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Slices

open Filter PIT Supply Peak

variable {I : Type} {R : Turret} {r : PIT.Station I}

/-- As `wide` for arbitrary year pad. -/
abbrev padded (R : Turret) (r : PIT.Station I) (d : ℚ) : PIT.Station (R.Year I) :=
  { R.station r with pad := d }

variable {d : ℚ} {x : Qty} {A B : R.Year I → Tokens} {m : R.Year I → Marker}

private lemma prod {P : R.Year I → Prop} (g : ∀ᶠ y in (padded R r d).U.f, P y) :
    ∀ᶠ t in R.U.f, ∀ᶠ i in r.U.f, P (t,i) :=
  R.U.eventually_prod.mp g

lemma near (pad : 0 ≤ r.pad) (gap : d < r.pad) {y : R.Year I → Qty}
    (h : Near (padded R r d) y x) :
    ∀ᶠ t in R.U.f, Near r (y ∘ Prod.mk t) x := by
  have upper : ∀ᶠ t in R.U.f, ∀ c : ↥r.F, ∀ᶠ i in r.U.f, y (t,i) c ≤ x c + r.pad :=
    eventually_all.mpr fun c => prod <|
      (h.upper c (r.pad - d) (sub_pos.mpr gap)).mono fun v h' =>
        le_trans h' (le_of_eq (show x c + d + (r.pad - d) = x c + r.pad by abel))

  filter_upwards [prod h.current, prod h.le, upper] with t cur le up
  refine ⟨h.supports, cur, le, fun c ε hε => ?_⟩
  by_cases hc : c ∈ r.F
  · exact (up ⟨c,hc⟩).mono fun i hi => hi.trans (le_add_of_nonneg_right hε.le)
  · filter_upwards [cur] with i hi
    rw [Function.comp_apply, hi c hc, h.supports c hc, zero_add]
    exact add_nonneg pad hε.le

lemma ord (pad : 0 ≤ r.pad) (gap : d < r.pad)
    (trim : ∀ Y, RoleSpare r.U Y → r.trim Y)
    (h : OrdMark (padded R r d) x A m) :
    ∀ᶠ t in R.U.f, OrdMark r x (A ∘ Prod.mk t) (m ∘ Prod.mk t) := by
  have tr : ∀ᶠ t in R.U.f, RoleSpare r.U (A ∘ Prod.mk t) := h.trim
  filter_upwards [near pad gap h.width, prod h.allowed.valid, prod h.allowed.fits,
    prod h.marked, prod h.gate, prod h.plain, tr] with t near v f mk g p t'
  exact ⟨⟨h.white, near, ⟨v, f⟩, mk, g, trim _ t'⟩, p⟩

lemma fits (h : Fits (padded R r d) A m B) :
    ∀ᶠ t in R.U.f, Fits r (A ∘ Prod.mk t) (m ∘ Prod.mk t) (B ∘ Prod.mk t) := by
  filter_upwards [prod h.disj, prod h.before] with _ a b
  exact ⟨a,b⟩

open scoped Topology

lemma tendsto_year_iff {X : Type*} [TopologicalSpace X] [RegularSpace X]
    {f : R.Year I → X} {g : R.T → X} {x : X} {U : UFrame I}
    (h : ∀ᶠ t in R.U.f, Tendsto (f ∘ Prod.mk t) U.f (𝓝 (g t))) :
    Tendsto f (R.frame U).f (𝓝 x) ↔ Tendsto g R.U.f (𝓝 x) := by
  constructor
  · intro hf s hs
    obtain ⟨c, hn, hc, sub⟩ := exists_mem_nhds_isClosed_subset hs
    exact (h.and (R.U.eventually_prod.mp (hf.eventually (p := (· ∈ c)) hn))).mono
      fun _ ⟨ht,hc'⟩ => sub (hc.mem_of_tendsto ht hc')
  · intro hg s hs
    obtain ⟨o, sub, ho, hx⟩ := mem_nhds_iff.mp hs
    change ∀ᶠ y in (R.frame U).f, f y ∈ s
    apply R.U.eventually_prod.mpr
    exact (h.and (hg.eventually (p := (· ∈ o)) (ho.mem_nhds hx))).mono fun _ ⟨ht,hx'⟩ =>
      (ht.eventually (p := (· ∈ o)) (ho.mem_nhds hx')).mono fun _ h => sub h

end OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Slices
