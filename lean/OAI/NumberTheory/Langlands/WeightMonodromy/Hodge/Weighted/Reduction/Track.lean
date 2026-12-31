module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Core
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.CompletelySplitBasic

/-!
# Transfer between degree-one samples: indexing

A signed reduction from one track to another means the values on the
target track are bounded length signed sums of source values over
the same rational prime (off a finite set).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction

open _root_.Filter

structure Track (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] where
  f : FinPlace F → QpBar p
  S : Set (FinPlace F)
  degree (v) : v ∈ S → v.q = v.p.val

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  {p : ℕ} [Fact p.Prime]

namespace Track

def all (f : FinPlace F → QpBar p) : Track p F := ⟨f,{v | v.q = v.p.val},fun _ => id⟩

variable (a : Track p F)

/-- Testing on rational primes restricted to the sample. -/
def test (l : Filter Nat.Primes) : Filter (FinPlace F) :=
  comap FinPlace.p l ⊓ 𝓟 a.S

lemma test_iff {l : Filter Nat.Primes} {P : FinPlace F → Prop} :
    (∀ᶠ v in a.test l, P v) ↔ ∀ᶠ q in l, ∀ v ∈ a.S, v.p = q → P v := by
  rw [test,eventually_inf_principal,eventually_comap]
  exact eventually_congr (Eventually.of_forall fun _ => forall_congr' fun _ => forall_comm)

lemma test_density : a.test primeDensity = primeDensityPlaces F ⊓ 𝓟 a.S := by
  ext P
  rw [← eventually_mem_set, ← eventually_mem_set (l:=primeDensityPlaces F ⊓ _),
    test_iff,eventually_inf_principal,eventually_primeDensityPlaces_iff]
  refine eventually_congr (Eventually.of_forall fun q => ?_)
  constructor
  · exact fun h v e _ hv => h v hv e
  · rintro h v hv rfl
    exact h v rfl (a.degree v hv) hv

lemma flush {P : FinPlace F → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ q : Nat.Primes in cofinite, ∀ v, v.p = q → P v := by
  rw [eventually_cofinite] at *
  refine (h.image FinPlace.p).subset fun q hq => ?_
  change ¬ ∀ v, _ at hq
  push Not at hq
  obtain ⟨v,rfl,e⟩ := hq
  exact ⟨v,e,rfl⟩

open FinPlace in
lemma test_cofinite : a.test cofinite = cofinite ⊓ 𝓟 a.S := by
  ext P
  rw [← eventually_mem_set, ← eventually_mem_set (l:=cofinite ⊓ _),
    test_iff,eventually_inf_principal]
  constructor
  · intro h
    have tend : Tendsto (FinPlace.p (K:=F)) cofinite cofinite :=
      by simpa only [Function.comp_def, ratEquiv_apply,p_restrict] using
        ratEquiv.injective.tendsto_cofinite.comp (tendsto_restrict (algebraMap ℚ F))
    filter_upwards [tend.eventually h] with v b hv
    exact b v hv rfl
  · intro h
    filter_upwards [flush h] with q b v hv e
    exact b v e hv

lemma all_density (f : FinPlace F → QpBar p) :
    (all f).test primeDensity = primeDensityPlaces F := by
  rw [test_density,inf_eq_left,le_principal_iff]
  exact primeDensityPlaces_le_degreeOne eventually_degreeOne

lemma thin : a.test primeDensity ≤ a.test cofinite :=
  inf_le_inf_right _ (comap_mono primeDensity_le_cofinite)

def Separated := Separation a.f a.S

/-- Padded signed sum of bounded length. -/
inductive Mix (q : Nat.Primes) : ℕ → QpBar p → Prop where
  | zero (n) : Mix q n 0
  | step {n x} (v) (hv : v ∈ a.S) (e : v.p = q)
      (s : QpBar p) (hs : s = 1 ∨ s = -1) (tail : Mix q n x) :
      Mix q (n+1) (s*a.f v+x)

def Feeds (b : Track p K) :=
  ∃ n : ℕ, ∀ᶠ v in b.test cofinite, a.Mix v.p n (b.f v)

lemma feeds_of_copy {b : Track p K}
    (h : ∀ᶠ v in b.test cofinite, ∃ u ∈ a.S, u.p = v.p ∧ a.f u = b.f v) :
    a.Feeds b := by
  refine ⟨1,h.mono ?_⟩
  rintro v ⟨u,hu,e,k⟩
  rw [← k]
  simpa using Mix.step u hu e 1 (.inl rfl) (.zero 0)

end Track

variable {M : Type} [Field M] [NumberField M]

/-- Combined conclusion for first traces. -/
structure Signal [PeriodRings] (a : Track p F)
    (X : FRep (QpBar p) (AbsGal M)) : Prop where
  geom : HeightCondition a.f (a.test primeDensity) → X.Geometric
  eff : HeightCondition a.f (a.test primeDensity) →
    BoundedDen a.f (a.test primeDensity) → X.Effective
  far : ¬ X.Geometric → a.Separated

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction
