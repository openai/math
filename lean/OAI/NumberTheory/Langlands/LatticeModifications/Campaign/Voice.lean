module

public import Mathlib.Topology.Algebra.Ring.Real
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Registry

/-!
# Toll bridge — raw readings

Comparing strikes to payments determined by raw fees on all sites.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

open Filter Topology Set

variable {I : Type*} {S : I → Type*} {U : UFrame I}
  {X D : Type} {A : Type*}


variable {f : (Σ i, S i) → ℝ}

/-- Uniform bound on raw readings. -/
def Airworthy (f : (Σ i, S i) → ℝ) : Prop :=
  ∃ H, ∀ s, |f s| ≤ H


def voice (f : (Σ i, S i) → ℝ) (y : U.Sky S) : ℝ := limUnder y.f f

lemma Airworthy.cont_tendsto (a : Airworthy f) :
    Continuous (voice (U := U) f) ∧
    ∀ y : U.Sky S, Tendsto f y.f (𝓝 (voice f y)) := by
  obtain ⟨H,h⟩ := a
  let g s : Icc (-H) H := ⟨f s,abs_le.mp (h s)⟩
  have t (y : U.Sky S) : Tendsto f y.f (𝓝 (y.read g).val) :=
    (continuous_subtype_val.tendsto _).comp (y.tendsto_read g)
  have e : voice (U := U) f = fun y => (y.read g).val :=
    funext fun y => (t y).limUnder_eq
  rw [e]
  exact ⟨(UFrame.Sky.continuous_read g).subtype_val,t⟩

lemma Airworthy.tendsto (a : Airworthy f) (y : U.Sky S) :
    Tendsto f y.f (𝓝 (voice f y)) :=
  a.cont_tendsto.2 y

lemma Airworthy.soft (a : Airworthy f) {d : Set (U.Sky S)} (o : IsOpen d) :
    Soft d (voice f) := by
  obtain ⟨c,t⟩ := a.cont_tendsto (U := U)
  obtain ⟨H,h⟩ := a
  exact ⟨⟨H,fun y _ => le_of_tendsto (t y) (.of_forall fun s => (abs_le.mp (h s)).2)⟩,
    fun _ _ => o.inter (isOpen_lt continuous_const c)⟩


namespace Registry
variable {G : Registry S X D} {h : D → X → ℝ}

/-- If a raw fee majorizes each sticker instance, covering it
suffices to pay the sticker. -/
lemma strike_voice [Preorder A] {P : Surface (U.Sky S) A} {a : A}
    (air : Airworthy f)
    (major : ∀ n i s z x, G.repr n i s z x → h z x ≤ f ⟨i,s⟩)
    (pay : P.Covers a (G.country U) (voice f)) :
    G.Strikes P a h := by
  intro n c y hy
  refine (pay y (G.sees_taken hy)).down (ge_of_tendsto (air.tendsto y)
    (mem_of_superset hy ?_))
  rintro _ ⟨_,_,p,t⟩
  exact t.trans (major _ _ _ _ _ p)

/-- Paying the sticker also covers any raw fee attained on its tiers. -/
lemma cover_voice [Preorder A] {P : Surface (U.Sky S) A} {a : A}
    (air : Airworthy f)
    (minor : ∀ n i s, (⟨i,s⟩ : Σ i, S i) ∈ G.field n →
      ∃ z x, G.repr n i s z x ∧ f ⟨i,s⟩ ≤ h z x)
    (pay : G.Strikes P a h) :
    P.Covers a (G.country U) (voice f) := by
  intro y hy
  obtain ⟨n,hy⟩ := mem_iUnion.mp hy
  change G.field n ∈ y.f at hy
  apply P.close'
  intro c hc
  apply pay n c y
  change ∀ᶠ s in y.f, s ∈ G.taken n h c
  filter_upwards [hy,(air.tendsto y).eventually (le_mem_nhds hc)] with s hs l
  obtain ⟨z,x,w,h⟩ := minor _ _ _ hs
  exact ⟨z,x,w,le_trans l h⟩


lemma strikes_voice [Preorder A] {P : Surface (U.Sky S) A} {a : A}
    (air : Airworthy f)
    (same : ∀ n i s z x, G.repr n i s z x → h z x = f ⟨i,s⟩) :
    G.Strikes P a h ↔ P.Covers a (G.country U) (voice f) := by
  refine ⟨cover_voice air ?_, strike_voice air (fun _ _ _ _ _ p =>
    (same _ _ _ _ _ p).le)⟩
  rintro _ _ _ ⟨z,x,p⟩
  exact ⟨z,x,p,(same _ _ _ _ _ p).ge⟩

lemma bid_voice [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
    {P : Surface (U.Sky S) A} (r : P.Rich (G.country U)) (hc : Capped h)
    (air : Airworthy f)
    (same : ∀ n i s z x, G.repr n i s z x → h z x = f ⟨i,s⟩) :
    G.bid P h = P.env (G.country U) (voice f) :=
  eq_of_forall_ge_iff fun _ => by
    rw [bid_le r hc,(r.forms (air.soft G.country_open)).le_iff,strikes_voice air same]

end Registry
end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
