module

public import OAI.NumberTheory.Langlands.ConnectorSplitting

/-!
# Classification via splitting

`Emb.Classifies` records classification of cocycles and connectors in terms of
continuous homomorphisms to the target group `G`. The intended use is with
an embedding `i : S.Emb T`, with "scalar" `S` and a big splitting system
`T`. `i.HasProfile u` on `u`, a unary label in `T`, means it is a splitting
of a scalar cocycle (equivalently, `u` has positive ambient mass and
scalar self-edge).

One supplies a relation `Deck u φ` between splittings and continuous
homomorphisms `φ : K →ₜ* G`. Typically a compact group `K` acts (on
the right) on `T`, with fixed part `S`, and `Deck u φ` says the action
by `k` sends `u` to `u.shift (φ k)⁻¹`.

`i.Classifies Deck` says every scalar cocycle splits, splittings have a
deck homomorphism, every homomorphism occurs, and *scalar connectors*
between two cocycles with given splittings correspond exactly to the
intertwiners between their deck homomorphisms (via the shifted mixed edge).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WireSys.Emb

open scoped Ac

variable {C : Ac} [Tensor C] {S T : WireSys C} {K G : Type}
  [Group K] [TopologicalSpace K]
  [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  (i : S.Emb T)

/-- A splitting, in T, of a cocycle in S. -/
def HasProfile {X : C} (u : T.Label X G) : Prop :=
  ∃ p, S.IsCocycle X p ∧ T.Splits X (i.label p) u

variable [TopologicalSpace G]

structure Classifies (Deck : ∀ {X : C}, T.Label X G → (K →ₜ* G) → Prop) : Prop where
  splits {X : C} {p : S.Label (X ⊗ₒ X) G} (hp : S.IsCocycle X p) :
    T.CanSplit X (i.label p)
  total {X : C} {u : T.Label X G} (hu : i.HasProfile u) : ∃ φ, Deck u φ
  realizes (φ : K →ₜ* G) : ∃ (X : C) (u : T.Label X G), i.HasProfile u ∧ Deck u φ
  mixed {X Y : C} {u : T.Label X G} {v : T.Label Y G} {φ ψ}
    (hu : i.HasProfile u) (hv : i.HasProfile v)
    (du : Deck u φ) (dv : Deck v ψ) (g : G) :
    (∃ r, i.label r = (u.shift g).cross v) ↔ ∀ k, φ k * g = g * ψ k



variable {i} {X Y : C} {u : T.Label X G} {v : T.Label Y G}

omit [TopologicalSpace G] in
theorem HasProfile.pos (hu : i.HasProfile u) : 0 < T.mass X := by
  rw [← i.mass_eq]
  obtain ⟨_, hp, _⟩ := hu
  exact hp.pos

variable [StandardBorelSpace G] [T.Independent]

omit [TopologicalSpace G] in
theorem HasProfile.shift [T.Complete] (hu : i.HasProfile u) (g : G) :
    i.HasProfile (u.shift g) := by
  obtain ⟨p, hp, e⟩ := hu
  exact ⟨p, hp, e.shift g⟩

omit [TopologicalSpace G] in
theorem hasProfile_iff [S.Complete] [T.Complete] :
    i.HasProfile u ↔ 0 < T.mass X ∧ ∃ p, i.label p = u.edge := by
  constructor
  · intro hu
    refine ⟨hu.pos, ?_⟩
    obtain ⟨p, _, e⟩ := hu
    exact ⟨p, e⟩
  · rintro ⟨h, p, e⟩
    exact ⟨p, i.label_isCocycle.mp (e ▸ u.isCocycle_edge h), e⟩

namespace Classifies

variable {Deck : ∀ {X : C}, T.Label X G → (K →ₜ* G) → Prop}
  (hc : i.Classifies Deck) {φ ψ : K →ₜ* G}
include hc

omit [StandardBorelSpace G] [T.Independent] in
theorem eq (hu : i.HasProfile u) (d : Deck u φ) (d' : Deck u ψ) :
    φ = ψ := by
  ext k
  suffices ∃ r, i.label r = (u.shift 1).cross u by
    simpa using (hc.mixed hu hu d d' 1).mp this k
  rw [Meter.shift_one]
  obtain ⟨p, _, e⟩ := hu
  exact ⟨p, e⟩

variable {p : S.Label (X ⊗ₒ X) G} {q : S.Label (Y ⊗ₒ Y) G}
  (hp : S.IsCocycle X p) (hq : S.IsCocycle Y q)
  (hu : T.Splits X (i.label p) u) (hv : T.Splits Y (i.label q) v)
  (du : Deck u φ) (dv : Deck v ψ)
include hp hq hu hv du dv

/-- Every intertwiner gives a unique connector. -/
theorem forward [S.Complete] [T.Complete] (g : G) (hg : ∀ k, φ k * g = g * ψ k) :
    ∃! r, S.Connects X Y p q r ∧ i.label r = (u.shift g).cross v := by
  obtain ⟨r, e⟩ := (hc.mixed ⟨p, hp, hu⟩ ⟨q, hq, hv⟩ du dv g).mpr hg
  refine ⟨r, ⟨i.label_connects.mp ?_, e⟩, fun r' h => i.label_injective (h.2.trans e.symm)⟩
  rw [e, show i.label p = _ from hu.shift g, show i.label q = _ from hv]
  exact Meter.connects_cross _ _

variable [T.Attained]

/-- Every connector comes from a unique intertwiner. -/
theorem backward {r} (hr : S.Connects X Y p q r) :
    ∃! g, (∀ k, φ k * g = g * ψ k) ∧ i.label r = (u.shift g).cross v := by
  obtain ⟨g, e, he⟩ := (hr.emb i).existsUnique_shift hu hv
    (hp.emb i).pos (hq.emb i).pos
  exact ⟨g, ⟨(hc.mixed ⟨p, hp, hu⟩ ⟨q, hq, hv⟩ du dv g).mp ⟨r, e⟩, e⟩, fun x h => he x h.2⟩

theorem iff_exists [S.Complete] :
    (∃ r, S.Connects X Y p q r) ↔ ∃ g, ∀ k, φ k * g = g * ψ k := by
  constructor
  · rintro ⟨_, hr⟩
    obtain ⟨g, ⟨hg, _⟩, _⟩ := hc.backward hp hq hu hv du dv hr
    exact ⟨g, hg⟩
  · rintro ⟨g, hg⟩
    obtain ⟨r, ⟨hr, _⟩, _⟩ := hc.forward hp hq hu hv du dv g hg
    exact ⟨r, hr⟩

end Classifies

end OAI.NumberTheory.Langlands.WireSys.Emb
