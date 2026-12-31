module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quake
public import OAI.NumberTheory.Langlands.LatticeModifications.Pigment

/-!
# Uniformity interface for visibility constants

At a geometry, one asks for a pair of thresholds:
a required horizontal amplitude as a function of aperture (linear),
and a damage bound as a function of the size of the mask (power).
A `Bid` has both. `wins` says it suffices. A separate criterion
`Dealer.Coverage` says that when the width is confined to a compact
region (and speeds are bounded from below), one bid wins everywhere.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

structure Bid where
  k : ℝ
  c : ℝ
  γ : ℝ

def Bid.damage (b : Bid) (δ : ℝ) : ℝ := b.c * δ ^ b.γ

structure Bid.Good (b : Bid) : Prop where
  k_pos : 0 < b.k
  c_pos : 0 < b.c
  γ_pos : 0 < b.γ

structure Dealer (S : FieldSetup F) where
  wins : Nat.Primes → S.QuakeShape → (S.clock.Pigment → ℝ) → (S.clock.Panel → ℝ) → Bid → Prop

def Dealer.Coverage (d : Dealer S) : Prop :=
  ∀ (p : Nat.Primes) (K : S.QuakeShape → Set (S.clock.Pigment → ℝ)) (σ : ℝ), 0 < σ →
    (∀ q, IsCompact (K q)) →
    (∀ q, ∀ u ∈ K q, S.clock.Bold p q.order u) →
    ∃ b : Bid, b.Good ∧ ∀ q, ∀ u ∈ K q, ∀ v, (∀ j, σ ≤ v j) → d.wins p q u v b

lemma finite_scope (p : Nat.Primes) : Finite (S.Scope p) := by
  refine Finite.of_injective (fun x => (x.v, x.τ)) ?_
  intro x y e
  exact FieldSetup.Scope.ext (congrArg Prod.fst e) (congrArg Prod.snd e)

lemma finite_shape : Finite S.QuakeShape := by
  have : Finite (Step S.n S.Emb) := by
    refine Finite.of_injective (fun s =>
      (s.factor, s.down, (⟨s.rank, Nat.lt_succ_of_le s.rank_le⟩ : Fin (S.n+1)))) ?_
    intro x y e
    simpa only [Prod.mk.injEq, Fin.mk.injEq, ← Step.ext_iff] using e
  let Orders := {l : List S.Leg // l.Nodup}
  refine Finite.of_injective
    (fun x => (fun d => (⟨x.order d, x.nodup d⟩ : Orders), x.step)) ?_
  intro x y e
  obtain ⟨a, b⟩ := Prod.mk.inj e
  exact FieldSetup.QuakeShape.ext (funext fun d => congrArg Subtype.val (congrFun a d)) b

namespace Bid

variable {a b : Bid}

/-- Allow less stringent targets. -/
structure Weakens (a b : Bid) : Prop where
  k : a.k ≤ b.k
  damage : ∀ δ ∈ Set.Ioc (0 : ℝ) 1, a.damage δ ≤ b.damage δ

theorem Weakens.trans {c : Bid} (h : a.Weakens b) (g : b.Weakens c) :
    a.Weakens c :=
  ⟨h.k.trans g.k, fun δ hd => (h.damage δ hd).trans (g.damage δ hd)⟩

theorem weakens_of (ha : a.Good) (hk : a.k ≤ b.k) (hc : a.c ≤ b.c)
    (hg : b.γ ≤ a.γ) : a.Weakens b :=
  ⟨hk, fun _ hd => mul_le_mul hc (Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 hg)
    (Real.rpow_nonneg hd.1.le _) (ha.c_pos.le.trans hc)⟩

theorem pair (ha : a.Good) (hb : b.Good) :
    ∃ c : Bid, c.Good ∧ a.Weakens c ∧ b.Weakens c :=
  ⟨⟨max a.k b.k, max a.c b.c, min a.γ b.γ⟩,
    ⟨lt_max_of_lt_left ha.k_pos, lt_max_of_lt_left ha.c_pos, lt_min ha.γ_pos hb.γ_pos⟩,
    weakens_of ha (le_max_left ..) (le_max_left ..) (min_le_left ..),
    weakens_of hb (le_max_right ..) (le_max_right ..) (min_le_right ..)⟩

theorem some_good : ∃ b : Bid, b.Good :=
  ⟨⟨1, 1, 1⟩, one_pos, one_pos, one_pos⟩

theorem aggregate {ι : Type*} [Finite ι] {bid : ι → Bid} (h : ∀ i, (bid i).Good) :
    ∃ b : Bid, b.Good ∧ ∀ i, (bid i).Weakens b := by
  classical
  have claim (s : Finset ι) : ∃ b : Bid, b.Good ∧ ∀ i ∈ s, (bid i).Weakens b := by
    induction s using Finset.induction with
    | empty => simpa using some_good
    | @insert i s _ ih =>
      obtain ⟨b, hb, h'⟩ := ih
      obtain ⟨c, hc, bc, ic⟩ := pair hb (h i)
      refine ⟨c, hc, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ic
      · exact (h' j hj).trans bc
  let := Fintype.ofFinite ι
  simpa using claim Finset.univ

end Bid

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
