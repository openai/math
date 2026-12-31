module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Arena

/-!
# Sampling on patches

Intermediate statement between the two-ended secant sampler `Arena` and the cap
construction on one torus. Fix the two depths `C < D`. At each root we have a patch
(finite family of annuli, a priori not independently fed low values). We must not pay
separately for a low value on each annulus. The patch sampler seeks a list which can exploit
a low value anywhere in the patch, provided one is free to change the realization up to
agreement through the final depth `D`.

This file also formalizes that patch sampling uniform in `j` yields the two-ended sampler.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Set Filter
open scoped Topology

/-- A family of sectors (tori). A pole is a choice of sector and position within it.
`close` means agreement through depth `D`. `Rich` will say the values come from a potential
with a given growth lower bound on an annulus around the sector. -/
structure Patch where
  I : Type
  X : Type
  close : I × X → I × X → Prop
  Rich : I → (X → ℝ) → Prop
  capacity : ℝ

namespace Patch

abbrev Pole (P : Patch) := P.I × P.X

/-- A list can test low values on sector `i` (detection depth `δ` below the tolerance
`B`). -/
def Catches (P : Patch) (ps : List P.Pole) (B δ : ℝ) (i : P.I) : Prop :=
  ∀ v, P.Rich i v → (∃ x, v x < δ) →
    ∃ a ∈ ps, ∃ x, P.close a (i, x) ∧ v x < B

/-- The patch admits a list testing low values after any pole is moved (within its
ball) to a suitable sector. -/
def HasList (P : Patch) (r : ℕ) (ε j B : ℝ) : Prop :=
  ∃ ps : List P.Pole, j ^ r * ps.length ≤ (1 + ε) * P.capacity ∧
    ∃ δ > 0, ∀ a, ∃ b, P.close a b ∧ P.Catches ps B δ b.1

end Patch

namespace Arena

variable {κ : Type} {A : Arena}

/-- Arena realization by patches. Each root calls on a particular patch and can afford
its capacity. A low infimum supplies access at one root to rich potential values close to 0
(after shifting), also after any move of the initial position within the patch.

Does not require the trial maps to be injective or independent of reduction orderings, etc.
-/
structure Realization (A : Arena) (ps : κ → Patch) (ξ C D : ℝ) where
  which : A.Root → κ
  budget (r) : (ps (which r)).capacity ≤ A.mass r
  trial (r) : (ps (which r)).Pole → A.Trial r
  stable {r} (o : A.Occ r) (p) : A.stable (A.center o (trial r p)) C
  low (u) (b : ℝ) (hu : A.admissible u b) (h : ∃ x, u x + ξ < b)
    (c) (hc : A.Covers c) (δ : ℝ) (hδ : 0 < δ) :
    ∃ r, ∃ o ∈ c r, ∃ m ≤ (⨅ x, u x) + ξ / 2, ∃ a,
      ∀ p, (ps (which r)).close a p →
        ∃ v, (ps (which r)).Rich p.1 v ∧ (∃ x, v x < δ) ∧
          ∀ pole x, (ps (which r)).close pole (p.1, x) →
            let y := A.center o (trial r pole)
            m ≤ A.H u y C ∧ A.H u y D ≤ m + v x

end Arena

lemma exists_uniform_pos {ι : Type*} [Finite ι] {f : ι → ℝ} (h : ∀ i, 0 < f i) :
    ∃ δ > 0, ∀ i, δ ≤ f i := by
  have h' : ∀ᶠ δ in 𝓝[>] 0, ∀ i, δ ≤ f i :=
    eventually_all.mpr fun i => nhdsWithin_le_nhds (ge_mem_nhds (h i))
  exact Eventually.exists ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin).and h')

namespace Arena

variable {κ : Type} {A : Arena}

lemma Realization.sample [Finite κ] {ps : κ → Patch} {ξ C D : ℝ}
    (R : A.Realization ps ξ C D) (hC : A.goodDepth C) (hD : A.goodDepth D)
    {ε j : ℝ} (hε : 0 < ε) (hj : j * (D - C) ≤ ξ / 2)
    (h : ∀ t, (ps t).HasList A.dim ε j (j * (D - C))) :
    A.HasSample ξ ε C D j := by
  choose ls hb δ hδ hcover using h
  obtain ⟨δ₀, hδ₀, hδle⟩ := exists_uniform_pos hδ
  refine ⟨hC, hD, fun r => (ls (R.which r)).map (R.trial r), ?_, ?_, ?_⟩
  · intro r
    rw [List.length_map]
    exact (hb (R.which r)).trans
      (mul_le_mul_of_nonneg_left (R.budget r) (add_pos zero_lt_one hε).le)
  · intro r o t ht
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp ht
    exact R.stable o p
  intro u b hu h c hc
  obtain ⟨r, o, ho, m, hm, a, ha⟩ := R.low u b hu h c hc δ₀ hδ₀
  obtain ⟨p, hap, hp⟩ := hcover (R.which r) a
  obtain ⟨v, hv, ⟨x, hx⟩, hcost⟩ := ha p hap
  obtain ⟨pole, hpole, y, hpy, hy⟩ := hp v hv ⟨x, hx.trans_le (hδle _)⟩
  obtain ⟨hl, hr⟩ := hcost pole y hpy
  refine ⟨r, o, ho, _, List.mem_map_of_mem hpole, hr.trans_lt ?_, ?_⟩
  · rw [← add_halves ξ, ← add_assoc]
    exact add_lt_add_of_le_of_lt hm (hy.trans_le hj)
  · exact (sub_le_sub hr hl).trans_lt (by rwa [add_sub_cancel_left])

/-- Patch sampler implies the secant sampler, uniformly. -/
lemma eventual_sample [Finite κ] {ps : κ → Patch} {r : ℕ} {ξ ε C D : ℝ}
    (hξ : 0 < ξ) (hε : 0 < ε)
    (h : ∀ t, ∀ᶠ j in 𝓝[>] 0, (ps t).HasList r ε j (j * (D - C))) :
    ∀ᶠ j in 𝓝[>] (0 : ℝ), ∀ A : Arena, A.dim = r → A.goodDepth C → A.goodDepth D →
      Nonempty (A.Realization ps ξ C D) → A.HasSample ξ ε C D j := by
  have h0 : Tendsto (fun j => j * (D - C)) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const (D - C)
  filter_upwards [eventually_all.mpr h, h0.eventually (ge_mem_nhds (half_pos hξ))]
    with j hj hj' A hr hC hD ⟨R⟩
  subst r
  exact R.sample hC hD hε hj' hj

end Arena

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
