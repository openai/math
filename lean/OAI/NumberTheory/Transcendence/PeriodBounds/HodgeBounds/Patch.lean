module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.SpreadPackets

/-!
# Positive fraction at a limit

*Arithmetic estimates* H, choosing the same paths on both packets.
A patch is selected *within* the given finite packet, independently of lifts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Filter Set _root_.Topology

variable {I ι : Type}

/-- A slice of each finite packet. -/
abbrev Slice (L : Leaf I) := ∀ i, Set (L.P i)

namespace Slice

variable {L : Leaf I}

def Has (s : Slice L) {i : I} (p : Pick L i) : Prop := p.site ∈ s i

def Thick (s : Slice L) (θ : ℝ) : Prop :=
  ∀ i, θ * Nat.card (L.P i) ≤ ((s i).ncard : ℝ)

def full (L : Leaf I) : Slice L := fun _ => univ

lemma thick_full (L : Leaf I) : Thick (full L) 1 := by
  intro i
  rw [full, ncard_univ, one_mul]

end Slice

/-- Pick a point of a compact set such that any neighborhood has a
positive fraction of the packet ultimately staying there. -/
theorem pick_patch {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsCompact S)
    (u : Ultrafilter ι) {J : ι → Type} [∀ n, Nonempty (J n)] [∀ n, Finite (J n)]
    (f : ∀ n, J n → X) (h : ∀ᶠ n in u, ∀ j, f n j ∈ S) :
    ∃ x ∈ S, ∀ U ∈ 𝓝 x, ∃ θ : ℝ, 0 < θ ∧
      ∀ᶠ n in u, θ * Nat.card (J n) ≤ ((f n ⁻¹' U).ncard : ℝ) := by
  let Tiny (U : Set X) := ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in u, ((f n ⁻¹' U).ncard : ℝ) < ε * Nat.card (J n)
  by_contra! hh
  suffices t : Tiny S by
    obtain ⟨n, hn, hn'⟩ := ((t 1 one_pos).and h).exists
    rw [show f n ⁻¹' S = univ by exact eq_univ_of_forall hn',
      ncard_univ,one_mul] at hn
    exact lt_irrefl _ hn
  refine hS.induction_on ?_ ?_ ?_ ?_
  · intro ε hε
    refine .of_forall fun n => ?_
    rw [preimage_empty,ncard_empty,Nat.cast_zero]
    exact mul_pos hε (Nat.cast_pos.mpr Nat.card_pos)
  · intro U V h t ε hε
    exact (t ε hε).mono fun n hn => lt_of_le_of_lt
      (Nat.cast_le.mpr (ncard_le_ncard (preimage_mono h))) hn
  · intro U V t v ε hε
    filter_upwards [t _ (half_pos hε), v _ (half_pos hε)] with n hn hn'
    rw [preimage_union]
    refine lt_of_le_of_lt (Nat.cast_le.mpr (ncard_union_le ..)) ?_
    rw [Nat.cast_add]
    exact (add_lt_add hn hn').trans_eq (by rw [← add_mul, add_halves])
  · intro x hx
    obtain ⟨U,hU,hh⟩ := hh x hx
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, fun ε hε => hh ε hε⟩

theorem Leaf.finite_emb (L : Leaf I) : Finite (L.D →+* ℂ) :=
  Finite.of_injective RingHom.toRatAlgHom fun _ _ h => congrArg AlgHom.toRingHom h

theorem patch_packets {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsCompact S)
    (u : Ultrafilter ι) [Finite I] (L : ι → Leaf I)
    (f : ∀ n i, Pick (L n) i → X)
    (hs : ∀ᶠ n in u, ∀ i p, f n i p ∈ S)
    (hf : ∀ᶠ n in u, ∀ i (p q : Pick (L n) i), p.site = q.site → f n i p = f n i q) :
    ∃ x : I → X, (∀ i, x i ∈ S) ∧
      ∀ U : I → Set X, (∀ i, U i ∈ 𝓝 (x i)) →
      ∃ θ : ℝ, 0 < θ ∧
        ∀ᶠ n in u, ∃ s : Slice (L n), s.Thick θ ∧
          ∀ i p, s.Has p → f n i p ∈ U i := by
  have (n : ι) := (L n).finite_emb
  have (n : ι) (i : I) := ((L n).nonempty i).to_subtype
  choose b hb using fun n i => Pick.site_surjective (L := L n) (i := i)
  let g i n t := f n i (b n i t)
  choose x hx h using fun i => pick_patch hS u (g i)
    (hs.mono fun _ hn _ => hn i _)
  refine ⟨x,hx, fun U hU => ?_⟩
  choose t ht h using fun i => h i _ (hU i)
  have : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ i, θ ≤ t i :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (ht i))
  obtain ⟨θ,hθ,hθ'⟩ := (eventually_mem_nhdsWithin.and this).exists
  refine ⟨θ,hθ,?_⟩
  filter_upwards [hf,eventually_all.mpr h] with n hn hn'
  refine ⟨fun i => g i n ⁻¹' U i, fun i => le_trans ?_ (hn' i), fun i p hp => ?_⟩
  · exact mul_le_mul_of_nonneg_right (hθ' i) (by positivity)
  · rw [← hn i _ p (hb n i p.site)]
    exact hp

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
