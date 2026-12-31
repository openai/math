module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bins.Random
public import Mathlib.Analysis.Real.Cardinality

/-!
# High-probability events on whole physical bin sequences
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bins

open Filter Cardinal
open scoped Topology

variable {I : Type}

/-- Joint selection filter on choices of one binning per physical index.
Events forced by at most continuum many tests. -/
def many (U : UFrame I) : Filter (I → Bins) where
  sets := {s | ∃ p : ℝ → I × Bins → Prop, (∀ x, ∀ᶠ j in random U, p x j) ∧
    ∀ b, (∀ x, ∀ᶠ i in U.f, p x (i, b i)) → b ∈ s}
  univ_sets := ⟨fun _ _ => True, fun _ => eventually_true _, fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro s t ⟨p, hp, hs⟩ h
    exact ⟨p, hp, fun b hb => h (hs b hb)⟩
  inter_sets := by
    rintro s t ⟨p, hp, hs⟩ ⟨q, hq, ht⟩
    exact ⟨fun x j => p x j ∧ q x j, fun x => (hp x).and (hq x), fun b hb =>
      ⟨hs b (fun x => (hb x).mono fun _ h => h.1), ht b (fun x => (hb x).mono fun _ h => h.2)⟩⟩

variable {U : UFrame I}

theorem many_neBot (hu : U.Strong ℝ) : (many U).NeBot := by
  refine ⟨fun he => ?_⟩
  obtain ⟨p, hp, h⟩ := empty_mem_iff_bot.mpr he
  obtain ⟨b, hb⟩ := choose hu p hp
  exact h b hb

theorem many_forall {K : Type} (hc : #K ≤ 𝔠) {P : K → (I → Bins) → Prop}
    (h : ∀ k, ∀ᶠ b in many U, P k b) : ∀ᶠ b in many U, ∀ k, P k b := by
  cases isEmpty_or_nonempty K
  · exact .of_forall fun _ k => isEmptyElim k
  have le : #(K × ℝ) ≤ #ℝ := by
    rw [mk_prod, lift_id, lift_id, mk_real]
    exact (mul_le_mul' hc le_rfl).trans continuum_mul_self.le
  obtain ⟨e⟩ := le
  let f := Function.invFun e
  have hf : Function.Surjective f := (Function.leftInverse_invFun e.injective).surjective
  change ∀ k, ∃ p : ℝ → I × Bins → Prop, _ at h
  choose p hp hg using h
  refine ⟨fun x => p (f x).1 (f x).2, fun x => hp .., fun b hb k => hg k b (fun y => ?_)⟩
  obtain ⟨x, hx⟩ := hf (k, y)
  simpa only [hx] using hb x

theorem many_eventually {P : I × Bins → Prop} (hp : ∀ᶠ j in random U, P j) :
    ∀ᶠ b in many U, ∀ᶠ i in U.f, P (i, b i) :=
  ⟨fun _ => P, fun _ => hp, fun _ hb => hb 0⟩

theorem many_tendsto {α : Type*} {v : I × Bins → α} {l : Filter α}
    [l.IsCountablyGenerated] (h : Tendsto v (random U) l) :
    ∀ᶠ b in many U, Tendsto (fun i => v (i, b i)) U.f l := by
  obtain ⟨s, hs⟩ := l.exists_antitone_basis
  have hall := many_forall (K := ℕ) (by simpa using aleph0_lt_continuum.le)
    (fun n => many_eventually (P := fun j => v j ∈ s n) (h (hs.mem _)))
  filter_upwards [hall] with b hb
  exact hs.toHasBasis.tendsto_right_iff.mpr (fun n _ => hb n)

theorem many_mesh (U : UFrame I) : ∀ᶠ b in many U, Tendsto (fun i => (b i).mesh) U.f (𝓝 0) :=
  many_tendsto (tendsto_mesh U)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Bins
