module

public import OAI.NumberTheory.Langlands.SatakeEq.Newton
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Finite dimensionality of partial orbit spans from recurrences. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.SatakeEq

open scoped Pointwise
open Polynomial

variable {G E : Type*} [Group G] [AddCommGroup E] [Module ℂ E]
  (ρ : G →* Module.End ℂ E) (x : E)

def orbitSpan (s : Set G) : Submodule ℂ E :=
  Submodule.span ℂ ((fun g ↦ ρ g x) '' s)

def FiniteOrbit (s : Set G) : Prop := (orbitSpan ρ x s).FG


lemma mem_orbitSpan {s : Set G} {g} (hg : g ∈ s) : ρ g x ∈ orbitSpan ρ x s :=
  Submodule.subset_span ⟨g, hg, rfl⟩

namespace FiniteOrbit

variable {ρ x} {s t : Set G}

theorem finiteDimensional (h : FiniteOrbit ρ x s) :
    FiniteDimensional ℂ (orbitSpan ρ x s) := Module.Finite.iff_fg.mpr h

theorem of_mem {P : Submodule ℂ E} (h : P.FG) (hq : ∀ g ∈ s, ρ g x ∈ P) :
    FiniteOrbit ρ x s := by
  have := Module.Finite.iff_fg.mpr h
  exact Module.Finite.iff_fg.mp (Submodule.finiteDimensional_of_le
    (show orbitSpan ρ x s ≤ P from Submodule.span_le.mpr (by rintro _ ⟨g, hg, rfl⟩; exact hq g hg)))

theorem mono (h : FiniteOrbit ρ x s) (ht : t ⊆ s) : FiniteOrbit ρ x t :=
  of_mem h fun _ hg ↦ mem_orbitSpan ρ x (ht hg)

theorem finite (hs : s.Finite) : FiniteOrbit ρ x s :=
  Submodule.fg_def.mpr ⟨_, hs.image _, rfl⟩

theorem mul (hs : FiniteOrbit ρ x s) (ht : FiniteOrbit ρ x t)
    (h : ∀ a ∈ s, ∀ b ∈ t, Commute a b) :
    FiniteOrbit ρ x (s * t) := by
  obtain ⟨z, hz, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp ht
  choose g hg eg using fun i : z ↦ hz i.2
  let P i := (orbitSpan ρ x s).map (ρ (g i))
  apply of_mem (Submodule.fg_iSup P (fun i ↦ Submodule.FG.map _ hs))
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have e : orbitSpan ρ x t ≤ (iSup P).comap (ρ a) := by
    rw [orbitSpan, he]
    apply Submodule.span_le.mpr
    intro y hy
    let i : z := ⟨y, hy⟩
    change ρ a i ∈ iSup P
    rw [← eg, ← Module.End.mul_apply, ← map_mul, (h a ha _ (hg i)).eq,
      map_mul, Module.End.mul_apply]
    exact (le_iSup P i) ⟨_, mem_orbitSpan ρ x ha, rfl⟩
  rw [map_mul]
  exact e (mem_orbitSpan ρ x hb)

private lemma exists_invariant {T : Module.End ℂ E} {roots : Multiset ℂ}
    (h : aeval T (poly roots) x = 0) :
    ∃ P : Submodule ℂ E, P.FG ∧ x ∈ P ∧ P ≤ P.comap T := by
  induction roots using Multiset.induction_on generalizing x with
  | empty =>
    have hx : x = 0 := by simpa [poly] using h
    exact ⟨⊥, Submodule.fg_bot, hx, bot_le⟩
  | cons z roots ih =>
    have e : poly (z ::ₘ roots) = poly roots * (X - C z) := by
      rw [poly, poly, Multiset.map_cons, Multiset.prod_cons, mul_comm]
    rw [e, map_mul, map_sub, aeval_X, aeval_C, Module.End.mul_apply,
      LinearMap.sub_apply, Module.algebraMap_end_apply] at h
    obtain ⟨P, hp, hy, hi⟩ := ih h
    let Q := P ⊔ ℂ ∙ x
    have le : P ≤ Q := le_sup_left
    have hx : x ∈ Q := Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
    refine ⟨Q, hp.sup (Submodule.fg_span_singleton _), hx, sup_le ?_ ?_⟩
    · exact hi.trans (Submodule.comap_mono le)
    · apply (Submodule.span_singleton_le_iff_mem ..).mpr
      change T x ∈ Q
      exact sub_add_cancel (T x) (z • x) ▸ Q.add_mem (le hy) (Q.smul_mem z hx)

theorem of_recurrence {roots : Multiset ℂ} {g : G} (h : aeval (ρ g) (poly roots) x = 0) :
    FiniteOrbit ρ x (Subgroup.zpowers g) := by
  obtain ⟨P, hp, hx, hi⟩ := exists_invariant h
  have hfd := Module.Finite.iff_fg.mpr hp
  have h' (y : E) : ρ g⁻¹ (ρ g y) = y := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hinj : Function.Injective ((ρ g).restrict (p := P) (q := P) hi) := by
    intro x y e
    apply Subtype.ext
    have e' : ρ g x = ρ g y := congrArg Subtype.val e
    rw [← h' x, ← h' y, e']
  apply of_mem hp
  rintro _ ⟨k, rfl⟩
  change ρ (g ^ k) x ∈ P
  induction k using Int.induction_on with
  | zero => simpa using hx
  | succ n ih =>
    rw [add_comm, zpow_add, zpow_one, map_mul]
    exact hi ih
  | pred n ih =>
    obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hinj ⟨_, ih⟩
    have e : ρ g y = ρ (g ^ (-(n : ℤ))) x := congrArg Subtype.val hy
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, map_mul,
      Module.End.mul_apply, ← e, h']
    exact y.2

theorem zpowers_mul {a b : G}
    (ha : FiniteOrbit ρ x (Subgroup.zpowers a))
    (hb : FiniteOrbit ρ x (Subgroup.zpowers b))
    (h : Commute a b) : FiniteOrbit ρ x (Subgroup.zpowers (a * b)) := by
  have hm := ha.mul hb (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact (h.zpow_left i).zpow_right j)
  apply hm.mono
  rintro _ ⟨i, rfl⟩
  exact ⟨_, ⟨i, rfl⟩, _, ⟨i, rfl⟩, (h.mul_zpow i).symm⟩

end FiniteOrbit
end OAI.NumberTheory.Langlands.SatakeEq
