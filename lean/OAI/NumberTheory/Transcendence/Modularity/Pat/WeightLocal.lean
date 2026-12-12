module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.WeightInterpolate
import OAI.NumberTheory.Transcendence.Modularity.Pat.WeightProjector
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmFactor
import OAI.NumberTheory.Transcendence.Modularity.Aut.TwistZero

/-!
# Transfer through a local test

To prove that an element x of the Hub takes a specified value at
the distinguished entry, it suffices to check at the weight-two
points which pass a test passed at the distinguished entry. The
specified value can itself vary, given by the action of an arbitrary
local operator on the tested vectors.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local Filter Topology
open Nat (Primes)

namespace Pat.Weight

open GLq MonoidAlgebra

namespace Model

variable [Packets] [Lattice] {p q : Primes} {ρ : Res p} {e : Entry}
  {D : Systems} {r : GR GQ (Hub e ρ)} (h : Model D r) (hne : q ≠ p)

include h hne

lemma transfer_local
    (x : Hub e ρ) (z w : ℂ[GLq q])
    {U : Subgroup (GLq q)} (hU : U ≤ K q)
    {v : e.loc q} (hv : v ∈ (e.loc q).Fixed U) (hn : v ≠ 0)
    {c : ℂ} (hc : act (e.loc q) (point none x • z - w) v = c • v)
    (hf : ∀ f : TwoPt ρ, ∀ u ∈ (f.val.loc q).Fixed U,
      act (f.val.loc q) (point (some f) x • z - w) u = 0) :
    c = 0 := by
  have := e.gl_ai.nontrivial
  obtain ⟨i, hi⟩ := (e.hasFactor q).exists_injective
  refine transfer h.good h.residual x (push_local hne z) (push_local hne w)
    (U := U.map (GLAd.single q)) (v := i v) ?_ ?_ ?_ ?_ ?_
  · rintro b _ ⟨g, hg, rfl⟩
    have : q.val ≠ p.val := fun eq => hne (Subtype.ext eq)
    simpa [p.prop.factorization_pow, Finsupp.single_apply, this.symm]
      using hU hg
  · rw [← Rep.Fixed_pull]
    exact i.mem_Fixed hv
  · exact fun hi0 => hn (hi (hi0.trans (map_zero i).symm))
  · rw [← map_smul, ← map_sub, act_push]
    exact (i.map_asAlgebraHom _ v).symm.trans ((congrArg i hc).trans (map_smul ..))
  · intro f u hu
    have k := (two f.val).hasFactor q
    rw [two, Entry.mk_zero_loc] at k
    rw [← Rep.Fixed_pull] at hu
    rw [← map_smul, ← map_sub, act_push]
    exact (k.asAlgebraHom_eq_zero_iff _ u).mpr fun j => hf f _ (j.mem_Fixed hu)

lemma fixed
    (x : Hub e ρ) (w : ℂ[GLq q])
    {U : Subgroup (GLq q)} (hU : U ≤ K q)
    (hF : (e.loc q).Fixed U ≠ ⊥)
    {c : ℂ} (hc : ∀ v ∈ (e.loc q).Fixed U, act (e.loc q) w v = c • v)
    (hf : ∀ f : TwoPt ρ, (f.val.loc q).Fixed U ≠ ⊥ → ∀ u ∈ (f.val.loc q).Fixed U,
      act (f.val.loc q) w u = point (some f) x • u) :
    point none x = c := by
  obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hF
  refine sub_eq_zero.mp (h.transfer_local hne x 1 w hU hv hn ?_ ?_)
  · rw [map_sub, map_smul, map_one, LinearMap.sub_apply, hc v hv, sub_smul]
    rfl
  · intro f u hu
    by_cases hh : (f.val.loc q).Fixed U = ⊥
    · rw [hh, Submodule.mem_bot] at hu
      rw [hu, map_zero]
    rw [map_sub, map_smul, map_one, LinearMap.sub_apply, hf f hh u hu,
      LinearMap.smul_apply, Module.End.one_apply, sub_self]

variable {t : Test ℂ (GLq q)} (hle : t.H ≤ K q) (ht : 0 < t.mult (e.loc q))
include hle ht

lemma tested
    (x : Hub e ρ) (w : ℂ[GLq q]) {c : ℂ}
    (hc : ∀ (a : t.Hom (e.loc q)) v, act (e.loc q) w (a v) = c • a v)
    (hf : ∀ f : TwoPt ρ, 0 < t.mult (f.val.loc q) → ∀ (a : t.Hom (f.val.loc q)) v,
      act (f.val.loc q) w (a v) = point (some f) x • a v) :
    point none x = c := by
  obtain ⟨a, v, hv⟩ := (t.mult_pos_iff (e.hasFactor q).ai.adm).mp ht
  obtain ⟨z, hz, k⟩ := test_projector t v
  let Z := push t.H.subtype z
  refine sub_eq_zero.mp (h.transfer_local hne x Z (w*Z) (t.ker_le.trans hle)
    (t.hom_mem_fixed a v) hv ?_ ?_)
  · have he : act (e.loc q) Z (a v) = a v := by
      rw [act_push]
      exact (Rep.Hom'.map_asAlgebraHom a z v).symm.trans (congrArg a hz)
    rw [map_sub, map_smul, map_mul, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
      he, hc a v, sub_smul]
  · intro f u hu
    obtain ⟨b, hb⟩ := k _ _ hu
    have he : act (f.val.loc q) Z u = b v := by
      rw [act_push]
      exact hb.symm
    rw [map_sub, map_smul, map_mul, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
      he, sub_eq_zero]
    by_cases hz : b v = 0
    · rw [hz, map_zero, smul_zero]
    exact (hf f ((t.mult_pos_iff (f.val.hasFactor q).ai.adm).mpr ⟨b, v, hz⟩) b v).symm

lemma constant (x : Hub e ρ) {c : ℂ}
    (hf : ∀ f : TwoPt ρ, 0 < t.mult (f.val.loc q) → point (some f) x = c) :
    point none x = c := by
  refine h.tested hne hle ht x (c • 1) (fun _ _ => ?_) (fun f hm _ _ => ?_)
  · rw [map_smul, map_one]; rfl
  · rw [map_smul, map_one, hf f hm]; rfl

lemma witness : ∃ f : TwoPt ρ, 0 < t.mult (f.val.loc q) := by
  by_contra! hn
  have hh := h.constant hne hle ht 0 (c := 1) (fun f hf => ((hn f).not_gt hf).elim)
  exact zero_ne_one ((map_zero _).symm.trans hh)


end Model
end Pat.Weight
end OAI.NumberTheory.Transcendence.Modularity
