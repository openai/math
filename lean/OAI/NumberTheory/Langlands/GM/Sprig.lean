module

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import OAI.NumberTheory.Langlands.GM.Ignite

/-!
# Eigenflame module
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}

namespace Shape
variable (s : Shape ι J) {v : J → ℂ} {U : Submodule ℂ (J → ℂ)} {w μ : Weight G}


variable {s} {a : (Matrix ι ι ℂ)ˣ} {θ : Whirl G}
local notation "H" => idComp ℂ G

private lemma stable_gen (gen : H ⊔ Subgroup.zpowers a = G) (hs : s.Stable H U)
    (ha : ∀ y ∈ U, s.play a y ∈ U) : s.Stable G U := by
  let T : Subgroup Aˣ := {
    carrier := {g | ∀ y ∈ U, s.play g y ∈ U}
    one_mem' := by simp
    mul_mem' hx hy z hz := by rw [s.play_mul]; exact hx _ (hy _ hz)
    inv_mem' {g} hg y hy := by
      let f : Module.End ℂ U := (s.play g).restrict hg
      have inj : Function.Injective f :=
        fun _ _ e => Subtype.ext (s.play_injective g (congrArg Subtype.val e))
      obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective inj (⟨y,hy⟩ : U)
      have : s.play g z.val = y := congrArg Subtype.val hz
      rw [← this,s.play_inv]
      exact z.prop }
  have h : G ≤ T := by
    rw [← gen]
    exact sup_le (fun _ hg => hs _ hg) (Subgroup.zpowers_le.mpr ha)
  exact fun _ hg => h hg

lemma eigenflame (ha : Steady a θ) (he : θ w = w)
    (hv : s.Flame w v) (hne : v ≠ 0) :
    ∃ x, s.Flame w x ∧ x ≠ 0 ∧ ∃ z : ℂ, z ≠ 0 ∧ s.play a x = z • x := by
  let U := s.embers w
  have : Nontrivial U := ⟨⟨⟨v,hv⟩,0,fun e => hne (congrArg Subtype.val e)⟩⟩
  let f : Module.End ℂ U := (s.play a).restrict (by
    intro y hy
    exact show s.Flame w _ from he ▸ (mem_embers.mp hy).rotate ha)
  obtain ⟨z,hz⟩ := f.exists_eigenvalue
  obtain ⟨x,hx⟩ := hz.exists_hasEigenvector
  have e : s.play a x.val = z • x.val := congrArg Subtype.val hx.apply_eq_smul
  have ne : x.val ≠ 0 := fun h => hx.2 (Subtype.ext h)
  refine ⟨x.val,x.prop,ne,z,fun he => ne (s.play_injective a ?_), e⟩
  rw [e,he,zero_smul,map_zero]

lemma eigen_stable (ha : a ∈ G) (gen : H ⊔ Subgroup.zpowers a = G)
    {z : ℂ} (he : s.play a v = z • v) :
    s.Stable G (s.span H {v}) := by
  have st := s.stable_span H {v}
  apply stable_gen gen st
  suffices s.span H {v} ≤ (s.span H {v}).comap (s.play a) from fun _ hy => this hy
  apply span_le
  intro g hg x hx
  have : x = v := hx
  subst x
  change s.play a (s.play g v) ∈ s.span H {v}
  rw [← s.play_mul, show a*g = a*g*a⁻¹*a by group, s.play_mul,he]
  exact st _ ((Subgroup.mem_normalizer_iff.mp (le_normalizer_idComp ha) g).mp hg)
    _ ((s.span H {v}).smul_mem _ (s.mem_span _ (Set.mem_singleton _)))
