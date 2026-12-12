module

public import OAI.NumberTheory.Transcendence.Geo.SA.BettiData
public import OAI.NumberTheory.Transcendence.Eff.VectorMap
public import OAI.NumberTheory.Transcendence.Eff.Nonuniform
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.Noetherian.Basic

/-! # Effective data on finitely generated abelian groups

Canonical source: integral Betti cohomology. Semidecide bijectivity:
check surjectivity on generators, ranks, injectivity on torsion.
-/

public section

open Module Function

namespace OAI.NumberTheory.Transcendence.Effective.abData



section
variable {M : Type*} {N : Type*} [AddCommGroup M] [AddCommGroup N]

lemma fg [ERep M] (h : Can (abData M)) : AddGroup.FG M := by
  have : Can (abGens M) := by eff
  obtain ⟨l,hl,-⟩ := can_eFind_iff.mp this
  exact AddGroup.fg_iff.mpr ⟨_,hl,List.finite_toSet _⟩

private lemma surj_iff (f : M →+ N) {l : List N}
    (hl : AddSubgroup.closure {x | x ∈ l} = ⊤) :
    Surjective f ↔ ∀ x ∈ l, ∃ y, f y = x := by
  refine ⟨fun h x _ => h x, fun h => ?_⟩
  have : ⊤ ≤ f.range := hl ▸ (AddSubgroup.closure_le _).mpr (fun x => h x)
  exact fun _ => this trivial

private lemma bij_iff [AddGroup.FG M] (f : M →ₗ[ℤ] N) :
    Bijective f ↔ Surjective f ∧ finrank ℤ M = finrank ℤ N ∧
      ∀ x : AddCommGroup.torsion M, f x = 0 → x.val = 0 := by
  refine ⟨fun h => ⟨h.2, (LinearEquiv.ofBijective f h).finrank_eq, fun x hx =>
    h.1 (hx.trans (map_zero _).symm)⟩, ?_⟩
  rintro ⟨hs,he,ht⟩
  have hz := f.ker.finrank_quotient_add_finrank
  rw [(f.quotKerEquivOfSurjective hs).finrank_eq, he] at hz
  have hk : finrank ℤ f.ker = 0 := by omega
  refine ⟨LinearMap.ker_eq_bot.mp ?_,hs⟩
  refine bot_unique ?_
  intro x hx
  change x = 0
  obtain ⟨n,hn,h0⟩ := Module.finrank_eq_zero_iff.mp hk ⟨x,hx⟩
  refine ht ⟨x,?_⟩ hx
  rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_zsmul_eq_zero]
  exact ⟨n,hn, congrArg Subtype.val h0⟩

end

local macro "GROUP " Ms:ident+ ", " t:term : term =>
  Ms.foldrM (init := t) fun M t =>
    `(ALL ($M:ident : Type*) [AddCommGroup $M] [ERep $M], $t)

lemma semi_surj :
    Can (GROUP M N, enumerate M ⟶ₑ abGens N ⟶ₑ semiEqE N ⟶ₑ
      INPUT f : M →+ N, semi (Surjective f)) := by
  eff_intro' M N +_ +gens f
  eff_obtain l hl := gens
  rw [surj_iff f hl]
  eff

private lemma semi_z :
    Can (GROUP M N, abData M ⟶ₑ abData N ⟶ₑ INPUT f : M →ₗ[ℤ] N, semi (Bijective f)) := by
  eff_intro' M N +hm f
  have := fg hm.can
  rw [bij_iff]
  eff_have : semi (Surjective f)
  · eff_change semi (Surjective f.toAddMonoidHom)
    eff [semi_surj]
  eff

lemma semi_bij :
    Can (GROUP M N, abData M ⟶ₑ abData N ⟶ₑ INPUT f : M →+ N, semi (Bijective f)) := by
  eff_intro' M N (f,hf)
  eff_apply semi_z M N f.toIntLinearMap
  · eff
  · eff
  · eff_apply hf

/-- An `eff` rule for ℤ-linear maps. -/
@[effect] lemma semi_bij_linear :
    Can (GROUP M N, abData M ⟶ₑ abData N ⟶ₑ ALL [Module ℤ M] [Module ℤ N],
      INPUT f : M →ₗ[ℤ] N, semi (Bijective f)) := by
  eff_intro' M N f
  eff_apply semi_bij M N f.toAddMonoidHom
  all_goals eff

/-! ## Transport -/

lemma gens_map :
    Can (GROUP M N, abGens M ⟶ₑ INPUT f : M →+ N,
      ALL _ : Surjective f, abGens N) := by
  eff_intro' M N +h f hf
  eff_obtain l hl := h
  eff_use l.map f
  · eff
  · have he : {x | x ∈ l.map f} = f '' {x | x ∈ l} := by ext; simp
    rw [he, ← f.map_closure, hl, AddSubgroup.map_top_of_surjective _ hf]

private lemma torsion_map {M : Type*} {N : Type*} [AddCommGroup M] [AddCommGroup N]
    (e : M ≃+ N) (x : AddCommGroup.torsion M) :
    e x ∈ AddCommGroup.torsion N := by
  obtain ⟨n,hn,h0⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp
    ((AddCommGroup.mem_torsion _).mp x.property)
  rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_zsmul_eq_zero]
  exact ⟨n,hn, by rw [← map_zsmul, h0, map_zero]⟩

lemma of_equiv : Can (GROUP M N, INPUT _ : M ≃+ N, abData M ⟶ₑ abData N) := by
  eff_intro' M N e +_
  eff_split
  · eff_split
    · eff_split
      · rw [← map_zero e]
        eff
      · eff_intro x y
        eff_via e (e.symm x + e.symm y)
        · eff
        · simp
    · eff_intro x
      eff_via e (-e.symm x)
      · eff
      · simp
  eff_split
  · eff_intro x y
    rw [← e.symm.injective.eq_iff]
    eff
  eff_split
  · eff_apply can_enum_surj M N e e.surjective <;> eff
  eff_split
  · rw [← (e.toIntLinearEquiv : M ≃ₗ[ℤ] N).finrank_eq]
    eff
  eff_split
  · eff_apply can_listAll_surj (AddCommGroup.torsion M) (AddCommGroup.torsion N)
      (fun x => ⟨_,torsion_map e x⟩)
    · intro y
      exact ⟨⟨_, torsion_map e.symm y⟩, Subtype.ext (e.apply_symm_apply _)⟩
    all_goals eff
  · eff_apply gens_map M N e.toAddMonoidHom e.surjective <;> eff

end OAI.NumberTheory.Transcendence.Effective.abData
