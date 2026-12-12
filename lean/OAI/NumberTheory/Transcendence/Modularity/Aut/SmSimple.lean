module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmSub
import Mathlib.RepresentationTheory.Maschke

/-!
# Irreducibility and semisimplicity

API for `Rep`, largely transporting the Mathlib simple-module library
through `Representation.asModule`. Over an arbitrary field, heterogeneous universes.

-/

@[expose] public section
noncomputable section

open Function
open scoped MonoidAlgebra

namespace Rep

universe u

variable {R G H : Type*} [Field R] [Group G] [Group H]
  {π : Rep.{u} R G} {σ : Rep R G} {τ : Rep R G}

/-! ## Transport -/

theorem isIrred_iff_simple : π.IsIrred ↔ IsSimpleModule R[G] π.ρ.asModule :=
  π.ρ.irreducible_iff_isSimpleModule_asModule

theorem isSS_iff_semisimple : π.IsSS ↔ IsSemisimpleModule R[G] π.ρ.asModule :=
  π.ρ.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule

def Equiv'.asModule (e : π.Equiv' σ) : π.ρ.asModule ≃ₗ[R[G]] σ.ρ.asModule :=
  .ofBijective (π.asModuleHom _ e.hom') e.bijective

def ofModuleEquiv (e : π.ρ.asModule ≃ₗ[R[G]] σ.ρ.asModule) : π.Equiv' σ :=
  ((π.asModuleHom _).symm e.toLinearMap).ofBijective' e.bijective

theorem isEquiv_iff_asModule : π.IsEquiv σ ↔ Nonempty (π.ρ.asModule ≃ₗ[R[G]] σ.ρ.asModule) :=
  ⟨fun ⟨e⟩ => ⟨e.asModule⟩, fun ⟨e⟩ => ⟨ofModuleEquiv e⟩⟩

/-- The identity on underlying types. -/
def Sub.asModuleEquiv (W : π.Sub) : W.rep.ρ.asModule ≃ₗ[R[G]] W.asSubmodule where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := Subtype.ext (W.subtype.map_asAlgebraHom a x)

/-- The identity on underlying types. -/
def dsumAsModule {ι : Type*} (P : ι → Rep R G) :
    (dsum P).ρ.asModule ≃ₗ[R[G]] Π₀ i, (P i).ρ.asModule where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := DFinsupp.ext fun i => (dsumProj P i).map_asAlgebraHom a x

abbrev ofModuleSub (π : Rep R G) (S : Submodule R[G] π.ρ.asModule) : π.Sub :=
  .ofSubmodule' S

def ofModuleSubEquiv (π : Rep R G) (S : Submodule R[G] π.ρ.asModule) :
    (π.ofModuleSub S).rep.ρ.asModule ≃ₗ[R[G]] S :=
  (π.ofModuleSub S).asModuleEquiv

theorem Sub.irred_iff (W : π.Sub) : W.rep.IsIrred ↔ IsSimpleModule R[G] W.asSubmodule :=
  isIrred_iff_simple.trans W.asModuleEquiv.isSimpleModule_iff

theorem IsEquiv.irred_iff (e : π.IsEquiv σ) : π.IsIrred ↔ σ.IsIrred := by
  rw [isIrred_iff_simple, isIrred_iff_simple]
  exact e.equiv.asModule.isSimpleModule_iff

theorem IsEquiv.ss_iff (e : π.IsEquiv σ) : π.IsSS ↔ σ.IsSS := by
  rw [isSS_iff_semisimple, isSS_iff_semisimple]
  exact e.equiv.asModule.isSemisimpleModule_iff

theorem isIrred_pull_iff {i : H →* G} (hi : Surjective i) :
    (π.pull i).IsIrred ↔ π.IsIrred :=
  (π.subPullIso hi).isSimpleOrder_iff.symm

theorem isIrred_twist_iff (χ : G →* R) : (π.twist χ).IsIrred ↔ π.IsIrred :=
  (π.subTwistIso χ).isSimpleOrder_iff.symm

theorem isSS_pull_iff {i : H →* G} (hi : Surjective i) :
    (π.pull i).IsSS ↔ π.IsSS :=
  (π.subPullIso hi).complementedLattice_iff.symm

theorem isSS_twist_iff (χ : G →* R) : (π.twist χ).IsSS ↔ π.IsSS :=
  (π.subTwistIso χ).complementedLattice_iff.symm

/-! ## Irreducible -/

theorem Sub.irred_iff_isAtom (W : π.Sub) : W.rep.IsIrred ↔ IsAtom W := by
  rw [irred_iff, isSimpleModule_iff_isAtom]
  exact Subrepresentation.subrepresentationSubmoduleOrderIso.isAtom_iff W

namespace IsIrred

theorem mk [Nontrivial π] (h : ∀ W : π.Sub, W = ⊥ ∨ W = ⊤) : π.IsIrred := by
  have : Nontrivial π.Sub := ⟨⊥, ⊤, fun e =>
    bot_ne_top (α := Submodule R π) (congrArg Subrepresentation.toSubmodule e)⟩
  exact ⟨h⟩

theorem of_cyclic [Nontrivial π] (h : ∀ x : π, x ≠ 0 → π.cyclic x = ⊤) : π.IsIrred := by
  apply mk
  intro W
  refine or_iff_not_imp_left.mpr fun hW => ?_
  have := W.nontrivial_iff.mpr hW
  obtain ⟨x, hx⟩ := exists_ne (0 : W.rep)
  exact top_unique (h x (fun e => hx (Subtype.ext e)) ▸ cyclic_le.mpr x.2)

theorem of_finrank_one (h : Module.finrank R π = 1) : π.IsIrred := by
  have := Module.nontrivial_of_finrank_pos (zero_lt_one.trans_eq h.symm)
  refine of_cyclic fun x hx => top_unique fun y _ => ?_
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' x hx).mp h y
  exact (π.cyclic x).smul_mem c (π.mem_cyclic x)

variable (hp : π.IsIrred)
include hp

theorem of_isEquiv (e : π.IsEquiv σ) : σ.IsIrred := e.irred_iff.mp hp

theorem pull {i : H →* G} (hi : Surjective i) : (π.pull i).IsIrred :=
  (isIrred_pull_iff hi).mpr hp

theorem twist (χ : G →* R) : (π.twist χ).IsIrred :=
  (isIrred_twist_iff χ).mpr hp

theorem nontrivial : Nontrivial π :=
  have := isIrred_iff_simple.mp hp
  IsSimpleModule.nontrivial R[G] π.ρ.asModule

theorem ss : π.IsSS :=
  have := isIrred_iff_simple.mp hp
  isSS_iff_semisimple.mpr inferInstance

theorem bot_or_top (W : π.Sub) : W = ⊥ ∨ W = ⊤ :=
  have : IsSimpleOrder π.Sub := hp
  eq_bot_or_eq_top W

theorem eq_top {W : π.Sub} (hW : W ≠ ⊥) : W = ⊤ :=
  (hp.bot_or_top W).resolve_left hW

theorem cyclic_eq_top {x : π} (hx : x ≠ 0) : π.cyclic x = ⊤ :=
  hp.eq_top (mt cyclic_eq_bot.mp hx)

theorem cyclic_span {x : π} (hx : x ≠ 0) :
    Submodule.span R (Set.range fun g => π.ρ g x) = ⊤ := by
  rw [← cyclic_toSubmodule, hp.cyclic_eq_top hx]
  rfl

theorem injective {f : π.Hom' σ} (hf : f ≠ 0) : Injective f :=
  have : π.ρ.IsIrreducible := hp
  (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf

theorem surjective {f : σ.Hom' π} (hf : f ≠ 0) : Surjective f :=
  f.range'_eq_top.mp (hp.eq_top (mt f.range'_eq_bot.mp hf))

theorem bijective (hs : σ.IsIrred) {f : π.Hom' σ} (hf : f ≠ 0) : Bijective f :=
  ⟨hp.injective hf, hs.surjective hf⟩

theorem isEquiv (hs : σ.IsIrred) {f : π.Hom' σ} (hf : f ≠ 0) : π.IsEquiv σ :=
  ⟨f.ofBijective' (hp.bijective hs hf)⟩

theorem eq_zero (hs : σ.IsIrred) (h : ¬ π.IsEquiv σ) (f : π.Hom' σ) : f = 0 :=
  not_ne_iff.mp (mt (hp.isEquiv hs) h)

theorem of_injective [Nontrivial σ] (f : σ.Hom' π) (hf : Injective f) : σ.IsIrred :=
  hp.of_isEquiv (f.ofBijective' ⟨hf, hp.surjective (f.ne_zero hf)⟩).isEquiv.symm

theorem range' {f : π.Hom' σ} (hf : f ≠ 0) : f.range'.rep.IsIrred :=
  hp.of_isEquiv (f.equivRange (hp.injective hf)).isEquiv

theorem nontrivial_hom_iff (hs : σ.IsIrred) : Nontrivial (π.Hom' σ) ↔ π.IsEquiv σ :=
  ⟨fun _ => (exists_ne (0 : π.Hom' σ)).elim fun _ hf => hp.isEquiv hs hf,
    fun ⟨e⟩ =>
      have := hp.nontrivial
      ⟨e.hom', 0, e.hom'.ne_zero e.injective⟩⟩

theorem eval_injective {x : π} (hx : x ≠ 0) : Injective (π.evalHom σ x) :=
  (injective_iff_map_eq_zero _).mpr fun f hf =>
    f.eq_zero_of_cyclic (hp.cyclic_eq_top hx) hf

theorem hom_ext {f g : π.Hom' σ} {x : π} (hx : x ≠ 0) (h : f x = g x) : f = g :=
  hp.eval_injective hx h

end IsIrred

/-! ## Semisimple -/

namespace IsSS

variable (hp : π.IsSS)
include hp

theorem of_isEquiv (e : π.IsEquiv σ) : σ.IsSS := e.ss_iff.mp hp

theorem pull {i : H →* G} (hi : Surjective i) : (π.pull i).IsSS :=
  (isSS_pull_iff hi).mpr hp

theorem twist (χ : G →* R) : (π.twist χ).IsSS :=
  (isSS_twist_iff χ).mpr hp

theorem of_injective (f : σ.Hom' π) (hf : Injective f) : σ.IsSS :=
  have := isSS_iff_semisimple.mp hp
  isSS_iff_semisimple.mpr (IsSemisimpleModule.of_injective (σ.asModuleHom π f) hf)

theorem of_surjective (f : π.Hom' σ) (hf : Surjective f) : σ.IsSS :=
  have := isSS_iff_semisimple.mp hp
  isSS_iff_semisimple.mpr (IsSemisimpleModule.of_surjective (π.asModuleHom σ f) hf)

theorem sub (W : π.Sub) : W.rep.IsSS :=
  hp.of_injective W.subtype W.subtype_injective

theorem quot (W : π.Sub) : W.quot.IsSS :=
  hp.of_surjective W.mkQ W.mkQ_surjective

theorem range' (f : π.Hom' σ) : f.range'.rep.IsSS :=
  hp.of_surjective f.rangeRestrict f.rangeRestrict_surjective

theorem exists_compl (W : π.Sub) : ∃ W', IsCompl W W' :=
  have : ComplementedLattice π.Sub := hp
  exists_isCompl W

theorem extend (f : σ.Hom' π) (hf : Injective f) (g : σ.Hom' τ) :
    ∃ k : π.Hom' τ, ∀ x, k (f x) = g x := by
  have := isSS_iff_semisimple.mp hp
  obtain ⟨k, hk⟩ := IsSemisimpleModule.extension_property
    (σ.asModuleHom π f) hf (σ.asModuleHom τ g)
  exact ⟨(π.asModuleHom τ).symm k, fun x => DFunLike.congr_fun hk x⟩

theorem lift (f : π.Hom' σ) (hf : Surjective f) (g : τ.Hom' σ) :
    ∃ k : τ.Hom' π, ∀ x, f (k x) = g x := by
  have := isSS_iff_semisimple.mp hp
  obtain ⟨k, hk⟩ := IsSemisimpleModule.lifting_property
    (π.asModuleHom σ f) hf (τ.asModuleHom σ g)
  exact ⟨(τ.asModuleHom π).symm k, fun x => DFunLike.congr_fun hk x⟩

theorem retract (f : σ.Hom' π) (hf : Injective f) : ∃ k : π.Hom' σ, LeftInverse k f :=
  hp.extend f hf (.id' σ)

theorem split (f : π.Hom' σ) (hf : Surjective f) : ∃ k : σ.Hom' π, RightInverse k f :=
  hp.lift f hf (.id' σ)

/-- Generalized inverse of any intertwiner between semisimple representations. -/
theorem sections (hs : σ.IsSS) (f : π.Hom' σ) :
    ∃ g : σ.Hom' π, ∀ y ∈ f.range', f (g y) = y := by
  obtain ⟨r, hr⟩ := hs.retract f.range'.subtype f.range'.subtype_injective
  obtain ⟨s, hs⟩ := hp.split f.rangeRestrict f.rangeRestrict_surjective
  refine ⟨s.comp' r, fun y hy => ?_⟩
  exact congrArg Subtype.val ((hs (r y)).trans (hr ⟨y, hy⟩))

/-- A simple subrepresentation exists when nonzero. -/
theorem exists_sub [Nontrivial π] : ∃ W : π.Sub, W.rep.IsIrred := by
  have := isSS_iff_semisimple.mp hp
  have : Nontrivial π.ρ.asModule := inferInstanceAs (Nontrivial π)
  obtain ⟨W, hW⟩ := IsSemisimpleModule.exists_simple_submodule R[G] π.ρ.asModule
  exact ⟨π.ofModuleSub W, (π.ofModuleSub W).irred_iff.mpr hW⟩

/-- Decomposition as a direct sum of irreducibles. -/
theorem decompose : ∃ (ι : Type u) (P : ι → Rep.{u} R G),
    (∀ i, (P i).IsIrred) ∧ π.IsEquiv (dsum P) := by
  have := isSS_iff_semisimple.mp hp
  obtain ⟨s, e, -, h⟩ := IsSemisimpleModule.exists_linearEquiv_dfinsupp R[G] π.ρ.asModule
  let P (i : s) := (π.ofModuleSub i).rep
  refine ⟨s, P, fun i => (π.ofModuleSub i).irred_iff.mpr (h i), ?_⟩
  exact isEquiv_iff_asModule.mpr
    ⟨e.trans (((DFinsupp.mapRange.linearEquiv
      (fun i : s => π.ofModuleSubEquiv i)).symm).trans (dsumAsModule P).symm)⟩

omit hp

theorem dsum {ι : Type*} {P : ι → Rep R G} (hp : ∀ i, (P i).IsSS) : (dsum P).IsSS := by
  have hP (i : ι) := isSS_iff_semisimple.mp (hp i)
  rw [isSS_iff_semisimple, (dsumAsModule P).isSemisimpleModule_iff]
  infer_instance

theorem of_span {ι : Type*} {P : ι → Rep R G} (hp : ∀ i, (P i).IsSS)
    (f : ∀ i, (P i).Hom' π) (h : (⨆ i, (f i).range') = ⊤) : π.IsSS := by
  classical
  exact (dsum hp).of_surjective _ ((surjective_dsumLift_iff P f).mpr h)

theorem of_iSup {ι : Type*} {W : ι → π.Sub} (hW : ∀ i, (W i).rep.IsSS)
    (h : (⨆ i, W i) = ⊤) : π.IsSS :=
  of_span hW (fun i => (W i).subtype) (by simpa only [Sub.range'_subtype] using h)

theorem of_cyclic (h : ∀ x, (π.cyclic x).rep.IsSS) : π.IsSS :=
  of_iSup h (iSup_cyclic π)

theorem of_subsingleton [Subsingleton π] : π.IsSS := by
  apply of_iSup (W := Empty.elim) (fun i => i.elim)
  exact top_unique fun x _ => by rw [Subsingleton.elim x 0]; exact Subrepresentation.zero_mem _

include hp

/-- Each vector recovered by finitely many projections through irreducibles. -/
theorem decompose_vec (x : π) :
    ∃ (ι : Type u) (_ : Fintype ι) (P : ι → Rep.{u} R G)
      (f : ∀ i, (P i).Hom' π) (g : ∀ i, π.Hom' (P i)),
      (∀ i, (P i).IsIrred) ∧ (∀ i, LeftInverse (g i) (f i)) ∧ ∑ i, f i (g i x) = x := by
  classical
  obtain ⟨ι, P, hP, e⟩ := hp.decompose
  obtain ⟨e⟩ := e
  let s := DFinsupp.support (e x)
  refine ⟨s, inferInstance, fun i => P i, fun i => e.symm'.hom'.comp' (dsumIn P i),
    fun i => (dsumProj P i).comp' e.hom', fun i => hP i, fun i y => ?_, ?_⟩
  · change dsumProj P i (e (e.symm' (dsumIn P i y))) = y
    rw [e.apply_symm'_apply, dsumProj_In]
  · change ∑ i ∈ s.attach, e.symm' (dsumIn P i (dsumProj P i (e x))) = x
    rw [← map_sum, Finset.sum_attach s (fun i => dsumIn P i (dsumProj P i (e x))),
      dsum_sum_support, e.symm'_apply_apply]

/-- To show two vectors equal, project into irreducibles. -/
theorem ext {x y : π}
    (h : ∀ (τ : Rep.{u} R G), τ.IsIrred → ∀ f : π.Hom' τ, f x = f y) : x = y := by
  obtain ⟨ι, P, hP, e⟩ := hp.decompose
  obtain ⟨e⟩ := e
  exact e.injective (dsum_ext _ fun i => h _ (hP i) ((dsumProj P i).comp' e.hom'))

theorem span : (⨆ (W : π.Sub) (_ : W.rep.IsIrred), W) = ⊤ := by
  refine top_unique fun x _ => ?_
  obtain ⟨ι, _, P, f, g, hP, h, hx⟩ := hp.decompose_vec x
  let U := ⨆ (W : π.Sub) (_ : W.rep.IsIrred), W
  rw [← hx]
  refine U.toSubmodule.sum_mem fun i _ => ?_
  have hle : (f i).range' ≤ U := le_iSup₂_of_le _ ((hP i).of_isEquiv
    ((f i).equivRange (h i).injective).isEquiv) le_rfl
  exact hle ⟨_, rfl⟩

/-- To show a vector property, handle irreducible summands and closure under addition. -/
@[elab_as_elim]
theorem induction {motive : π → Prop} (x : π)
    (irred : ∀ W : π.Sub, W.rep.IsIrred → ∀ x ∈ W, motive x)
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  have hx := hp.span.ge (Subrepresentation.mem_top (ρ := π.ρ) (x := x))
  induction hx using Subrepresentation.iSup_induction with
  | mem W y hy =>
    induction hy using Subrepresentation.iSup_induction with
    | mem h _ h' => exact irred W h _ h'
    | zero => exact zero
    | add _ _ _ _ hy hz => exact add _ _ hy hz
  | zero => exact zero
  | add _ _ _ _ hy hz => exact add _ _ hy hz

theorem linearMap_ext {V : Type*} [AddCommMonoid V] [Module R V] (a b : π →ₗ[R] V)
    (h : ∀ (τ : Rep.{u} R G), τ.IsIrred → ∀ f : τ.Hom' π, ∀ x, a (f x) = b (f x)) : a = b := by
  refine LinearMap.ext fun x => ?_
  induction x using hp.induction with
  | irred W hirr x hx => exact h W.rep hirr W.subtype ⟨x, hx⟩
  | zero => rw [map_zero, map_zero]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

theorem injective (f : π.Hom' σ)
    (h : ∀ (τ : Rep.{u} R G), τ.IsIrred → ∀ g : τ.Hom' π, f.comp' g = 0 → g = 0) :
    Injective f := by
  rw [← f.ker'_eq_bot, ← f.ker'.subsingleton_iff]
  by_contra! hn
  obtain ⟨W, hW⟩ := (hp.sub f.ker').exists_sub
  have := hW.nontrivial
  exact (f.ker'.subtype.comp' W.subtype).ne_zero
    (f.ker'.subtype_injective.comp W.subtype_injective)
    (h W.rep hW _ (DFunLike.ext _ _ fun x => (W.subtype x).2))

theorem surjective (f : σ.Hom' π)
    (h : ∀ (τ : Rep.{u} R G), τ.IsIrred → ∀ g : τ.Hom' π, ∃ k : τ.Hom' σ, f.comp' k = g) :
    Surjective f := by
  intro x
  induction x using hp.induction with
  | irred W hW x hx =>
    obtain ⟨k, hk⟩ := h W.rep hW W.subtype
    exact ⟨_, DFunLike.congr_fun hk ⟨x, hx⟩⟩
  | zero => exact ⟨_, map_zero _⟩
  | add _ _ hx hy =>
    obtain ⟨_, rfl⟩ := hx
    obtain ⟨_, rfl⟩ := hy
    exact ⟨_, map_add ..⟩

theorem bijective {σ : Rep.{u} R G} (hs : σ.IsSS) (f : π.Hom' σ)
    (h : ∀ τ : Rep.{u} R G, τ.IsIrred → Bijective (τ.compHom π σ f)) :
    Bijective f :=
  ⟨hp.injective f fun τ ht _ hg => (h τ ht).1 (hg.trans (map_zero _).symm),
    hs.surjective f fun τ ht => (h τ ht).2⟩

end IsSS

theorem isSS_iff_decompose : π.IsSS ↔ ∃ (ι : Type u) (P : ι → Rep.{u} R G),
    (∀ i, (P i).IsIrred) ∧ π.IsEquiv (dsum P) :=
  ⟨IsSS.decompose, fun ⟨_, _, h, e⟩ => e.ss_iff.mpr (.dsum fun i => (h i).ss)⟩

/-! ## Compact Maschke -/

/-- Finite quotient Maschke, cf. `OAI.NumberTheory.Transcendence.Arith.Artin` (finite-dimensional setting). -/
theorem IsSS.of_ker_index (h : (π.ρ.ker.index : R) ≠ 0) : π.IsSS := by
  have : π.ρ.ker.FiniteIndex := ⟨fun e => h (by rw [e, Nat.cast_zero])⟩
  let : NeZero (Nat.card (G ⧸ π.ρ.ker) : R) := ⟨h⟩
  let : Representation.IsTrivial (π.ρ.comp π.ρ.ker.subtype) := ⟨fun g => g.2⟩
  let Q : Rep R (G ⧸ π.ρ.ker) := .of (π.ρ.ofQuotient _)
  have hQ : Q.IsSS := inferInstanceAs Q.ρ.IsSemisimpleRepresentation
  exact hQ.pull (QuotientGroup.mk'_surjective _)

section
variable [CharZero R] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Any smooth representation of a compact group in characteristic zero is
semisimple: on every cyclic piece the action factors through a finite group. -/
theorem IsSmooth.ss [CompactSpace G] (hp : π.IsSmooth) : π.IsSS := by
  refine .of_cyclic fun x => ?_
  let P := (π.cyclic x).rep
  have := hp.finite_cyclic x
  have hlc : IsLocallyConstant P.ρ := (hp.sub _).lc_of_finite
  have := P.ρ.ker.quotient_finite_of_isOpen (hlc {1})
  exact IsSS.of_ker_index (π := P)
    (Nat.cast_ne_zero.mpr (Nat.card_pos_iff.mpr ⟨inferInstance, inferInstance⟩).ne')

theorem IsSmooth.ss_res (hp : π.IsSmooth) {K : Subgroup G} (hK : IsCompact (K : Set G)) :
    (π.res' K).IsSS :=
  have := isCompact_iff_compactSpace.mp hK
  (hp.res' _).ss

end

/-! ## Admissible irreducibles -/

variable [TopologicalSpace G]

theorem IsEquiv.ai_iff (e : π.IsEquiv σ) : π.IsAI ↔ σ.IsAI :=
  ⟨fun h => ⟨e.adm_iff.mp h.adm, e.irred_iff.mp h.irred⟩,
    fun h => ⟨e.adm_iff.mpr h.adm, e.irred_iff.mpr h.irred⟩⟩

namespace IsAI

variable (hp : π.IsAI)
include hp

theorem of_isEquiv (e : π.IsEquiv σ) : σ.IsAI := e.ai_iff.mp hp

theorem pull [TopologicalSpace H] {i : H →* G} (hi : Continuous i)
    (ho : IsOpenMap i) (hs : Surjective i) : (π.pull i).IsAI :=
  ⟨hp.adm.pull hi ho, hp.irred.pull hs⟩

theorem pullEquiv [TopologicalSpace H] (e : H ≃ₜ* G) : (π.pull (e.toMulEquiv : H →* G)).IsAI :=
  hp.pull e.continuous e.toHomeomorph.isOpenMap e.surjective

theorem twist {χ : G →* R} (hχ : IsLocallyConstant χ) : (π.twist χ).IsAI :=
  ⟨hp.adm.twist hχ, hp.irred.twist _⟩

theorem nontrivial : Nontrivial π := hp.irred.nontrivial

theorem ss : π.IsSS := hp.irred.ss

end IsAI

theorem IsAdm.ai (hs : σ.IsAdm) (hp : π.IsIrred) {f : π.Hom' σ} (hf : f ≠ 0) : π.IsAI :=
  ⟨hs.of_injective f (hp.injective hf), hp⟩

variable [IsTopologicalGroup G]

theorem IsAdm.finite_hom (hs : σ.IsAdm) (hp : π.IsIrred) : Module.Finite R (π.Hom' σ) := by
  cases subsingleton_or_nontrivial (π.Hom' σ)
  · infer_instance
  obtain ⟨f, hf⟩ := exists_ne (0 : π.Hom' σ)
  have h := hs.ai hp hf
  have := hp.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : π)
  let K := π.stab x
  have hfix : x ∈ π.Fixed K := le_stab.mp le_rfl
  have := hs.finite K (h.smooth.stab_isOpen x)
  exact Module.Finite.of_injective
    ((π.evalHom σ x).codRestrict (σ.Fixed K) (fun g => g.mem_Fixed hfix))
    (fun _ _ e => hp.eval_injective hx (congrArg Subtype.val e))

namespace IsAI

variable [IsAlgClosed R] (hp : π.IsAI)
include hp

/-- Schur's lemma: scalar endomorphisms. -/
theorem bijective_scalar : Bijective (algebraMap R (π.Hom' π)) := by
  let e := Representation.IntertwiningMap.equivAlgEnd π.ρ
  have := hp.adm.finite_hom hp.irred
  have := Module.Finite.equiv e.toLinearEquiv
  have := isIrred_iff_simple.mp hp.irred
  apply (Bijective.of_comp_iff' e.bijective _).mp
  simp only [Function.comp_def, AlgEquiv.commutes]
  classical
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

theorem schur (f : π.Hom' π) : ∃ c : R, f = c • Hom'.id' π :=
  let ⟨c, hc⟩ := hp.bijective_scalar.surjective f
  ⟨c, hc.symm⟩

theorem scalar (f : π.Hom' π) : ∃ c : R, ∀ x, f x = c • x := by
  obtain ⟨c, rfl⟩ := hp.schur f
  exact ⟨c, fun _ => rfl⟩

theorem finrank_end : Module.finrank R (π.Hom' π) = 1 := by
  rw [← (LinearEquiv.ofBijective (Algebra.linearMap R (π.Hom' π))
    hp.bijective_scalar).finrank_eq]
  exact Module.finrank_self _

omit [IsAlgClosed R] in
theorem finrank_hom_pos (hs : σ.IsAdm) :
    0 < Module.finrank R (π.Hom' σ) ↔ Nontrivial (π.Hom' σ) :=
  have := hs.finite_hom hp.irred
  Module.finrank_pos_iff

theorem of_center {g : G} (hg : g ∈ Subgroup.center G) :
    ∃ c : R, ∀ x, π.ρ g x = c • x :=
  hp.scalar (Representation.IntertwiningMap.centralMul _ g hg)

theorem character_of_commute [TopologicalSpace H] {i : H →* G} (hi : Continuous i)
    (comm : ∀ a g, Commute (π.ρ (i a)) (π.ρ g)) :
    ∃ χ : H →* R, IsLocallyConstant χ ∧ ∀ a x, π.ρ (i a) x = χ a • x := by
  choose c hc using show ∀ a, ∃ c : R, ∀ x, π.ρ (i a) x = c • x from
    fun a => hp.scalar ⟨π.ρ (i a), fun g => comm a g⟩
  have := hp.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : π)
  let χ : H →* R :=
    { toFun := c
      map_one' := by
        apply smul_left_injective R hx; beta_reduce
        rw [← hc, map_one, map_one, one_smul]
        rfl
      map_mul' := fun a b => by
        apply smul_left_injective R hx; beta_reduce
        rw [← hc, map_mul, map_mul, Module.End.mul_apply, hc (a := a), hc, smul_smul] }
  refine ⟨χ, (IsLocallyConstant.iff_eventually_eq _).mpr fun a => ?_, hc⟩
  filter_upwards [(hi.tendsto a).eventually ((hp.smooth.lc x).eventually_eq (i a))]
    with b h
  change c b = c a
  apply smul_left_injective R hx; beta_reduce
  rw [← hc, ← hc]
  exact h

theorem character_of_center [TopologicalSpace H] {i : H →* G} (hi : Continuous i)
    (hc : ∀ a, i a ∈ Subgroup.center G) :
    ∃ χ : H →* R, IsLocallyConstant χ ∧ ∀ a x, π.ρ (i a) x = χ a • x :=
  hp.character_of_commute hi fun a g =>
    (show Commute (i a) g from (Subgroup.mem_center_iff.mp (hc a) g).symm).map _

theorem finrank_one_of_commute (h : ∀ g a, Commute (π.ρ g) (π.ρ a)) :
    Module.finrank R π = 1 := by
  obtain ⟨χ, _, hχ⟩ := hp.character_of_commute (i := MonoidHom.id G) continuous_id h
  have := hp.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : π)
  refine finrank_eq_one_iff'.mpr ⟨x, hx, fun y => Submodule.mem_span_singleton.mp ?_⟩
  have hsp : (⊤ : Submodule R π) ≤ Submodule.span R {x} := by
    rw [← hp.irred.cyclic_span hx, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨χ g, (hχ g x).symm⟩
  exact hsp Submodule.mem_top

end IsAI

end Rep
