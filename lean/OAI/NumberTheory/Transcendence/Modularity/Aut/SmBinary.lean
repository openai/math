module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmMult
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmSub
public import Mathlib.Basic.Complex.Basic
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmExtract
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Factors of a product of two locally profinite groups

For an admissible irreducible π, both local factors exist. The key is that a
nonzero G-submodule must have K-invariants as soon as π does, by commuting
the averaging operator with H-translates. Then one can find a simple G-submodule
by minimization. For an occurring left factor, the multiplicity space itself
provides the right factor, by applying extraction.

Also admissibility and semisimplicity of multiplicity spaces for reducibles.
-/

@[expose] public section
noncomputable section

namespace Rep

open Module Filter
open scoped Topology

namespace ProductPf

variable {G H : Type} [Group G] [Group H]
variable {π : Rep.{0} ℂ (G × H)} {σ : Rep.{0} ℂ G} {K : Subgroup G} {J : Subgroup H}

local notation "inl" => MonoidHom.inl G H
local notation "inr" => MonoidHom.inr G H

theorem mem_fixed_prod {x : π} :
    x ∈ π.Fixed (K.prod J) ↔ x ∈ (π.pull inl).Fixed K ∧ x ∈ (π.pull inr).Fixed J := by
  rw [mem_Fixed, mem_Fixed, mem_Fixed]
  constructor
  · exact fun h => ⟨fun g hg => h (g,1) ⟨hg,J.one_mem⟩, fun h' hh => h (1,h') ⟨K.one_mem,hh⟩⟩
  · rintro ⟨hg,hh⟩ ⟨g,h⟩ ⟨hg',hh'⟩
    rw [show (g,h) = inl g * inr h by simp, map_mul, End.mul_apply, ← pull_ρ, ← pull_ρ,
      hh h hh', hg g hg']

def fixedRight (π : Rep.{0} ℂ (G × H)) (J : Subgroup H) : (π.pull inl).Sub where
  toSubmodule := (π.pull inr).Fixed J
  apply_mem_toSubmodule g v hv := (π.pull inr).mem_Fixed.mpr fun h hh =>
    ((π.homInr h).map_ρ g v).trans (congrArg _ ((π.pull inr).mem_Fixed.mp hv h hh))

section

variable {τ : Rep.{0} ℂ G}

theorem orbit_induction (h : τ.IsIrred) {x : τ} (hx : x ≠ 0)
    (P : τ → Prop) (h0 : P 0) (ha : ∀ u v, P u → P v → P (u+v))
    (horb : ∀ c : ℂ, ∀ g, P (c • τ.ρ g x)) (v : τ) : P v := by
  have hv := (h.cyclic_span hx).ge (Submodule.mem_top (x := v))
  have : ∀ c : ℂ, P (c • v) := by
    induction hv using Submodule.span_induction with
    | zero => simpa using h0
    | add u v _ _ hu hv => exact fun c => smul_add c u v ▸ ha _ _ (hu c) (hv c)
    | smul d v _ hv => exact fun c => smul_smul c d v ▸ hv _
    | mem v hv =>
      obtain ⟨g,rfl⟩ := hv
      exact fun c => horb c g
  simpa using this 1

end

theorem eval_induction (h : π.IsIrred) (W : (π.mult σ).Sub) (hn : W ≠ ⊥)
    (P : π → Prop) (h0 : P 0) (ha : ∀ u v, P u → P v → P (u+v))
    (he : ∀ f ∈ W, ∀ x, P (f x)) (v : π) : P v := by
  have := W.nontrivial_iff.mpr hn
  obtain ⟨⟨f,hf⟩,hne⟩ := exists_ne (0 : W.rep)
  obtain ⟨x,hx⟩ := Hom'.exists_ne_zero f (fun e => hne (Subtype.ext e))
  refine orbit_induction h hx P h0 ha ?_ v
  rintro c ⟨g,u⟩
  rw [← mult_apply_pair]
  exact he _ (W.smul_mem c (W.apply_mem u hf)) (σ.ρ g x)

theorem mem_fixed_eval (f : π.mult σ) (hf : f ∈ (π.mult σ).Fixed J)
    {x : σ} (hx : x ∈ σ.Fixed K) : f x ∈ π.Fixed (K.prod J) :=
  mem_fixed_prod.mpr ⟨Hom'.mem_Fixed f hx, (π.multEval σ x).mem_Fixed hf⟩

def fixedEval (π : Rep.{0} ℂ (G × H)) (J : Subgroup H) {x : σ} (hx : x ∈ σ.Fixed K) :
    (π.mult σ).Fixed J →ₗ[ℂ] π.Fixed (K.prod J) :=
  (π.multEval σ x).toLinearMap.restrict fun {f} hf => mem_fixed_eval f hf hx

variable [TopologicalSpace G] [TopologicalSpace H]

theorem hasFactor_inl_iff (hp : π.IsAI) (hs : σ.IsAI) :
    π.HasFactor inl σ ↔ Nontrivial (π.mult σ) := by
  have := hp.nontrivial
  have := hs.nontrivial
  constructor
  · intro h
    obtain ⟨f,hf⟩ := h.exists_injective
    exact ⟨f,0,f.ne_zero hf⟩
  · intro h
    apply HasFactor.of_induction hs
    intro P he h0 ha
    exact eval_induction hp.irred (σ := σ) ⊤ (fun e => top_ne_bot
      (α := Submodule ℂ (π.mult σ)) (congrArg Subrepresentation.toSubmodule e)) P h0 ha (fun f _ => he f)

theorem smooth_inl (h : π.IsSmooth) : (π.pull inl).IsSmooth :=
  h.pull (continuous_id.prodMk continuous_const)

theorem smooth_inr (h : π.IsSmooth) : (π.pull inr).IsSmooth :=
  h.pull (continuous_const.prodMk continuous_id)

variable [IsTopologicalGroup G]

theorem mult_adm (hp : π.IsAdm) (hs : σ.IsAI) :
    (π.mult σ).IsAdm := by
  have := hs.nontrivial
  obtain ⟨x,hx⟩ := exists_ne (0 : σ)
  have hinj : Function.Injective (π.multEval σ x) := hs.irred.eval_injective hx
  refine ⟨(smooth_inr hp.smooth).of_injective _ hinj, fun J hJ => ?_⟩
  let K := σ.stab x
  have := hp.finite (K.prod J) ((hs.smooth.stab_isOpen x).prod hJ)
  exact Module.Finite.of_injective (fixedEval π J (x := x) (K := K)
    (le_stab.mp le_rfl)) fun _ _ e => Subtype.ext (hinj (congrArg Subtype.val e))

theorem hasFactor_mult (hp : π.IsAI) (hs : π.HasFactor inl σ) :
    π.HasFactor inr (π.mult σ) := by
  have := hs.ai.nontrivial
  have := (hasFactor_inl_iff hp hs.ai).mp hs
  refine HasFactor.of_induction ⟨mult_adm hp.adm hs.ai, ?_⟩ ?_
  · apply IsIrred.mk
    intro W
    refine or_iff_not_imp_left.mpr fun hn => top_unique fun f _ => ?_
    -- The eval of W spans all of π; extract on all of π thus always lands in W.
    obtain ⟨x,hx⟩ := exists_ne (0 : σ)
    obtain ⟨ℓ,hℓ⟩ := Projective.exists_dual_eq_one ℂ hx
    have h (v : π) : extract σ (π.pull inl) ℓ v ∈ W :=
      eval_induction hp.irred W hn (fun v => extract σ (π.pull inl) ℓ v ∈ W)
        (by rw [map_zero]; exact W.zero_mem)
        (by intro u v hu hv; rw [map_add]; exact W.add_mem hu hv)
        (by intro g hg y; rw [hs.ai.extract_apply hs.ss]; exact W.smul_mem _ hg)
        v
    simpa only [hs.ai.extract_apply hs.ss, hℓ, one_smul] using h (f x)
  · intro P he h0 ha v
    exact hs.induction v (fun f y => he (π.multEval σ y) f) h0 ha

theorem has_fixed (hp : π.IsAI) (hK : K.IsCO) {x : π} (hx : x ≠ 0)
    (hfx : x ∈ (π.pull inl).Fixed K) (W : (π.pull inl).Sub) (hn : W ≠ ⊥) :
    ∃ y ∈ W, y ≠ 0 ∧ y ∈ (π.pull inl).Fixed K := by
  have := W.nontrivial_iff.mpr hn
  obtain ⟨w,hw⟩ := exists_ne (0 : W.rep)
  have hw' : (w : π) ≠ 0 := fun e => hw (Subtype.ext e)
  have hs := smooth_inl hp.smooth
  by_contra! h
  have hz (y : π) (hy : y ∈ W) : (π.pull inl).avg K y = 0 :=
    not_ne_iff.mp fun hne =>
      h _ (hs.avg_mem_sub W hK.isCompact hy) hne ((π.pull inl).avg_mem K y)
  apply hx
  rw [← hs.avg_of_mem hK.isCompact hfx]
  refine orbit_induction hp.irred hw' (fun v => (π.pull inl).avg K v = 0) (map_zero _)
    (by intro u v hu hv; rw [map_add,hu,hv,add_zero]) ?_ x
  rintro c ⟨g,u⟩
  have hpw : π.ρ (g,u) w = π.homInr u ((π.pull inl).ρ g w) := by
    rw [homInr_apply, pull_ρ, ← End.mul_apply, ← map_mul]
    simp
  rw [map_smul,hpw, ← (π.homInr u).map_avg hs hs hK.isCompact, hz _ (W.apply_mem g w.2),
    map_zero, smul_zero]

variable [IsTopologicalGroup H]

omit [IsTopologicalGroup G] in
theorem finite_cyclic_fixed (hp : π.IsAdm) (hK : IsOpen (K : Set G)) (x : π) :
    Module.Finite ℂ (((π.pull inl).cyclic x).toSubmodule ⊓ (π.pull inl).Fixed K :
      Submodule ℂ π) := by
  let J := (π.pull inr).stab x
  have h : (π.pull inl).cyclic x ≤ fixedRight π J :=
    cyclic_le.mpr (show x ∈ (π.pull inr).Fixed J from le_stab.mp le_rfl)
  have := hp.finite (K.prod J) (hK.prod ((smooth_inr hp.smooth).stab_isOpen x))
  exact Submodule.finiteDimensional_of_le (S₂ := π.Fixed (K.prod J)) fun _ hv =>
    mem_fixed_prod.mpr ⟨hv.2, h hv.1⟩

omit [IsTopologicalGroup G] in
theorem adm_cyclic (hp : π.IsAdm) (x : π) : ((π.pull inl).cyclic x).rep.IsAdm := by
  refine ⟨(smooth_inl hp.smooth).sub _, fun K hK => ?_⟩
  let W := (π.pull inl).cyclic x
  have := finite_cyclic_fixed hp hK x
  exact Module.Finite.of_injective
    (W.subtype.toLinearMap.restrict (q := W.toSubmodule ⊓ (π.pull inl).Fixed K)
      (fun {v} hv => ⟨v.2, W.subtype.mem_Fixed hv⟩))
    fun _ _ e => let h := congrArg Subtype.val e; Subtype.ext (Subtype.ext h)

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

theorem hasFactor_inl (hp : π.IsAI) :
    π.HasFactor inl (π.factor inl) := by
  have := hp.nontrivial
  obtain ⟨v,hv⟩ := exists_ne (0 : π)
  obtain ⟨K,hK,hfv⟩ := (smooth_inl hp.smooth).exists_co v
  -- Pick a G-cyclic span with minimally many K-invariants, among those
  -- generated by a nonzero K-invariant.
  let Y (x : π) : Submodule ℂ π :=
    ((π.pull inl).cyclic x).toSubmodule ⊓ (π.pull inl).Fixed K
  obtain ⟨x,⟨hx,hfx⟩,hm⟩ := (measure (fun x => finrank ℂ (Y x))).wf.has_min
    {x | x ≠ 0 ∧ x ∈ (π.pull inl).Fixed K} ⟨v,hv,hfv⟩
  let W := (π.pull inl).cyclic x
  have hir : W.rep.IsIrred := by
    refine W.irred_iff_isAtom.mpr ⟨mt cyclic_eq_bot.mp hx, fun S hS => ?_⟩
    by_contra hn
    obtain ⟨y,hyS,hy,hfy⟩ := has_fixed hp hK hx hfx S hn
    have hle := cyclic_le.mpr hyS
    have : Module.Finite ℂ (Y x) := finite_cyclic_fixed hp.adm hK.isOpen x
    have e : Y y = Y x :=
      Submodule.eq_of_le_of_finrank_le
        (inf_le_inf_right _ (Subrepresentation.toSubmodule_le.mpr (hle.trans hS.le)))
        (not_lt.mp (hm y ⟨hy,hfy⟩))
    have hx' : x ∈ Y y := e ▸ ⟨(π.pull inl).mem_cyclic x, hfx⟩
    exact hS.not_ge (cyclic_le.mpr (hle hx'.1))
  have := hir.nontrivial
  exact hasFactor_factor ⟨W.rep, (hasFactor_inl_iff hp ⟨adm_cyclic hp.adm x, hir⟩).mpr
    ⟨W.subtype, 0, W.subtype.ne_zero W.subtype_injective⟩⟩

theorem hasFactor_inr (hp : π.IsAI) :
    π.HasFactor inr (π.factor inr) :=
  hasFactor_factor ⟨_, hasFactor_mult hp (hasFactor_inl hp)⟩

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
theorem ss_pull (hp : π.IsAdm) (hps : π.IsSS) {T : Type} [Group T] {i : T →* G × H}
    (hs : ∀ {τ : Rep.{0} ℂ (G × H)}, τ.IsAI → (τ.pull i).IsSS) : (π.pull i).IsSS := by
  let f (j : {W : π.Sub // W.rep.IsIrred}) := j.1.subtype.pull i
  refine IsSS.of_span ?_ f ?_
  · exact fun j => hs ⟨hp.sub j.1,j.2⟩
  refine top_unique fun x hx => ?_
  clear hx
  change π at x
  induction x using hps.induction with
  | irred W hir x hx =>
    exact (le_iSup (fun j => (f j).range') ⟨W,hir⟩) ⟨⟨x,hx⟩,rfl⟩
  | zero => exact Subrepresentation.zero_mem _
  | add _ _ hu hv => exact Subrepresentation.add_mem _ hu hv

theorem ss_inl (hp : π.IsAdm) (hps : π.IsSS) : (π.pull inl).IsSS :=
  ss_pull hp hps (fun h => (hasFactor_inl h).ss)

theorem ss_inr (hp : π.IsAdm) (hps : π.IsSS) : (π.pull inr).IsSS :=
  ss_pull hp hps (fun h => (hasFactor_inr h).ss)

theorem mult_ss (hp : π.IsAdm) (hps : π.IsSS) (hs : σ.IsAI) :
    (π.mult σ).IsSS := by
  have := hs.nontrivial
  obtain ⟨x,hx⟩ := exists_ne (0 : σ)
  exact (ss_inr hp hps).of_injective (π.multEval σ x) (hs.irred.eval_injective hx)

end ProductPf

end Rep
