module

public import OAI.NumberTheory.Transcendence.Deep.Frob.Compat
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Comparison
public import OAI.NumberTheory.Transcendence.Geo.Log.EvalSpec
public import OAI.NumberTheory.Transcendence.Geo.Cx.RBCPrincipal
import OAI.NumberTheory.Transcendence.Geo.Along.RBC
import OAI.NumberTheory.Transcendence.Geo.Log.VB
import OAI.NumberTheory.Transcendence.LinearAlgebra.SpanMap
import OAI.NumberTheory.Transcendence.Deep.Fontaine.Embed
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import OAI.NumberTheory.Transcendence.Deep.LDR.Reassoc

/-!
# Base change and completeness

Base-change inputs for absolute compatibility. In particular
cohomology of the integral diagrams here is the inverse limit
of cohomologies at finite thickness. We deduce this from derived
base change and completeness, via the long exact sequence for
principal reduction. No flatness of cohomology required.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence

section
open AdicCompletion

universe u
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) [IsAdicComplete I R]

private lemma adic_small (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsAdicComplete I M := by
  rw [← of_bijective_iff]
  let e : R ≃ₗ[R] AdicCompletion I R := LinearEquiv.ofBijective _ (of_bijective ..)
  let g := TensorProduct.congr e (LinearEquiv.refl R M)
  let t := ofTensorProductEquivOfFiniteNoetherian I M
  have h (x : M) : t.symm (of I M x) = g ((TensorProduct.lid R M).symm x) := by
    simp [t, g, e]
    rfl
  have h' : t.symm ∘ of I M = g ∘ (TensorProduct.lid R M).symm := funext h
  rw [← t.symm.bijective.of_comp_iff', h']
  exact g.bijective.comp (TensorProduct.lid R M).symm.bijective

lemma adic_finite_noetherian (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsAdicComplete I M := by
  have := Module.Finite.small.{u} R M
  let e := (Shrink.linearEquiv.{u} R M).symm
  have h : (AdicCompletion.congr I e) ∘ of I M = of I _ ∘ e :=
    funext fun x => (congr_apply ..).trans (map_of ..)
  have := adic_small I (Shrink.{u} M)
  rw [← of_bijective_iff, ← (AdicCompletion.congr I e).bijective.of_comp_iff', h]
  exact (of_bijective ..).comp e.bijective

end

namespace Cx.Hom.RBC

variable {R : Type*} [CommRing R] {t : R}
    {X : Cx} [X.Scalar R]
    {S : ℕ → Type*} [∀ n, CommRing (S n)]
    {Y : ℕ → Cx} [∀ n, (Y n).Scalar (S n)]
    {σ : ∀ n, R →+* S n} {f : ∀ n, X ⟶ₖ Y n}
    (h : ∀ n, (f n).RBC (σ n))
    (p : ∀ n, Principal (σ n) (t ^ (n + 1)))
    {i : ℤ}

include h p

private lemma congr_iff (n : ℕ) (x x' : X.H i) :
    x ≡ x' [SMOD (Ideal.span {t} ^ (n + 1) • ⊤ : Submodule R (X.H i))] ↔
      (f n).H i x = (f n).H i x' := by
  rw [← sub_eq_zero (a := (f n).H i x), ← map_sub, (h n).H_eq_zero_iff (p n),
    SModEq.sub_mem, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp

lemma adic_ext [IsHausdorff (Ideal.span {t}) (X.H i)]
    {x x' : X.H i} (e : ∀ n, (f n).H i x = (f n).H i x') :
    x = x' := by
  rw [IsHausdorff.eq_iff_smodEq (I := Ideal.span {t})]
  rintro (_ | n)
  · simp [SModEq.sub_mem]
  · exact (congr_iff h p n _ _).mpr (e n)

/-- A compatible family is in the image at each level: the boundary
is divisible by all powers of t thanks to the transition formula. -/
lemma adic_range [IsHausdorff (Ideal.span {t}) (X.H (i + 1))]
    (y : ∀ n, (Y n).H i)
    (trans : ∀ m n, m ≤ n →
      ∃ c : Y n ⟶ₖ Y m, c.comp (f n) = f m ∧ c.H i (y n) = y m)
    (m : ℕ) :
    ∃ x, (f m).H i x = y m := by
  refine (((h m).principal (p m)).les.right rfl _).mp ?_
  rw [IsHausdorff.eq_iff_smodEq (I := Ideal.span {t})]
  intro n
  obtain ⟨c, hc, e⟩ := trans m (n + m) (by omega)
  have ht : t ^ (n + m + 1) = t ^ n * t ^ (m + 1) := by rw [← pow_add, add_assoc]
  rw [← e, (h (n + m)).principal_transition (h m) (p _) (p m) _ hc ht]
  rw [SModEq.sub_mem, sub_zero]
  exact Submodule.smul_mem_smul (by rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton])
    Submodule.mem_top

/-- Existence in the limit by completeness. -/
lemma adic_lim [IsHausdorff (Ideal.span {t}) (X.H (i + 1))]
    [IsPrecomplete (Ideal.span {t}) (X.H i)]
    (y : ∀ n, (Y n).H i)
    (trans : ∀ m n, m ≤ n →
      ∃ c : Y n ⟶ₖ Y m, c.comp (f n) = f m ∧ c.H i (y n) = y m) :
    ∃ x, ∀ n, (f n).H i x = y n := by
  choose z hz using adic_range h p y trans
  have compat : ∀ m n : ℕ, m ≤ n → z m.pred ≡ z n.pred
      [SMOD (Ideal.span {t} ^ m • ⊤ : Submodule R (X.H i))] := by
    rintro (_ | m) n mn
    · simp [SModEq.sub_mem]
    rw [congr_iff h p, Nat.pred_succ, hz]
    obtain ⟨c, hc, e⟩ := trans m n.pred (Nat.pred_le_pred mn)
    rw [← hc, comp_H, AddMonoidHom.comp_apply, hz, e]
  obtain ⟨x, hx⟩ := IsPrecomplete.prec inferInstance (fun {m n} => compat m n)
  exact ⟨x, fun n => ((congr_iff h p n _ _).mp (hx (n + 1)).symm).trans (hz n)⟩

end Cx.Hom.RBC

namespace Deep.Crys

open LogFam LogSch

attribute [local irreducible] DiffSpace.derived space Map.space spaceScalar

variable {J : Type} [SmallCategory J] {R S : Type} [CommRing R] [CommRing S]
    {D : J ⥤ SchFT R} {E : J ⥤ SchFT S} {A : Cell J}

/-- Diagram de Rham complex. -/
abbrev complex (D : J ⥤ SchFT R) (A : Cell J) :=
  A.coh (DR (Fam D))

lemma Good.flat (g : Good D) (j : J) : ((Fam D).obj j).FlatFamily := by
  have sm : Smooth ((Fam D).obj j).π.hom := g.smooth j
  exact ⟨by infer_instance, vb_of_strict _ (unitsMap_strict _) sm⟩

variable [EvalFacts]

lemma Good.finite [IsNoetherianRing R] (g : Good D) (A : Cell J) :
    (complex D A).IsHFinite R := by
  refine A.isHFinite_coh _ (fun i => ?_)
  let : IsIso (𝟙 (Sp R)) := IsIso.id _
  have h := EvalFacts.eval_finite (X := Fam D) .all (𝟙 (Sp R)) g.projective
    (fun j => (g.flat j).admissible) (.op (A.X i))
  exact h

lemma Good.rbc (g : Good D) {σ : R →+* S}
    {f : DMap (Fam E) (Fam D) (unitsMap (Sp.map σ))} (hf : f.IsBC)
    (A : Cell J) :
    (A.cohNat f.dr).RBC σ := by
  apply Cx.NatX.RBC.cohNat
  let : IsIso (𝟙 (Sp R)) := IsIso.id _
  let : IsIso (𝟙 (Sp S)) := IsIso.id _
  have h := EvalFacts.eval_rbc (f := f) .all σ (𝟙 (Sp R)) (𝟙 (Sp S))
    (fun j => (g.flat j).admissible)
    (fun j => inferInstanceAs (IsSFT (D.obj j).π)) hf
    ((Category.comp_id _).trans (Category.id_comp _).symm) (.inr g.flat)
  exact h

attribute [local irreducible] DR

lemma Good.complete (p : ℕ) (hp : IsRegular (p : R))
    [IsNoetherianRing R] [IsAdicComplete (powerIdeal p R) R] (g : Good D) :
    Complete p D := by
  have h (d : Tower p D) (A : Cell J) (n) := g.rbc (d.bc n) A
  have t (n) : Cx.Principal (ModPower.mk p (R := R) (n + 1)) ((p : R) ^ (n + 1)) :=
    ⟨ModPower.mk_surjective _ _,
      by rw [ModPower.mk, Ideal.mk_ker, powerIdeal, Ideal.span_singleton_pow],
      hp.pow _⟩
  have (A : Cell J) (i) :
      IsAdicComplete (powerIdeal p R) ((A.coh (DR (Fam D))).H i) := by
    have := (g.finite A).finite i
    exact adic_finite_noetherian ..
  constructor
  · intro d A i x y e
    exact Cx.Hom.RBC.adic_ext (h d A) t e
  · intro d A i y hy
    refine Cx.Hom.RBC.adic_lim (h d A) t y fun m n e => ?_
    refine ⟨A.cohNat (d.down e).dr, ?_, hy e⟩
    rw [← Cell.cohNat_comp, ← DMap.dr_comp]
    exact congrArg A.cohNat (DMap.dr_congr (d.down_hom e))

lemma assemblyStep_complete : AdicSpec where
  complete p hp _ _ _ _ _ _ _ _ _ g :=
    g.complete p (isRegular_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero))

lemma Good.bcH (g : Good D) {σ : R →+* S} (hf : σ.Flat)
    (c : SFT.CartNat (Sp.map σ) E D) (A : Cell J) (i : ℤ) :
    IsBC σ (pullH c A i) :=
  ((g.rbc c.isBC_units A).hbc (.inl hf)).isBC i

end Deep.Crys

attribute [local irreducible] DiffSpace.derived LogFam.space LogFam.Map.space LogFam.spaceScalar

namespace Cell.Along.IsCart

open Geo LogFam

variable {R S K : Type} [CommRing R] [CommRing S] [Field K]
    {X : Cell (SchFT R)} {Y : Cell (SchFT K)}

lemma eval_isBC_pullN [EvalFacts] {Z : Cell (SchFT S)} {σ : R →+* S}
    {a : Along Z X (Sp.map σ)} (ha : a.IsCart) (h : σ.Flat) (i : ℤ) :
    IsBC σ (a.pullN i) :=
  ((ha.rbc_pull (Nbase σ) (fun _ => EvalFacts.ofSFT_rbc .all _ _ (.inl h))).hbc (.inl h)).isBC i

variable {σ : R →+* K} {a : Along Y X (Sp.map σ)}

lemma qiso_dRunit_of_cart [DRComparison] (ha : a.IsCart)
    (h : ∀ j, Smooth (X.X j).π) (s : K →+* ℂ) :
    (Y.cohNat (dRunit K)).Qiso := by
  have q := (X.bch (Sp.map σ)).qiso_cohNat_dRunit s
    (fun j => MorphismProperty.of_isPullback ((X.X j).cart _).pb (h j))
  refine (Cx.iso_qiso (pullIso (N K) ha.isoBC)).cancel_right ?_
  rw [show (pullIso _ _).hom = Cell.pull _ _ from rfl, ← cohNat_naturality]
  exact (Cx.iso_qiso (pullIso _ _)).comp q

lemma eval_isBC_fromN_pull [DRComparison] [EvalFacts] (ha : a.IsCart)
    (h : ∀ j, Smooth (X.X j).π) (hf : σ.Flat) (s : K →+* ℂ) (i : ℤ) :
    IsBC σ ((Y.fromN i).comp (a.pullN i)) :=
  ((IsBC.iff_bijective_id _).mpr
    (show Function.Bijective (Y.fromN i) from ha.qiso_dRunit_of_cart h s i)).comp
      (ha.eval_isBC_pullN hf i)

end Cell.Along.IsCart

namespace Deep.PP

open Cell Crys LogFam Geo Arith.Local

variable {p : ℕ} [Fact p.Prime]

lemma nonempty_cp : Nonempty (ℂ_[p] →+* ℂ) :=
  let ⟨σ, _⟩ := (Room.std p).extend (algebraMap ℚ_[p] ℂ_[p]) (PA.cardCp p)
  ⟨σ⟩

private lemma nonempty_alg : Nonempty (Qpbar p →+* ℂ) :=
  let ⟨σ⟩ := nonempty_cp (p := p)
  ⟨σ.comp (algebraMap _ _)⟩

variable {J : Type} [SmallCategory J] {A : Cell J}
    {D : J ⥤ SchFT ℤ_[p]} {pp : PP} {Y : Cell (SchFT ℚ_[p])}
    {a : Along Y (A.map D) (Sp.map (algebraMap ℤ_[p] ℚ_[p]))}
    {o : Op} {i : ℤ}

lemma generic_isBC [DRComparison] [EvalFacts]
    (h : Good D) (ha : a.IsCart) (i : ℤ) :
    IsBC (algebraMap ℤ_[p] ℚ_[p]) (toGeneric a i) :=
  ha.eval_isBC_fromN_pull (fun _j => h.smooth _) (LDR.Reassoc.flatQp p) (stdEmb p) i

variable [DRComparison]

lemma generic_finite [EvalFacts] (h : Good D) (ha : a.IsCart) (i : ℤ) :
    Module.Finite ℚ_[p] (Y.HD i) := by
  have := (h.finite A).finite i
  have := Module.Finite.equiv (A.mapN D i).symm
  exact (generic_isBC h ha i).finite

lemma Integral.rationalPhi [pp.Scalar] [EvalFacts]
    (hi : pp.Integral o) (h : Good D) (ha : a.IsCart) (i : ℤ) :
    Nonempty (pp.RationalPhi o a i) := by
  have : AdicSpec := assemblyStep_complete
  have : IsAdicComplete (powerIdeal p ℤ_[p]) ℤ_[p] := by
    rw [powerIdeal, ← PadicInt.maximalIdeal_eq_span_p]
    infer_instance
  exact hi.rational h (AdicSpec.complete p h) (generic_isBC h ha i)

namespace RationalPhi
variable [pp.Basic] (r : pp.RationalPhi o a i)

lemma is_injective : Function.Injective r.φ := by
  obtain ⟨s⟩ := nonempty_alg (p := p)
  exact r.injective _ (Y.isBC_bcD s _ _)

lemma bijective [FiniteDimensional ℚ_[p] (Y.HD i)] :
    Function.Bijective r.φ :=
  ⟨r.is_injective, LinearMap.surjective_of_injective r.is_injective⟩

variable {J' : Type} [SmallCategory J'] {D' : J' ⥤ SchFT ℤ_[p]}
    {A' : Cell J'} {o' : Op}

lemma eq_φ {a' : Along Y (A'.map D') (Sp.map (algebraMap ℤ_[p] ℚ_[p]))}
    (r' : pp.RationalPhi o' a' i) : r.φ = r'.φ := by
  obtain ⟨s⟩ := nonempty_alg (p := p)
  exact r.unique_φ r' _ (Y.isBC_bcD s _ _)

lemma naturality {Y' : Cell (SchFT ℚ_[p])}
    {a' : Along Y' (A'.map D') (Sp.map (algebraMap ℤ_[p] ℚ_[p]))}
    (r' : pp.RationalPhi o' a' i) (g : Y ⟶ Y') (x : Y'.HD i) :
    pullD i g (r'.φ x) = r.φ (pullD i g x) := by
  obtain ⟨s⟩ := nonempty_alg (p := p)
  apply (Y.isBC_bcD s (algebraMap _ _) i).field_injective
  refine Match.right_unique ?_ (r.match_phi _ _)
  rw [← Along.pullD_rcomp, ← Along.pullD_rcomp]
  exact r'.match_phi _ _

end RationalPhi
end Deep.PP
end OAI.NumberTheory.Transcendence
