module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Pole
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.InverseMain.InverseMain
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.TemperAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Globalization.Global
public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsDefs
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Surjectivity from the pole criterion

This is the application in `inv:detection`.
Inputs: analytic pole criterion, forward properties through our fixed rank bound,
globalization, and standard local representation theory and geometric L-function
properties packaged here in `Local`, `Geometric`, `Spectral`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Apply

open Langlands Langlands.Extensions

open _root_.NumberField _root_.Filter
open scoped ComplexConjugate

variable (F : Type) [Field F] [NumberField F]

/-- Needed properties of unitary representations over local fields. -/
structure Local : Prop where
  infinite {n : ℕ} [NeZero n] (v : InfinitePlace F) (P : Param (LocalWeil v.Comp))
    (hu : P.Unitary) (hd : P.dim = n) :
    ∃ π : HilbDual (MGL n v.Comp), π.Tempered ∧ π.archParam = P
  finite {n : ℕ} [NeZero n] (v : FinPlace F) (A : Multiset ℂ)
    (hu : ∀ a ∈ A, ‖a‖ = 1) (hd : A.card = n) :
    ∃ π : HilbDual (MGL n v.Comp), π.Tempered ∧ π.Spherical ∧ π.satake = A
  roots {n m : ℕ} [NeZero n] [NeZero m] (v : FinPlace F)
    (π : HilbDual (MGL n v.Comp)) (τ : HilbDual (MGL m v.Comp))
    (hp : π.Tempered) (hs : π.Spherical) (ht : τ.Tempered) :
    FiniteRS.pairRoots π.toIrr τ.toIrr =
      π.satake.tensor (FiniteRS.pairRoots (.ofChar 1) τ.toIrr)
  conductor {n m : ℕ} [NeZero n] [NeZero m] (v : FinPlace F)
    (π π' : HilbDual (MGL n v.Comp)) (τ : HilbDual (MGL m v.Comp))
    (hp : π.Tempered) (hp' : π'.Tempered)
    (hs : π.Spherical) (hs' : π'.Spherical) (ht : τ.Tempered) :
    FiniteRS.pairConductor π.toIrr τ.toIrr = FiniteRS.pairConductor π'.toIrr τ.toIrr

variable {F}
variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K] [FullLocal K]
  (ι : ClosureHom ℚ F)

variable {K ι} in
/-- Tensor action by an unramified parameter. -/
structure Good (X : URep.Class (ZF K ι)) (v : FinPlace F) : Prop where
  card : (X.euler.roots v).card = X.dim
  norm : ∀ z ∈ X.euler.roots v, ‖z‖ = 1
  mul (Y : URep.Class (ZF K ι)) : (X * Y).euler.roots v = (X.euler.roots v).tensor (Y.euler.roots v)

/-- Basic geometric conductor and Euler factor properties. -/
structure Geometric : Prop where
  arch (X : URep.Class (ZF K ι)) (v : InfinitePlace F) :
    (X.toParam.comp (Prolong.std K ι v).locInf).Unitary
  good (X : URep.Class (ZF K ι)) : ∀ᶠ v in cofinite, Good X v
  degree (X : URep.Class (ZF K ι)) (v) : (X.euler.roots v).card ≤ X.dim
  norm (X : URep.Class (ZF K ι)) (v) : ∀ z ∈ X.euler.roots v, ‖z‖ ≤ 1
  ratio (X Y : URep.Class (ZF K ι)) (h : X.dim = Y.dim) :
    ∃ B : ℝ, ∀ Z : URep.Class (ZF K ι), Z.dim ≤ X.dim →
      (X * Z).euler.conductor / (Y * Z).euler.conductor ≤ B

/-- The spectral theorem and its pole consequence. -/
structure Spectral [HasPicard K] : Prop where
  continuation (X : URep.Class (ZF K ι)) : X.euler.HasContinuation
  reflect (X : URep.Class (ZF K ι)) (h : ¬ HasPole X.euler) (s) :
    ‖X.euler.completed s‖ = ‖X.euler.completed (1 - conj s)‖
  vertical (X : URep.Class (ZF K ι)) (h : ¬ HasPole X.euler) : Mer.IsVerticalPoly X.euler.L
  detect (X Y : URep.Class (ZF K ι)) (xs : X.Simple) (ys : Y.Simple)
    (h : HasPole (X * Y).euler) :
    ∃ (χ : HeckeChar F) (hχ : χ.IsUnitary),
      X = Y.dual * URep.Class.lineUnit (χ.comp (picardGeom K ι)) (fun _ ↦ hχ _)

variable {K ι} {n m : ℕ} [NeZero n] [NeZero m] {N : ℕ∞}

private structure Built (X : URep.Class (ZF K ι)) (S : Finset (FinPlace F))
    (ξ : UCusp F n) (π : AutoFamily F n) : Prop extends Test S π where
  agree (v) (hv : v ∈ S) : π (.finite v) = ξ.loc (.finite v)
  spherical (v) (hv : v ∉ S) : (ξ.loc (.finite v)).Spherical
  satake (v) (hv : v ∉ S) : (π (.finite v)).satake = X.euler.roots v
  good (v) (hv : v ∉ S) : Good X v
  arch (v : InfinitePlace F) : (π (.infinite v)).archParam =
    X.toParam.comp (Prolong.std K ι v).locInf

private theorem build (hg : Geometric K ι) (hl : Local F) (hb : Globalization F)
    (hr : Ramanujan F N) (hn : n ≤ N) (X : URep.Class (ZF K ι)) (hd : X.dim = n) :
    ∃ S, ∃ ξ : UCusp F n, ∃ π, Built X S ξ π := by
  classical
  obtain ⟨v₀⟩ : Nonempty (FinPlace F) := inferInstance
  have hfin : Set.Finite {v | ¬ Good X v} := hg.good X
  let S := insert v₀ hfin.toFinset
  have hS : S.Nonempty := ⟨v₀, Finset.mem_insert_self ..⟩
  have good (v) (hv : v ∉ S) : Good X v := by
    by_contra h
    exact hv (Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr h))
  obtain ⟨ξ, hξ, hξ'⟩ := hb.test n S hS
  have finite (v : FinPlace F) :
      ∃ π : HilbDual (MGL n v.Comp), π.Tempered ∧
        (v ∈ S → π = ξ.loc (.finite v)) ∧
        (v ∉ S → π.Spherical ∧ π.satake = X.euler.roots v) := by
    by_cases hv : v ∈ S
    · exact ⟨_, hr n hn ξ _, fun _ ↦ rfl, fun h ↦ (h hv).elim⟩
    obtain ⟨π, hp, hp'⟩ := hl.finite v _ (good v hv).norm ((good v hv).card.trans hd)
    exact ⟨π, hp, fun h ↦ (hv h).elim, fun _ ↦ hp'⟩
  choose finP hf hf' hf'' using finite
  choose infP hi hi' using fun v ↦ hl.infinite (n := n) v _ (hg.arch X v) (by
    rw [Param.dim_comp, URep.Class.dim_toParam, hd])
  let π : AutoFamily F n
    | .finite v => finP v
    | .infinite v => infP v
  refine ⟨S, ξ, π, {
    nonempty := hS
    tempered := ?_
    inside := ?_
    outside := fun v hv ↦ (hf'' v hv).1
    agree := hf'
    spherical := hξ'
    satake := fun v hv ↦ (hf'' v hv).2
    good := good
    arch := hi' }⟩
  · rintro (v | v)
    · exact hf v
    · exact hi v
  · intro v hv
    obtain ⟨σ, hσ⟩ := hξ v hv
    change BZ.Cuspidal (finP v).toIrr.rep
    rw [hf' v hv, hσ]
    exact σ.cuspidal

variable [HasCoeff K]
variable {X : URep.Class (ZF K ι)} {S : Finset (FinPlace F)}
  {π : AutoFamily F n} {ξ : UCusp F n}

private theorem Built.conductor (h : Built X S ξ π) (hl : Local F) (pu : PuOK K ι N)
    (hn : n ≤ N) (τ : UCusp F m) (hm : m ≤ N) :
    (π.pair τ.loc).conductor =
      (coeff K ι ξ * coeff K ι τ).euler.conductor := by
  have he (v : FinPlace F) :
      π.pairConductor τ.loc v = ξ.loc.pairConductor τ.loc v := by
    by_cases hv : v ∈ S
    · rw [AutoFamily.pairConductor, AutoFamily.pairConductor, h.agree v hv]
    · exact hl.conductor v _ _ _ (h.tempered _) (pu.ramanujan n hn ξ _)
        (h.outside v hv) (h.spherical v hv) (pu.ramanujan m hm τ _)
  rw [pu.pair hn hm]
  change _ = (ξ.loc.pair τ.loc).conductor
  simp_rw [AutoFamily.pair_conductor, he]

omit [NeZero n] in
private theorem Built.arch_eq (h : Built X S ξ π) (pu : PuOK K ι N)
    (τ : UCusp F m) (hm : m ≤ N) :
    (X * coeff K ι τ).euler.arch = (π.pair τ.loc).arch := by
  have he : (X * coeff K ι τ).toParam = X.toParam * (coeff K ι τ).toParam := by
    apply Param.ext
    simp only [URep.Class.char_toParam, Param.char_mul, URep.Class.char_mul]
  funext v
  rw [URep.Class.euler, Param.fullEuler_arch, he, Param.comp_mul, pu.arch hm, ← h.arch]
  rfl

private theorem Built.outside_eq (h : Built X S ξ π) (hl : Local F) (pu : PuOK K ι N)
    (τ : UCusp F m) (hm : m ≤ N) (v) (hv : v ∉ S) :
    (X * coeff K ι τ).euler.roots v = (π.pair τ.loc).roots v := by
  rw [AutoFamily.pair_roots, (h.good v hv).mul, pu.standard_roots hm,
    hl.roots v _ _ (h.tempered _) (h.outside v hv) (pu.ramanujan m hm τ _), h.satake v hv]

variable [HasPicard K]

omit [NeZero n] in
private theorem occurrence (hw : WeakCorrTo K ι N) (ht : TwistTo K ι N)
    (hs : Spectral K ι) (xs : X.Simple) (hd : X.dim = n)
    (τ : UCusp F m) (hm : m ≤ N) (hp : HasPole (X * coeff K ι τ).euler) :
    ∃ τ' : UCusp F n, coeff K ι τ' = X := by
  obtain ⟨χ, hχ, he⟩ := hs.detect X _ xs (hw.simple hm τ) hp
  have e : coeff K ι (τ.dual.twist χ hχ) = X := by
    rw [ht.twist hm, hw.dual hm]
    exact he.symm
  have en : n = m := by rw [← hd, ← e, hw.dim hm]
  subst m
  exact ⟨_, e⟩

theorem corrTo (hw : WeakCorrTo K ι N) (ht : TwistTo K ι N) (pu : PuOK K ι N)
    (hg : Geometric K ι) (hs : Spectral K ι)
    (hl : Local F) (hb : Globalization F) (hp : BoundedPole) :
    CorrTo K ι N where
  simple := hw.simple
  dim := hw.dim
  injective := pu.inj
  surjective {n} _ hn X xs hd := by
    obtain ⟨S, ξ, π, h⟩ := build hg hl hb pu.ramanujan hn X hd
    obtain ⟨C, hC⟩ := hg.ratio X _ (hd.trans (hw.dim hn ξ).symm)
    obtain ⟨B, hB⟩ := exists_nat_gt (max C (max 1 (↑(n * n) : ℝ)))
    obtain ⟨hCB, hone, hsq⟩ := (max_lt_iff.mp hB).imp_right max_lt_iff.mp
    have ram : Ramanujan F n := fun m _ hm ↦ pu.ramanujan m (hm.trans hn)
    obtain ⟨m, hmn, hm0, τ, hτ⟩ := (hp F n ram S π h.toTest).detects B
    have hm : (m : ℕ∞) ≤ N := (show (m : ℕ∞) ≤ n by exact_mod_cast hmn).trans hn
    refine occurrence hw ht hs xs hd τ hm (hτ _ {
      arch := h.arch_eq pu τ hm
      outside := h.outside_eq hl pu τ hm
      degree := ?_
      roots := fun v _ _ ha ↦ (hg.norm _ v _ ha).trans hone.le
      ratio := ?_
      continuation := hs.continuation _
      reflect := hs.reflect _
      vertical := hs.vertical _ })
    · intro v _
      refine (hg.degree _ v).trans ?_
      rw [URep.Class.dim_mul, hd, hw.dim hm]
      exact (Nat.mul_le_mul_left n hmn).trans (by exact_mod_cast hsq.le)
    · rw [h.conductor hl pu hn τ hm]
      exact (hC _ (by rw [hw.dim hm, hd]; exact hmn)).trans hCB.le

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Apply
