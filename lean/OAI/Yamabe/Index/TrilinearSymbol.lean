module

public import OAI.Yamabe.Monopole.SpinorBlocks
public import OAI.Yamabe.Index.SymbolData
public import OAI.Yamabe.Dirac.Matter
import OAI.Yamabe.Manifolds.BundleLinearEquiv

namespace OAI

/-! Trilinear summand and its inclusion and projection. -/

public noncomputable section

namespace Yamabe.Index
open Monopole

/-- The trilinear summand. -/
def TrilinearSummand : Type := ↥(LinearMap.range Spinor.tri.toLinearMap)

namespace TrilinearSummand

/-- Wrapped instance for downstream elaboration speed. -/
@[no_expose] instance NSpec : NormedAddCommGroup TrilinearSummand :=
  (inferInstance : NormedAddCommGroup ↥(LinearMap.range Spinor.tri.toLinearMap))
/-- Wrapped instance for downstream elaboration speed. -/
@[no_expose] instance ISpec : InnerProductSpace ℝ TrilinearSummand :=
  (inferInstance : InnerProductSpace ℝ ↥(LinearMap.range Spinor.tri.toLinearMap))
instance : FiniteDimensional ℝ TrilinearSummand :=
  (inferInstance : FiniteDimensional ℝ ↥(LinearMap.range Spinor.tri.toLinearMap))

def incl : TrilinearSummand →L[ℝ] Spinor :=
  (LinearMap.range Spinor.tri.toLinearMap).subtypeL
def pr : Spinor →L[ℝ] TrilinearSummand :=
  Spinor.tri.toLinearMap.rangeRestrict.toContinuousLinearMap

theorem inner_incl (u v : TrilinearSummand) : inner ℝ (incl u) (incl v) = inner ℝ u v := by rfl

theorem incl_injective : Function.Injective incl := Subtype.val_injective

@[simp] theorem incl_pr (v : Spinor) : incl (pr v) = Spinor.tri v := by rfl

@[simp] theorem tri_incl (u : TrilinearSummand) : Spinor.tri (incl u) = incl u := by
  obtain ⟨_, v, rfl⟩ := u
  exact Spinor.tri_tri v

@[simp] theorem pr_incl (u : TrilinearSummand) : pr (incl u) = u :=
  incl_injective (tri_incl u)
@[simp] theorem pr_tri (v : Spinor) : pr (Spinor.tri v) = pr v :=
  pr_incl (pr v)

theorem inner_pr (u : Spinor) (v : TrilinearSummand) : inner ℝ (pr u) v = inner ℝ u (incl v) := by
  rw [← inner_incl, incl_pr, Spinor.real_inner_eq, Spinor.real_inner_eq,
    Spinor.inner_tri, tri_incl]

end TrilinearSummand
end Yamabe.Index

end
end OAI

namespace OAI

/-! Restriction of the matter symbol to the trilinear summand. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section
namespace Yamabe.Index

open Monopole Dirac Manifolds
open scoped NormedInstances

namespace TrilinearSummand
open ContinuousLinearMap

private def cut : (Spinor →L[ℝ] Spinor) →L[ℝ] TrilinearSummand →L[ℝ] TrilinearSummand :=
  (compL ℝ TrilinearSummand Spinor TrilinearSummand pr) ∘L ((compL ℝ TrilinearSummand Spinor Spinor).flip incl)

private def respects (f : Spinor →L[ℝ] Spinor) : Prop :=
  ∀ x, Spinor.tri (f x) = f (Spinor.tri x)

private lemma incl_cut (f : Spinor →L[ℝ] Spinor) (hf : respects f) (x : TrilinearSummand) :
    incl (cut f x) = f (incl x) := by
  change incl (pr (f (incl x))) = _
  rw [incl_pr, hf, tri_incl]

private lemma cut_pr (f : Spinor →L[ℝ] Spinor) (hf : respects f) (x : Spinor) :
    pr (f x) = cut f (pr x) := by
  apply incl_injective
  rw [incl_pr, incl_cut f hf, incl_pr, hf]

private def cutRep (R : SpinGaugeGroup →G (Spinor ≃L[ℝ] Spinor))
    (hr : ∀ k, respects (R k)) : SpinGaugeGroup →G (TrilinearSummand ≃L[ℝ] TrilinearSummand) := by
  let f k := cut (R k)
  have hi k x : incl (f k x) = R k (incl x) := incl_cut _ (hr k) x
  have one x : f 1 x = x := by
    apply incl_injective
    rw [hi, map_one]
    rfl
  have mul k l x : f (k*l) x = f k (f l x) := by
    apply incl_injective
    rw [hi, hi, hi, map_mul]
    rfl
  exact {
    toFun := fun k => .equivOfInverse (f k) (f k⁻¹)
      (fun x => by rw [← mul, inv_mul_cancel, one])
      (fun x => by rw [← mul, mul_inv_cancel, one])
    map_one' := ContinuousLinearEquiv.ext <| funext one
    map_mul' := fun k l => ContinuousLinearEquiv.ext <| funext (mul k l)
    smooth' := smooth_cle_iff.mpr (R.smooth.cle_coe.clm cut) }

private lemma gram (g : Gram Spinor) (hg : IsGram g) : IsGram (Gram.pull incl g) where
  symm _ _ := hg.symm _ _
  pos hx := hg.pos fun he => hx (incl_injective (he.trans (map_zero incl).symm))

private def restrict (r : SymbolData Spinor Spinor)
    (hp : ∀ k, respects (r.ρ k)) (hn : ∀ k, respects (r.τ k))
    (hs : ∀ v, respects (r.σ v)) (ht : ∀ v, respects (r.ς v)) :
    SymbolData TrilinearSummand TrilinearSummand := by
  let P := cutRep r.ρ hp
  let N := cutRep r.τ hn
  let S := cut ∘L r.σ
  let T := cut ∘L r.ς
  have p k x : incl (P k x) = r.ρ k (incl x) := incl_cut _ (hp k) x
  have n k x : incl (N k x) = r.τ k (incl x) := incl_cut _ (hn k) x
  have s v x : incl (S v x) = r.σ v (incl x) := incl_cut _ (hs v) x
  have t v x : incl (T v x) = r.ς v (incl x) := incl_cut _ (ht v) x
  exact {
    ρ := P
    τ := N
    σ := S
    ς := T
    g := Gram.pull incl r.g
    h := Gram.pull incl r.h
    adj := {
      orth := r.adj.orth
      equiv := fun k v x => incl_injective (by rw [s,p,n,s,r.adj.equiv])
      sym' := {
        orth := r.adj.orth
        equiv := fun k v x => incl_injective (by rw [t,n,p,t,r.adj.sym'.equiv]) }
      gram := gram _ r.adj.gram
      gram' := gram _ r.adj.gram'
      iso := fun k x y => by
        change r.g (incl (P k x)) (incl (P k y)) = r.g (incl x) (incl y)
        rw [p,p,r.adj.iso]
      iso' := fun k x y => by
        change r.h (incl (N k x)) (incl (N k y)) = r.h (incl x) (incl y)
        rw [n,n,r.adj.iso']
      skew := fun v x y => by
        change r.h (incl (S v x)) (incl y) = -r.g (incl x) (incl (T v y))
        rw [s,t,r.adj.skew] }
    cliff := fun v x => incl_injective (by rw [t,s,r.cliff,map_neg,map_smul])
    cliff' := fun v x => incl_injective (by rw [s,t,r.cliff',map_neg,map_smul]) }

private lemma hρ k : respects (spinorCliffordPair.ρ k) := SpinGaugeGroup.tri_pos k

private lemma hτ k : respects (spinorCliffordPair.τ k) := SpinGaugeGroup.tri_neg k

private lemma hσ v : respects (spinorCliffordPair.σ v) := fun _ => (Spinor.cliff_tri ..).symm

private lemma hς v : respects (spinorCliffordPair.ς v) := fun _ => (Spinor.cliff'_tri ..).symm

end TrilinearSummand

public section
open TrilinearSummand

/-- Trilinear restriction. -/
def trilinearSymbol : SymbolData TrilinearSummand TrilinearSummand :=
    TrilinearSummand.restrict spinorCliffordPair hρ hτ hσ hς

lemma trilinearSymbol_ρ (k : SpinGaugeGroup) (x : TrilinearSummand) :
    incl (trilinearSymbol.ρ k x) = spinorCliffordPair.ρ k (incl x) :=
  incl_cut _ (hρ k) x

lemma trilinearSymbol_ρ_pr (k : SpinGaugeGroup) (x : Spinor) :
    pr (spinorCliffordPair.ρ k x) = trilinearSymbol.ρ k (pr x) :=
  cut_pr _ (hρ k) x

lemma trilinearSymbol_τ (k : SpinGaugeGroup) (x : TrilinearSummand) :
    incl (trilinearSymbol.τ k x) = spinorCliffordPair.τ k (incl x) :=
  incl_cut _ (hτ k) x

lemma trilinearSymbol_τ_pr (k : SpinGaugeGroup) (x : Spinor) :
    pr (spinorCliffordPair.τ k x) = trilinearSymbol.τ k (pr x) :=
  cut_pr _ (hτ k) x

lemma trilinearSymbol_σ (v : E4) (x : TrilinearSummand) :
    incl (trilinearSymbol.σ v x) = spinorCliffordPair.σ v (incl x) :=
  incl_cut _ (hσ v) x

lemma trilinearSymbol_σ_pr (v : E4) (x : Spinor) :
    pr (spinorCliffordPair.σ v x) = trilinearSymbol.σ v (pr x) :=
  cut_pr _ (hσ v) x

lemma trilinearSymbol_ς (v : E4) (x : TrilinearSummand) :
    incl (trilinearSymbol.ς v x) = spinorCliffordPair.ς v (incl x) :=
  incl_cut _ (hς v) x

lemma trilinearSymbol_ς_pr (v : E4) (x : Spinor) :
    pr (spinorCliffordPair.ς v x) = trilinearSymbol.ς v (pr x) :=
  cut_pr _ (hς v) x

end
end Yamabe.Index

end

end OAI
