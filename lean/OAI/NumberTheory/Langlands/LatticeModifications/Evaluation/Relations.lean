module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.DirectSum.Module

/-!
# Relations among evaluations Lemma relations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Evaluation

open Module Function
open scoped DirectSum

variable {k U T : Type} [Field k] [AddCommGroup U] [Module k U]
  {E : T → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)]
  (e : ∀ i, U →ₗ[k] E i)

def D : Submodule k (Dual k U) := ⨆ i, (e i).dualMap.range
abbrev V := Dual k (D e)

def restriction : U →ₗ[k] V e :=
  (D e).subtype.dualMap.comp (Dual.eval k U)

def measure (i) : Dual k (E i) →ₗ[k] D e :=
  (e i).dualMap.codRestrict _ fun _ =>
    (le_iSup (fun j => (e j).dualMap.range) i) ⟨_,rfl⟩

/-- Values are read by all linear functionals. -/
def Values (s : V e) (y : ∀ i, E i) : Prop :=
  ∀ i l, s (measure e i l) = l (y i)

lemma values_restriction (x : U) :
    Values e (restriction e x) (fun i => e i x) := fun _ _ => rfl

theorem restriction_surjective [Module.Finite k U] : Surjective (restriction e) := by
  have h : Surjective (D e).subtype.dualMap := by
    exact Subspace.dualRestrict_surjective (W:=D e)
  exact h.comp (evalEquiv k U).surjective

lemma Values.same {s} {y z} (h : Values e s y) (k' : Values e s z) : y = z := by
  funext i
  apply eval_apply_injective k
  exact LinearMap.ext fun l => (h i l).symm.trans (k' i l)

lemma has_values [Module.Finite k U] (s) : ∃! y, Values e s y := by
  obtain ⟨x,rfl⟩ := restriction_surjective e s
  exact ⟨_, values_restriction e x, fun _ h => h.same _ (values_restriction e x)⟩

open Classical

/-- Charge a finitely supported family by summing dual maps. -/
def charge : (⨁ i, Dual k (E i)) →ₗ[k] D e :=
  DirectSum.toModule k T _ (measure e)

/-- Bill: sum against the values. -/
def bill (y : ∀ i, E i) : (⨁ i, Dual k (E i)) →ₗ[k] k :=
  DirectSum.toModule k T _ fun i => Dual.eval k _ (y i)

lemma charge_surjective : Surjective (charge e) := by
  let f := (D e).subtype.comp (charge e)
  have h : D e ≤ f.range :=
    iSup_le fun i => by
      rintro _ ⟨l,rfl⟩
      refine ⟨DirectSum.lof k T _ i l, ?_⟩
      unfold f
      rw [LinearMap.comp_apply,charge,DirectSum.toModule_lof]
      rfl
  intro x
  obtain ⟨r,hr⟩ := h x.property
  exact ⟨r,Subtype.ext hr⟩

lemma values_iff {s} {y} : Values e s y ↔ s.comp (charge e) = bill y := by
  constructor
  · intro h
    refine DirectSum.linearMap_ext k fun i => LinearMap.ext fun l => ?_
    simp only [LinearMap.comp_apply,charge,bill,DirectSum.toModule_lof]
    exact h i l
  · intro h i l
    have := DFunLike.congr_fun h (DirectSum.lof k T _ i l)
    rw [LinearMap.comp_apply,charge,bill,DirectSum.toModule_lof,DirectSum.toModule_lof] at this
    exact this

lemma Values.unique {s t} {y} (h : Values e s y) (k' : Values e t y) : s = t := by
  rw [values_iff] at h k'
  apply LinearMap.ext
  rintro x
  obtain ⟨r,rfl⟩ := charge_surjective e x
  exact DFunLike.congr_fun (h.trans k'.symm) r

lemma descend (k X Y : Type) [Field k] [AddCommGroup X] [AddCommGroup Y]
    [Module k X] [Module k Y] (g : X →ₗ[k] Y) (f : X →ₗ[k] k)
    (hg : Surjective g) (h : ∀ x, g x = 0 → f x = 0) :
    ∃ s : Dual k Y, s.comp g = f := by
  let q := g.quotKerEquivOfSurjective hg
  refine ⟨(g.ker.liftQ f h).comp q.symm.toLinearMap, LinearMap.ext fun x => ?_⟩
  change g.ker.liftQ f h (q.symm (q (g.ker.mkQ x))) = f x
  rw [q.symm_apply_apply]
  rfl

/-- Relation test. -/
theorem relations (y) :
    (∃! s, Values e s y) ↔ ∀ r, charge e r = 0 → bill y r = 0 := by
  constructor
  · rintro ⟨s,h,_⟩ r hr
    rw [← (values_iff e).mp h,LinearMap.comp_apply,hr,map_zero]
  · intro h
    obtain ⟨s,hs⟩ := descend k (⨁ i, Dual k (E i)) (D e)
      (charge e) (bill y) (charge_surjective e) h
    have v := (values_iff e).mpr hs
    exact ⟨s, v, fun _ h' => Values.unique _ h' v⟩

theorem restriction_ker : (restriction e).ker = ⨅ i, (e i).ker := by
  ext x
  rw [LinearMap.mem_ker,Submodule.mem_iInf]
  have hx := values_restriction e x
  have hz := values_restriction e 0
  simp only [map_zero] at hz
  constructor
  · intro h
    rw [h] at hx
    exact fun i => congrFun (Values.same e hx hz) i
  · intro h
    rw [show (fun i => e i x) = (fun _ => 0) from funext fun i => h i] at hx
    exact hx.unique e hz

end OAI.NumberTheory.Langlands.LatticeModifications.Evaluation
