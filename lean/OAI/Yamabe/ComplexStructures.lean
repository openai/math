module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import OAI.Yamabe.Index.ModuloCompact
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Complex structures on real normed spaces

A bounded real operator squaring to minus the identity defines a complex structure. If a map
intertwines two such structures modulo compact operators, its complex-linear part is a compact
perturbation.
-/

namespace OAI

@[expose] public section
noncomputable section

open Filter Topology

namespace Yamabe
open Index

structure ComplexStructure (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  toCLM : X →L[ℝ] X
  sq : ∀ x, toCLM (toCLM x) = -x

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

namespace ComplexStructure

instance : CoeFun (ComplexStructure X) (fun _ => X → X) := ⟨fun j => j.toCLM⟩
instance : TopologicalSpace (ComplexStructure X) := .induced toCLM inferInstance

variable {jx jx' : ComplexStructure X}

@[ext] theorem ext (h : ∀ x, jx x = jx' x) : jx = jx' := by
  obtain ⟨j, hj⟩ := jx
  obtain ⟨k, hk⟩ := jx'
  have : j = k := ContinuousLinearMap.ext h
  subst k; rfl

attribute [simp] sq

theorem inducing : IsInducing (@toCLM X _ _) := ⟨rfl⟩

@[fun_prop] theorem continuous_toCLM : Continuous (@toCLM X _ _) := inducing.continuous

theorem tendsto_iff {α : Type*} {l : Filter α} {j : α → ComplexStructure X} :
    Tendsto j l (𝓝 jx) ↔ Tendsto (fun t => (j t).toCLM) l (𝓝 jx.toCLM) :=
  inducing.tendsto_nhds_iff

instance : Neg (ComplexStructure X) where
  neg j := ⟨-j.toCLM, by simp⟩

@[simp] theorem neg_toCLM (j : ComplexStructure X) : (-j).toCLM = -j.toCLM := rfl

def prod (jx : ComplexStructure X) (jy : ComplexStructure Y) : ComplexStructure (X × Y) where
  toCLM := jx.toCLM.prodMap jy.toCLM
  sq _ := Prod.ext (jx.sq _) (jy.sq _)

@[simp] theorem prod_apply (jx : ComplexStructure X) (jy : ComplexStructure Y) (p : X × Y) :
    jx.prod jy p = (jx p.1, jy p.2) :=
  rfl

theorem continuous_prod : Continuous (Function.uncurry (@prod X Y _ _ _ _)) :=
  inducing.continuous_iff.mpr
    ((continuous_toCLM.comp continuous_fst).prod_mapL ℝ (continuous_toCLM.comp continuous_snd))

theorem tendsto_prod {α : Type*} {l : Filter α} {j : α → ComplexStructure X}
    {k : α → ComplexStructure Y} {jy : ComplexStructure Y}
    (h : Tendsto j l (𝓝 jx)) (hk : Tendsto k l (𝓝 jy)) :
    Tendsto (fun t => (j t).prod (k t)) l (𝓝 (jx.prod jy)) :=
  continuous_prod.continuousAt.tendsto.comp (h.prodMk_nhds hk)

section
variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

def pi (j : ∀ i, ComplexStructure (E i)) : ComplexStructure (∀ i, E i) where
  toCLM := .pi (fun i => (j i).toCLM ∘L .proj i)
  sq _ := funext fun i => (j i).sq _

@[simp] theorem pi_apply (j : ∀ i, ComplexStructure (E i)) (v : ∀ i, E i) (i : ι) :
    pi j v i = j i (v i) :=
  rfl

end

def I : ComplexStructure ℂ where
  toCLM := ContinuousLinearMap.mul ℝ ℂ Complex.I
  sq := by
    intro z
    change Complex.I * (Complex.I * z) = _
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]

@[simp] theorem I_apply (z : ℂ) : I z = Complex.I * z := rfl

def map (jx : ComplexStructure X) (e : X ≃L[ℝ] Y) : ComplexStructure Y where
  toCLM := e.toContinuousLinearMap ∘L jx.toCLM ∘L e.symm.toContinuousLinearMap
  sq := by simp

theorem map_apply (jx : ComplexStructure X) (e : X ≃L[ℝ] Y) (y : Y) :
    jx.map e y = e (jx (e.symm y)) :=
  rfl

@[simp] theorem map_apply_apply (jx : ComplexStructure X) (e : X ≃L[ℝ] Y) (x : X) :
    jx.map e (e x) = e (jx x) := by
  rw [map_apply, e.symm_apply_apply]

def restrict (j : ComplexStructure X) (S : Submodule ℝ X) (h : ∀ x ∈ S, j x ∈ S) :
    ComplexStructure S where
  toCLM := j.toCLM.restrict (fun _ hx => h _ hx)
  sq _ := Subtype.ext (j.sq _)

@[simp] theorem coe_restrict (j : ComplexStructure X) (S : Submodule ℝ X)
    (h : ∀ x ∈ S, j x ∈ S) (x : S) :
    (j.restrict S h x : X) = j x :=
  rfl

end ComplexStructure

/-- Complex-linear modulo compact operators. -/
def EssentiallyComplexLinear (L : X →L[ℝ] Y) (jx : ComplexStructure X)
    (jy : ComplexStructure Y) : Prop :=
  L ∘L jx.toCLM ≈ₖ jy.toCLM ∘L L

variable {L L' : X →L[ℝ] Y} {jx : ComplexStructure X} {jy : ComplexStructure Y} {jz : ComplexStructure Z}

namespace EssentiallyComplexLinear

theorem intertwines_mod_compact (h : EssentiallyComplexLinear L jx jy) :
    L ∘L jx.toCLM ≈ₖ jy.toCLM ∘L L := h

theorem of_comm (h : ∀ x, L (jx x) = jy (L x)) : EssentiallyComplexLinear L jx jy :=
  CompactDifference.of_eq (ContinuousLinearMap.ext h)

theorem id : EssentiallyComplexLinear (.id ℝ X) jx jx := of_comm fun _ => rfl

theorem congr (h : EssentiallyComplexLinear L jx jy) (hm : L ≈ₖ L') :
    EssentiallyComplexLinear L' jx jy :=
  (hm.symm.pre _).trans (h.intertwines_mod_compact.trans (hm.post _))

theorem of_finite_left [FiniteDimensional ℝ X] : EssentiallyComplexLinear L jx jy := by
  let A := L ∘L jx.toCLM - jy.toCLM ∘L L
  exact (isCompactOperator_id (E := X)).clm_comp A

theorem of_finite_right [FiniteDimensional ℝ Y] : EssentiallyComplexLinear L jx jy := by
  let A := L ∘L jx.toCLM - jy.toCLM ∘L L
  exact (isCompactOperator_id (E := Y)).comp_clm A

theorem comp {M : Y →L[ℝ] Z} (hm : EssentiallyComplexLinear M jy jz)
    (h : EssentiallyComplexLinear L jx jy) :
    EssentiallyComplexLinear (M ∘L L) jx jz :=
  (h.intertwines_mod_compact.post M).trans (hm.intertwines_mod_compact.pre L)

theorem add (h : EssentiallyComplexLinear L jx jy) (h' : EssentiallyComplexLinear L' jx jy) :
    EssentiallyComplexLinear (L + L') jx jy := by
  rw [EssentiallyComplexLinear, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  exact h.intertwines_mod_compact.add h'.intertwines_mod_compact

theorem smul (h : EssentiallyComplexLinear L jx jy) (r : ℝ) : EssentiallyComplexLinear
    (r • L) jx jy := by
  rw [EssentiallyComplexLinear, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
  exact h.intertwines_mod_compact.smul r

theorem prod {M : X →L[ℝ] Z} (h : EssentiallyComplexLinear L jx jy)
    (hm : EssentiallyComplexLinear M jx jz) :
    EssentiallyComplexLinear (L.prod M) jx (jy.prod jz) := by
  unfold EssentiallyComplexLinear
  have h1 : L.prod M ∘L jx.toCLM = (L ∘L jx.toCLM).prod (M ∘L jx.toCLM) := by ext; rfl; rfl
  have h2 : (jy.prod jz).toCLM ∘L L.prod M = (jy.toCLM ∘L L).prod (jz.toCLM ∘L M) := by
    ext; rfl; rfl
  rw [h1, h2]
  exact h.intertwines_mod_compact.prod hm.intertwines_mod_compact

theorem prodMap {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {M : Z →L[ℝ] W} {jw : ComplexStructure W} (h : EssentiallyComplexLinear L jx jy) (hm : EssentiallyComplexLinear M jz jw) :
    EssentiallyComplexLinear (L.prodMap M) (jx.prod jz) (jy.prod jw) :=
  (h.comp (L := .fst ℝ X Z) (.of_comm fun _ => rfl)).prod
    (hm.comp (L := .snd ℝ X Z) (.of_comm fun _ => rfl))

end EssentiallyComplexLinear

/-- The complex-linear part. -/
def complexLinearPart (L : X →L[ℝ] Y) (jx : ComplexStructure X) (jy : ComplexStructure Y) :
    X →L[ℝ] Y :=
  (1 / 2 : ℝ) • (L - jy.toCLM ∘L L ∘L jx.toCLM)

theorem complexLinearPart_apply (L : X →L[ℝ] Y) (jx : ComplexStructure X)
    (jy : ComplexStructure Y) (x : X) :
    complexLinearPart L jx jy x = (1 / 2 : ℝ) • (L x - jy (L (jx x))) :=
  rfl

theorem complexLinearPart_comm (L : X →L[ℝ] Y) (jx : ComplexStructure X)
    (jy : ComplexStructure Y) (x : X) :
    complexLinearPart L jx jy (jx x) = jy (complexLinearPart L jx jy x) := by
  simp [complexLinearPart_apply, add_comm]

theorem EssentiallyComplexLinear.complexLinearPart_mod_compact
    (h : EssentiallyComplexLinear L jx jy) : complexLinearPart L jx jy ≈ₖ L := by
  calc complexLinearPart L jx jy
    _ ≈ₖ (1 / 2 : ℝ) • (L - jy.toCLM ∘L jy.toCLM ∘L L) :=
      ((CompactDifference.rfl L).sub (h.intertwines_mod_compact.post jy.toCLM)).smul _
    _ = L := by ext; simp; rw [← add_smul]; norm_num

theorem complexLinearPart_eq (h : ∀ x, L (jx x) = jy (L x)) : complexLinearPart L jx jy = L := by
  ext x; simp [complexLinearPart_apply, h]; rw [← add_smul]; norm_num

theorem tendsto_complexLinearPart {α : Type*} {l : Filter α}
    {A : α → X →L[ℝ] Y} {j : α → ComplexStructure X} {k : α → ComplexStructure Y}
    (h : Tendsto A l (𝓝 L)) (hj : Tendsto j l (𝓝 jx)) (hk : Tendsto k l (𝓝 jy)) :
    Tendsto (fun t => complexLinearPart (A t) (j t) (k t)) l (𝓝 (complexLinearPart L jx jy)) := by
  have hc : Continuous (fun p : (X →L[ℝ] Y) × ComplexStructure X × ComplexStructure Y => complexLinearPart p.1 p.2.1 p.2.2) := by
    unfold complexLinearPart
    fun_prop
  exact hc.continuousAt.tendsto.comp (h.prodMk_nhds (hj.prodMk_nhds hk))

end Yamabe

end

end

end OAI
