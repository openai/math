module

public import OAI.NumberTheory.Langlands.MGL.AdelicBasic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Adelic GL as archimedean and finite factors
-/

@[expose] public section

noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.MGL

open Langlands

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

local notation "G" => MGL n (Adele F)

lemma mem_finGL_iff_arch {g : G} : g ∈ FinGL n F ↔ arch g = 1 :=
  mem_finGL.trans (funext_iff (f := arch g)).symm

lemma commute_ofArch (a : ArchGL n F) {g : G} (hg : g ∈ FinGL n F) :
    Commute (ofArch a) g := by
  apply ext_eval
  intro v
  rw [map_mul, map_mul]
  cases v with
  | finite v =>
    rw [show eval (.finite v) (ofArch a) = 1 from eval_ofArch_finite ..,
      mul_one, one_mul]
  | infinite v =>
    rw [show eval (.infinite v) g = 1 from mem_finGL.mp hg v,
      mul_one, one_mul]

lemma continuous_arch : Continuous (arch : G → _) :=
  continuous_pi fun v => continuous_eval v.toPlace

lemma continuous_ofArch : Continuous (ofArch : ArchGL n F → _) := by
  classical
  suffices ∀ s : Finset (InfinitePlace F),
      Continuous (fun g : ArchGL n F => ofArch (fun v => if v ∈ s then g v else 1)) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, ↓reduceIte]
    exact continuous_const
  | @insert v s hv ih =>
    refine ((continuous_single v.toPlace |>.comp (continuous_apply v)).mul ih).congr
      (fun g => ?_)
    apply ext_eval
    intro w
    rw [Pi.mul_apply, map_mul, Function.comp_apply]
    cases w with
    | finite w =>
      change eval w.toPlace _ * eval w.toPlace _ = eval w.toPlace _
      rw [eval_ofArch_finite, eval_ofArch_finite, eval_single_of_ne (by simp), mul_one]
    | infinite w =>
      change eval w.toPlace _ * eval w.toPlace _ = eval w.toPlace _
      rw [eval_ofArch_infinite, eval_ofArch_infinite]
      by_cases h : w = v
      · subst w; simp [hv]
      · rw [eval_single_of_ne (by simpa), one_mul]
        simp [h]

instance isClosed_finGL : IsClosed (FinGL n F : Set G) := by
  rw [show (FinGL n F : Set G) = {g | arch g = 1} from Set.ext fun _ => mem_finGL_iff_arch]
  exact isClosed_eq continuous_arch continuous_const

instance : LocallyCompactSpace (FinGL n F) :=
  isClosed_finGL.locallyCompactSpace

variable (n F) in
/-- Splitting adelic GL into its archimedean and finite factors. -/
def adelProdEquiv : G ≃ₜ* (ArchGL n F × FinGL n F) :=
  ContinuousMulEquiv.symm {
    toFun := fun p => ofArch p.1 * p.2.val
    map_mul' := fun p q => by
      rw [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul]
      simp only [mul_assoc]
      rw [← mul_assoc p.2.val (ofArch q.1), ← (commute_ofArch q.1 p.2.property).eq, mul_assoc]
    invFun := fun g => (arch g, ⟨(ofArch (arch g))⁻¹ * g,
      mem_finGL_iff_arch.mpr (by rw [map_mul, map_inv, arch_ofArch, inv_mul_cancel])⟩)
    left_inv := fun p => by
      have e : arch (ofArch p.1 * p.2.val) = p.1 := by
        rw [map_mul, arch_ofArch, mem_finGL_iff_arch.mp p.2.property, mul_one]
      refine Prod.ext e (Subtype.ext ?_)
      change (ofArch (arch _))⁻¹ * _ = _
      rw [e, inv_mul_cancel_left]
    right_inv := fun g => mul_inv_cancel_left _ g
    continuous_toFun := (continuous_ofArch.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
    continuous_invFun := continuous_arch.prodMk
      (((continuous_ofArch.comp continuous_arch).inv.mul continuous_id).subtype_mk _)
  }

/-- Projection to finite places. -/
def finite : G →* FinGL n F where
  toFun g := (adelProdEquiv n F g).2
  map_one' := by rw [map_one]; rfl
  map_mul' _ _ := by rw [map_mul]; rfl

lemma continuous_finite : Continuous (finite : G → _) :=
  (adelProdEquiv n F).continuous.snd

lemma adelProdEquiv_apply (g : G) :
    adelProdEquiv n F g = (arch g, finite g) := rfl

lemma adelProdEquiv_symm_apply (p) :
    (adelProdEquiv n F).symm p = ofArch p.1 * p.2.val := rfl

lemma ofArch_mul_finite (g : G) : ofArch (arch g) * (finite g).val = g :=
  (adelProdEquiv n F).symm_apply_apply g

lemma finite_val (g : G) : (finite g).val = (ofArch (arch g))⁻¹ * g :=
  rfl

@[simp]
lemma finite_ofArch (a : ArchGL n F) : finite (ofArch a) = 1 :=
  Subtype.ext (by rw [finite_val, arch_ofArch, inv_mul_cancel]; rfl)

@[simp]
lemma arch_coe_finGL (g : FinGL n F) : arch g.val = 1 :=
  mem_finGL_iff_arch.mp g.property

@[simp]
lemma finite_coe_finGL (g : FinGL n F) : finite g.val = g :=
  Subtype.ext (by rw [finite_val, arch_coe_finGL, map_one, inv_one, one_mul])

lemma eval_finite (g : G) (v : FinPlace F) :
    eval v.toPlace (finite g).val = eval v.toPlace g := by
  rw [finite_val, map_mul, map_inv, eval_ofArch_finite, inv_one, one_mul]

end OAI.NumberTheory.Langlands.MGL
