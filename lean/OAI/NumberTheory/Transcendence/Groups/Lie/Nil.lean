module

public import OAI.NumberTheory.Transcendence.Groups.Lie.Cochar
public import OAI.NumberTheory.Transcendence.Groups.Structure.NilExp
import Mathlib.Algebra.Group.ForwardDiff

/-!
# Exponential and logarithm: basic Lie theory

Here we prove the basic results about additive one-parameter subgroups, in particular:
membership of `nilLog` in `lieOf`; functoriality of unipotence and `nilLog`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

attribute [local instance 100] LieRing.ofAssociativeRing

open Matrix ZTangent Multiplicative

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable {G : Subgroup (GL n ℂ)} {H : Subgroup (GL m ℂ)}
variable {X : Type} [Preaffine X]

theorem Regular.toNilLog {f : X → GL n ℂ} (hf : Regular f) :
    Regular fun z => Groups.nilLog (f z) := by
  unfold Groups.nilLog
  rw [← vRegular_matrix]
  refine VRegular.sum fun i _ => ?_
  simp only [Algebra.smul_def]
  exact vRegular_const.mul (((hf.units_val.sub regular_const).pow i).vMatrix)

theorem Regular.toNilExp {f : X → Matrix n n ℂ} (hf : Regular f)
    (hn : ∀ z, IsNilpotent (f z)) :
    Regular fun z => Groups.nilExp (f z) := by
  have ha {g : X → Matrix n n ℂ} (hg : Regular g) (hm : ∀ z, IsNilpotent (g z)) :
      Regular fun z => (Groups.nilExp (g z)).val := by
    simp only [nilExp_val_sum (hm _)]
    rw [← vRegular_matrix]
    refine VRegular.sum fun i _ => ?_
    simp only [Algebra.smul_def]
    exact vRegular_const.mul (hg.pow i).vMatrix
  refine regular_units_iff.mpr ⟨ha hf hn, ?_⟩
  simp only [← nilExp_neg]
  exact ha hf.neg (fun z => (hn z).neg)

@[simp]
theorem twist_nilLog (σ : GalC) (g : GL n ℂ) :
    twist σ (nilLog g) = nilLog (twist σ g) :=
  (nilLog_map σ.toRingHom g).symm

@[simp]
theorem twist_nilExp (σ : GalC) (x : Matrix n n ℂ) :
    twist σ (nilExp x) = nilExp (twist σ x) :=
  (nilExp_map σ.toRingHom x).symm

theorem ZTangent.deriv_nilExp {z : X} (D : ZTangent z) {f : X → Matrix n n ℂ}
    (hf : Regular f) (hn : ∀ y, IsNilpotent (f y)) (hz : f z = 0) :
    (D.deriv fun y => (nilExp (f y)).val) = D.deriv f := by
  let a (i : ℕ) : Matrix n n ℂ := algebraMap ℚ _ ((i.factorial : ℚ)⁻¹)
  have he (y : X) :
      (nilExp (f y)).val = ∑ i ∈ Finset.range (Fintype.card n + 2), a i * f y ^ i := by
    simp only [a, ← Algebra.smul_def, nilExp_val (hn y)]
    apply IsNilpotent.exp_eq_sum
    rw [pow_add, isNilpotent_iff_pow_card.mp (hn y), zero_mul]
  simp only [he]
  rw [D.deriv_sum (fun i _ => vRegular_const.mul (hf.pow i).vMatrix),
    Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
  · simp [a]
  · intro i _ hi
    rw [D.deriv_const_mul (hf.pow i).vMatrix]
    match i with
    | 0 => simp
    | 1 => contradiction
    | k + 2 =>
      simp_rw [pow_succ _ (k+1)]
      rw [D.deriv_mul (hf.pow _).vMatrix hf.vMatrix, hz]
      simp

theorem ZTangent.deriv_nilLog_of_isUnip {z : X} (D : ZTangent z) {f : X → GL n ℂ}
    (hf : Regular f) (hu : ∀ y, IsUnip (f y)) (hz : f z = 1) :
    (D.deriv fun y => nilLog (f y)) = D.deriv fun y => (f y).val := by
  have he := D.deriv_nilExp hf.toNilLog (fun y => isNilpotent_nilLog (hu y)) (by simp [hz])
  simpa [nilExp_nilLog (hu _)] using he.symm

variable {x : Matrix n n ℂ}

/-- The exponential one-parameter subgroup. -/
def nilExpHom (x : Matrix n n ℂ) (hx : IsNilpotent x) :
    Multiplicative ℂ →* GL n ℂ where
  toFun t := nilExp (toAdd t • x)
  map_one' := by simp
  map_mul' _ _ := nilExp_add_smul hx _ _

theorem regular_nilExpHom (hx : IsNilpotent x) :
    Regular (nilExpHom x hx) :=
  (regular_toAdd.smul regular_const).toNilExp (fun _ => hx.smul _)

theorem nilExpHom_apply (hx : IsNilpotent x) (t : Multiplicative ℂ) :
    nilExpHom x hx t = nilExp (toAdd t • x) := rfl

@[simp]
theorem nilExpHom_ofAdd_one (hx : IsNilpotent x) :
    nilExpHom x hx (ofAdd 1) = nilExp x := by
  simp [nilExpHom_apply]

/-- Derivative at the origin, direction 1. -/
def additiveDeriv (f : Multiplicative ℂ → GL n ℂ) : Matrix n n ℂ :=
  additiveDir.deriv fun t => (f t).val

theorem additiveDeriv_mem (f : Multiplicative ℂ →* GL n ℂ)
    (hf : Regular f) (h : ∀ t, f t ∈ G) :
    additiveDeriv f ∈ lieOf G :=
  deriv_mem_lieOf hf h (map_one f) additiveDir

@[simp]
theorem additiveDeriv_nilExpHom (hx : IsNilpotent x) :
    additiveDeriv (nilExpHom x hx) = x := by
  simp only [additiveDeriv, nilExpHom_apply]
  rw [additiveDir.deriv_nilExp (regular_toAdd.smul regular_const) (fun _ => hx.smul _) (by simp),
    additiveDir.deriv_smul regular_toAdd vRegular_const, additiveDir_eval]
  simp

theorem twist_additiveDeriv (σ : GalC) {f g : Multiplicative ℂ → GL n ℂ}
    (hf : Regular f) (hg : Regular g) (he : ∀ t, twist σ (f t) = g (twist σ t)) :
    twist σ (additiveDeriv f) = additiveDeriv g := by
  have h := (sigmaRegular_twist σ).deriv_matrix (twist_one σ) additiveDir
    hg.units_val hf.units_val (fun t => (congrArg Units.val (he t)).symm)
  rw [twist_additiveDir] at h
  exact h.symm

/-- An additive one-parameter subgroup always takes unipotent values.
We use that regular functions on the affine line are killed by iterated
forward differences. -/
theorem Regular.isUnip_additive {f : Multiplicative ℂ →* GL n ℂ} (hf : Regular f)
    (u : Multiplicative ℂ) :
    IsUnip (f u) := by
  let F (t : ℂ) := (f (ofAdd (t * toAdd u))).val
  have hr : Regular F :=
    hf.units_val.comp (regular_ofAdd.comp (regular_id.mul regular_const))
  choose p hp using fun i : n × n => regular_complex_iff.mp (hr.matrix_apply i.1 i.2)
  let a := (f u).val - 1
  have hs (t : ℂ) : F (t + 1) - F t = F t * a := by
    simp [F, a, add_mul, mul_sub]
  have he (i : n × n) (k : ℕ) (t : ℂ) :
      (fwdDiff (1 : ℂ))^[k] (p i).eval t = (F t * a ^ k) i.1 i.2 := by
    induction k generalizing t with
    | zero => simpa using hp i t
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rw [fwdDiff, ih, ih, ← Matrix.sub_apply, ← sub_mul, hs, mul_assoc, pow_succ']
  let d := (Finset.univ.sup fun i => (p i).natDegree) + 1
  refine ⟨d, ?_⟩
  ext i j
  have h := he (i, j) d 0
  have hlt : (p (i,j)).natDegree < d :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (p i).natDegree) (Finset.mem_univ _))
  rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hlt] at h
  simpa [F] using h.symm

theorem Regular.additive_eq (f : Multiplicative ℂ →* GL n ℂ) (hf : Regular f) :
    f = nilExpHom (nilLog (f (ofAdd 1)))
      (isNilpotent_nilLog (hf.isUnip_additive _)) :=
  additive_hom_ext hf (regular_nilExpHom _) (by
    rw [nilExpHom_ofAdd_one, nilExp_nilLog (hf.isUnip_additive _)])

theorem additiveDeriv_eq (f : Multiplicative ℂ →* GL n ℂ) (hf : Regular f) :
    additiveDeriv f = nilLog (f (ofAdd 1)) := by
  conv_lhs => rw [hf.additive_eq f]
  rw [additiveDeriv_nilExpHom]

theorem isNilpotent_additiveDeriv (f : Multiplicative ℂ →* GL n ℂ) (hf : Regular f) :
    IsNilpotent (additiveDeriv f) := by
  rw [additiveDeriv_eq f hf]
  exact isNilpotent_nilLog (hf.isUnip_additive _)

theorem additive_apply (f : Multiplicative ℂ →* GL n ℂ) (hf : Regular f)
    (t : Multiplicative ℂ) :
    f t = nilExp (toAdd t • additiveDeriv f) := by
  rw [additiveDeriv_eq f hf]
  exact DFunLike.congr_fun (hf.additive_eq f) t

theorem nilLog_additive (f : Multiplicative ℂ →* GL n ℂ) (hf : Regular f)
    (t : Multiplicative ℂ) :
    nilLog (f t) = toAdd t • additiveDeriv f := by
  rw [additive_apply f hf, nilLog_nilExp ((isNilpotent_additiveDeriv f hf).smul _)]

/-- Additive derivative as a Lie element. -/
def additiveLie (f : Multiplicative ℂ →* G) (hf : Regular f) : lieOf G :=
  tangentLie G (hf.dmapTo (map_one f) additiveDir)

theorem coe_additiveLie (f : Multiplicative ℂ →* G) (hf : Regular f) :
    (additiveLie f hf).val = additiveDeriv (fun t => (f t).val) :=
  tangentMat_dmapTo hf (map_one f) additiveDir

theorem lieMap_additiveLie (p : G →* H) (hp : Regular p)
    (f : Multiplicative ℂ →* G) (hf : Regular f) :
    lieMap p hp (additiveLie f hf) = additiveLie (p.comp f) (hp.comp hf) := by
  rw [additiveLie, lieMap_tangentLie, Regular.dmapTo_dmapTo]
  rfl

theorem lieMatrixMap_additiveLie (p : G →* GL m ℂ) (hp : Regular p)
    (f : Multiplicative ℂ →* G) (hf : Regular f) :
    lieMatrixMap p hp (additiveLie f hf) = additiveDeriv (p.comp f) := by
  rw [additiveLie, lieMatrixMap_tangentLie, dmapTo_deriv _ _ _ hp.units_val.vMatrix]
  rfl

namespace ZClosed

variable (hG : ZClosed (G : Set (GL n ℂ)))
include hG

theorem nilExp_smul_mem_of_mem (hx : IsNilpotent x) (hm : nilExp x ∈ G)
    (t : ℂ) : nilExp (t • x) ∈ G :=
  additive_hom_mem_of_one (regular_nilExpHom hx) hG
    (by rwa [nilExpHom_ofAdd_one]) (ofAdd t)

theorem mem_lieOf_of_nilExp_mem (hx : IsNilpotent x) (hm : nilExp x ∈ G) :
    x ∈ lieOf G := by
  rw [← additiveDeriv_nilExpHom hx]
  exact additiveDeriv_mem _ (regular_nilExpHom hx)
    (fun _ => hG.nilExp_smul_mem_of_mem hx hm _)

theorem nilLog_mem {g : GL n ℂ} (hm : g ∈ G) (hu : IsUnip g) :
    nilLog g ∈ lieOf G :=
  hG.mem_lieOf_of_nilExp_mem (isNilpotent_nilLog hu) (by rwa [nilExp_nilLog hu])

theorem exists_additive {g : G} (hu : IsUnip g.val) :
    ∃ f : Multiplicative ℂ →* G, Regular f ∧ f (ofAdd 1) = g := by
  have hx := isNilpotent_nilLog hu
  have h : ∀ t, nilExpHom _ hx t ∈ G :=
    fun t => hG.nilExp_smul_mem_of_mem hx (by rw [nilExp_nilLog hu]; exact g.prop) (toAdd t)
  exact ⟨(nilExpHom _ hx).codRestrict G h, (regular_nilExpHom hx).subtype_mk h,
    Subtype.ext ((nilExpHom_ofAdd_one hx).trans (nilExp_nilLog hu))⟩

theorem map_isUnip (p : G →* GL m ℂ) (hp : Regular p)
    {g : G} (hu : IsUnip g.val) : IsUnip (p g) := by
  obtain ⟨f, hf, rfl⟩ := hG.exists_additive hu
  exact Regular.isUnip_additive (f := p.comp f) (hp.comp hf) _

theorem char_isUnip (χ : G →* ℂˣ) (hc : Regular χ)
    {g : G} (hu : IsUnip g.val) : χ g = 1 := by
  obtain ⟨f, hf, rfl⟩ := hG.exists_additive hu
  exact DFunLike.congr_fun (additive_char_eq_one (χ.comp f) (hc.comp hf)) _

theorem lieMatrixMap_nilLog (p : G →* GL m ℂ) (hp : Regular p)
    (g : G) (hu : IsUnip g.val) :
    lieMatrixMap p hp ⟨nilLog g.val, hG.nilLog_mem g.prop hu⟩ = nilLog (p g) := by
  obtain ⟨f, hf, rfl⟩ := hG.exists_additive hu
  have he : (additiveLie f hf).val = nilLog (f (ofAdd 1)).val :=
    (coe_additiveLie f hf).trans (additiveDeriv_eq (G.subtype.comp f) hf.subtype_val)
  convert lieMatrixMap_additiveLie p hp f hf using 1
  · exact congrArg (lieMatrixMap p hp) (Subtype.ext he.symm)
  · exact (additiveDeriv_eq (p.comp f) (hp.comp hf)).symm

theorem lieMap_nilLog (p : G →* H) (hp : Regular p)
    (g : G) (hu : IsUnip g.val) :
    (lieMap p hp ⟨nilLog g.val, hG.nilLog_mem g.prop hu⟩).val = nilLog (p g).val :=
  hG.lieMatrixMap_nilLog (H.subtype.comp p) hp.subtype_val g hu

theorem map_nilExp (p : G →* GL m ℂ) (hp : Regular p)
    (x : lieOf G) (hx : IsNilpotent x.val) (hm : nilExp x.val ∈ G) :
    IsNilpotent (lieMatrixMap p hp x) ∧
    p ⟨nilExp x.val, hm⟩ = nilExp (lieMatrixMap p hp x) := by
  let g : G := ⟨nilExp x.val, hm⟩
  have hu := isUnip_nilExp x.val
  have he : (⟨nilLog g.val, hG.nilLog_mem hm hu⟩ : lieOf G) = x :=
    Subtype.ext (nilLog_nilExp hx)
  have hd := hG.lieMatrixMap_nilLog p hp g hu
  rw [he] at hd
  have hv : IsUnip (p g) := hG.map_isUnip p hp hu
  rw [hd]
  exact ⟨isNilpotent_nilLog hv, (nilExp_nilLog hv).symm⟩

end ZClosed

theorem zClosed_nilpotent :
    ZClosed {x : Matrix n n ℂ | IsNilpotent x} := by
  simp only [isNilpotent_iff_pow_card]
  exact (regular_id'.pow _).zClosed_eq regular_const

theorem zClosed_isUnip :
    ZClosed {g : GL n ℂ | IsUnip g} :=
  zClosed_nilpotent.preimage (regular_units_val.sub regular_const)

theorem Unipotent.of_le (hu : Unipotent G) {G' : Subgroup (GL n ℂ)} (h : G' ≤ G) :
    Unipotent G' :=
  fun _ hg => hu (h hg)

theorem twist_isUnip (σ : GalC) {g : GL n ℂ} (hu : IsUnip g) : IsUnip (twist σ g) :=
  hu.map σ.toRingHom

/-- Conjugation on matrices. -/
def conjMatrix (g : GL n ℂ) : Matrix n n ℂ ≃ₐ[ℂ] Matrix n n ℂ :=
  MulSemiringAction.toAlgEquiv _ _ (ConjAct.toConjAct g)

theorem conjMatrix_apply (g : GL n ℂ) (x : Matrix n n ℂ) :
    conjMatrix g x = g.val * x * (g⁻¹).val := rfl

theorem nilExp_conj (g : GL n ℂ) (x : Matrix n n ℂ) :
    nilExp (g.val * x * (g⁻¹).val) = g * nilExp x * g⁻¹ :=
  (map_nilExp (conjMatrix g).toAlgHom.toRingHom (conjMatrix g).injective x).symm.trans
    (Units.ext rfl)

theorem nilLog_conj (g h : GL n ℂ) :
    nilLog (g * h * g⁻¹) = g.val * nilLog h * (g⁻¹).val :=
  (map_nilLog (conjMatrix g).toAlgHom.toRingHom h).symm

theorem IsUnip.conj {h : GL n ℂ} (hu : IsUnip h) (g : GL n ℂ) :
    IsUnip (g * h * g⁻¹) := by
  have hn := IsNilpotent.map hu (conjMatrix g)
  rw [map_sub, map_one] at hn
  exact hn

end OAI.NumberTheory.Transcendence.Groups
