module

public import OAI.NumberTheory.Transcendence.Groups.Lie.Torus
public import OAI.NumberTheory.Transcendence.Groups.Group.Descent
public import Mathlib.LinearAlgebra.FreeModule.PID
import OAI.NumberTheory.Transcendence.Groups.Motion.Power
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Characters and diagonalizable groups

Finite generation of characters; points of a diagonalizable group, splitting
of tori, tangent spaces, and cocharacter lattice.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Function Set Module

attribute [local instance 100] LieRing.ofAssociativeRing

section Characters
variable {X : Type} [Group X] [Preaffine X]

/-- Evaluate all regular characters. -/
def charEval (X : Type) [Group X] [Preaffine X] : X →* (characters X →* ℂˣ) where
  toFun x :=
    { toFun := fun χ => χ.val x
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  map_one' := MonoidHom.ext fun χ => map_one χ.val
  map_mul' x y := MonoidHom.ext fun χ => map_mul χ.val x y

lemma charEval_apply (x : X) (χ : characters X) : charEval X x χ = χ.val x := rfl

/-- The monomials of the group algebra of characters act as coordinate functions. -/
def charCoord (X : Type) [Group X] [Preaffine X] : characters X →* coords X where
  toFun χ := ⟨charFn χ.val, (mem_characters.mp χ.prop).charFn.mem_coords⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def charAlgebraMap (X : Type) [Group X] [Preaffine X] :
    MonoidAlgebra ℂ (characters X) →ₐ[ℂ] coords X :=
  MonoidAlgebra.lift ℂ _ _ (charCoord X)

lemma charAlgebraMap_of (χ : characters X) :
    charAlgebraMap X (MonoidAlgebra.of ℂ _ χ) = charCoord X χ :=
  MonoidAlgebra.lift_of ..

lemma charAlgebraMap_injective : Injective (charAlgebraMap X) := by
  refine LinearMap.injective_of_linearIndependent (f := (charAlgebraMap X).toLinearMap)
    (MonoidAlgebra.basis _ ℂ).span_eq
    (.of_comp (coords X).val.toLinearMap ?_)
  suffices e : charFn ∘ Subtype.val =
      (coords X).val.toLinearMap ∘ ((charAlgebraMap X).toLinearMap ∘ MonoidAlgebra.basis _ _) by
    rw [← e]
    exact linearIndependent_charFn.comp _ Subtype.val_injective
  funext χ
  change charFn χ.val = (charAlgebraMap X (MonoidAlgebra.basis _ _ χ)).val
  rw [MonoidAlgebra.basis_apply]
  exact congrArg Subtype.val (charAlgebraMap_of χ).symm

namespace Diagonalizable

lemma charAlgebraMap_bijective (h : Diagonalizable X) : Bijective (charAlgebraMap X) := by
  have h' : coords X ≤ (charAlgebraMap X).range.map (coords X).val := by
    refine h.ge.trans (charAlg_le.mpr fun χ hχ => ?_)
    exact ⟨_, ⟨_, charAlgebraMap_of ⟨χ,hχ⟩⟩, rfl⟩
  refine ⟨charAlgebraMap_injective, fun y => ?_⟩
  obtain ⟨_,⟨x,rfl⟩,hy⟩ := h' y.prop
  exact ⟨x, Subtype.ext hy⟩

/-- Points of a diagonalizable group are dual to characters. -/
lemma charEval_bijective [Affine X] (h : Diagonalizable X) : Bijective (charEval X) := by
  refine ⟨fun _ _ he => h.ext (fun χ hχ => DFunLike.congr_fun he ⟨χ,hχ⟩), fun f => ?_⟩
  let e := AlgEquiv.ofBijective (charAlgebraMap X) h.charAlgebraMap_bijective
  let p := MonoidAlgebra.lift ℂ ℂ _ ((Units.coeHom ℂ).comp f)
  obtain ⟨x,hx⟩ := (Affine.bijective_point X).2 (p.comp e.symm.toAlgHom)
  refine ⟨x, MonoidHom.ext fun χ => Units.ext ?_⟩
  let t := MonoidAlgebra.of ℂ _ χ
  have ht : e t = charCoord X χ := charAlgebraMap_of χ
  change point x (charCoord X χ) = _
  rw [hx, ← ht, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
  exact MonoidAlgebra.lift_of ..

end Diagonalizable

variable [Affine X] [RegularMul X]

omit [RegularMul X] in
private lemma charKernelFinite (s : Set (X →* ℂˣ)) (hs : ∀ χ ∈ s, Regular χ) :
    ∃ t : Set (X →* ℂˣ), t ⊆ s ∧ t.Finite ∧
      ∀ x : X, (∀ χ ∈ t, χ x = 1) → (∀ χ ∈ s, χ x = 1) := by
  obtain ⟨u, hu⟩ := exists_finite_iInter_zClosed
    (fun χ : s => (hs _ χ.prop).zClosed_ker)
  refine ⟨_, ?_, u.finite_toSet.image Subtype.val, fun x hx χ hχ => ?_⟩
  · rintro _ ⟨χ,-,rfl⟩
    exact χ.prop
  · have : x ∈ ⋂ ψ : s, (ψ.val.ker : Set X) := by
      rw [← hu]
      exact mem_iInter₂.mpr fun ψ hψ => hx ψ.val ⟨_,hψ,rfl⟩
    exact mem_iInter.mp this ⟨χ,hχ⟩

/-- Joint kernel controls generation of the character lattice. -/
lemma mem_closure_characters (s : Set (X →* ℂˣ)) (hs : ∀ χ ∈ s, Regular χ)
    {χ : X →* ℂˣ} (hχ : Regular χ)
    (h : ∀ x, (∀ ψ ∈ s, ψ x = 1) → χ x = 1) :
    χ ∈ Subgroup.closure s := by
  obtain ⟨t, hts, hfin, ht⟩ := charKernelFinite s hs
  let := hfin.fintype
  let f : X →* (t → ℂˣ) := MonoidHom.pi (fun χ => χ.val)
  have hf : Regular f := regular_monoidHom_pi (fun ψ => hs _ (hts ψ.prop))
  have hp : (coords (t → ℂˣ)).map (functionPull f) ≤ charAlg (Subgroup.closure s) := by
    rw [Subalgebra.map_le]
    refine iSup_le fun ψ => Subalgebra.map_le.mpr ?_
    have := Subalgebra.map_le.mp
      (pull_units_le_charAlg _ ψ.val (Subgroup.subset_closure (hts ψ.prop)))
    exact this
  have hr : charCoord X ⟨χ,hχ⟩ ∈ range hf.pull := by
    rw [hf.range_pull_iff]
    intro x y hy
    have hy' : χ y = 1 :=
      h y (ht y (fun ψ hψ => congrFun (show f y = 1 from hy) ⟨ψ,hψ⟩))
    change (χ (x * y) : ℂ) = _
    rw [map_mul, hy', mul_one]
    rfl
  obtain ⟨a,ha⟩ := hr
  exact charFn_mem_charAlg.mp (hp ⟨a.val, a.prop, congrArg Subtype.val ha⟩)

/-- The abstract group of regular characters is finitely generated. -/
lemma fg_characters : (characters X).FG := by
  obtain ⟨t, hs, hfin, ht⟩ := charKernelFinite (characters X : Set (X →* ℂˣ))
    (fun _ h => h)
  have he : Subgroup.closure t = characters X :=
    le_antisymm ((Subgroup.closure_le _).mpr hs) (fun χ hχ =>
      mem_closure_characters t (fun _ h => hs h) hχ (fun x hx => ht x hx χ hχ))
  exact ⟨hfin.toFinset, by rw [Finite.coe_toFinset, he]⟩

lemma finite_characters_module : Module.Finite ℤ (Additive (characters X)) := by
  have := (Group.fg_iff_subgroup_fg _).mpr (fg_characters (X := X))
  infer_instance

variable [RegularInv X]

lemma isMulTorsionFree_characters (h : ZConnected (univ : Set X)) :
    IsMulTorsionFree (characters X) := by
  refine ⟨fun n hn χ ψ he => Subtype.ext (MonoidHom.ext fun x => ?_)⟩
  have hx : x ∈ zClosure (range fun x : X => x ^ n) := h.zClosure_range_pow hn ▸ trivial
  apply (mem_characters.mp χ.prop).eqOn_zClosure (mem_characters.mp ψ.prop) _ hx
  rintro _ ⟨y,rfl⟩
  rw [map_pow, map_pow]
  exact congrArg (fun z => z.val y) he

lemma free_characters (h : ZConnected (univ : Set X)) :
    Module.Free ℤ (Additive (characters X)) := by
  have := finite_characters_module (X := X)
  have := isMulTorsionFree_characters h
  apply Module.free_of_finite_type_torsion_free'

lemma Diagonalizable.split_model (hd : Diagonalizable X)
    (hc : ZConnected (univ : Set X)) :
    ∃ (d : ℕ) (e : X ≃* (Fin d → ℂˣ)), Regular e ∧ Regular e.symm := by
  have := finite_characters_module (X := X)
  have := free_characters hc
  let d := finrank ℤ (Additive (characters X))
  let b := finBasis ℤ (Additive (characters X))
  let f := MonoidHom.pi (fun i : Fin d => (b i).toMul.val)
  have hf : Bijective f := by
    constructor
    · intro x y h
      let L (z : X) := (charEval X z).toAdditive.toIntLinearMap
      have he : L x = L y := b.ext fun i => Additive.ofMul.injective.eq_iff.mpr (congrFun h i)
      exact hd.charEval_bijective.1
        (MonoidHom.ext fun χ => Additive.ofMul.injective (DFunLike.congr_fun he (.ofMul χ)))
    · intro t
      let L := b.constr ℤ (fun i => Additive.ofMul (t i))
      obtain ⟨x,hx⟩ := hd.charEval_bijective.2 (MonoidHom.toAdditive.symm L.toAddMonoidHom)
      refine ⟨x, funext fun i => ?_⟩
      change charEval X x _ = _
      rw [hx]
      apply Additive.ofMul.injective
      exact b.constr_basis ℤ _ i
  let e := MulEquiv.ofBijective f hf
  have he : Regular e := regular_monoidHom_pi (fun i => (b i).toMul.prop)
  exact ⟨d,e,he,he.symm_mulEquiv⟩

end Characters

section Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)}

/-- Differential of a character on the matrix Lie algebra. -/
def charLieDeriv (χ : G →* ℂˣ) : Dual ℂ (lieOf G) :=
  (charDeriv χ).comp (tangentLie G).symm.toLinearMap

lemma charLieDeriv_cocharLie (χ : G →* ℂˣ) (hχ : Regular χ)
    (f : ℂˣ →* G) (hf : Regular f) (a : ℤ) (h : zpowGroupHom a = χ.comp f) :
    charLieDeriv χ (cocharLie f hf) = a := by
  rw [← charDeriv_zpowGroupHom, h, charDeriv_comp _ hχ _ hf]
  simp [charLieDeriv, cocharLie]

lemma charLieDeriv_cocharLie_iff (χ : G →* ℂˣ) (hχ : Regular χ)
    (f : ℂˣ →* G) (hf : Regular f) (a : ℤ) :
    charLieDeriv χ (cocharLie f hf) = a ↔ ∀ t, χ (f t) = t ^ a := by
  obtain ⟨b,hb⟩ := (regular_iff_zpowGroupHom _).mp (hχ.monoidHom_comp hf)
  rw [charLieDeriv_cocharLie _ hχ _ hf _ hb, Int.cast_inj]
  change _ ↔ ∀ t, (χ.comp f) t = zpowGroupHom a t
  rw [← hb, ← DFunLike.ext_iff, zpowGroupHom_injective.eq_iff]

lemma cocharLie_mem_cocharacters (f : ℂˣ →* G) (hf : Regular f) :
    (cocharLie f hf).val ∈ cocharacters G := by
  rw [coe_cocharLie]
  exact cocharDeriv_mem_cocharacters (G.subtype.comp f) hf.subtype_val (fun _ => (f _).prop)

lemma IsTorus.coe_mem_cocharacters (h : IsTorus T) {x : lieOf T} :
    x.val ∈ cocharacters T ↔ ∃ (f : ℂˣ →* T) (hf : Regular f), cocharLie f hf = x := by
  constructor
  · intro hx
    obtain ⟨f,hf,hm,he⟩ := h.mem_cocharacters.mp hx
    exact ⟨f.codRestrict _ hm, hf.subtype_mk _, Subtype.ext (by erw [coe_cocharLie]; exact he)⟩
  · rintro ⟨f,hf,rfl⟩
    exact cocharLie_mem_cocharacters f hf

lemma IsTorus.split (h : IsTorus T) :
    ∃ (d : ℕ) (e : T ≃* (Fin d → ℂˣ)), Regular e ∧ Regular e.symm := by
  have := h.closed.affine_subgroup
  exact h.diagonalizable.split_model h.connected.univ_subgroup

/-- A splitting over ℂ. -/
structure TorusCoordinates (T : Subgroup (GL n ℂ)) (ι : Type) where
  torus : IsTorus T
  equiv : T ≃* (ι → ℂˣ)
  regular : Regular equiv
  inverse : Regular equiv.symm

lemma IsTorus.exists_coordinates (h : IsTorus T) :
    ∃ d, Nonempty (TorusCoordinates T (Fin d)) := by
  obtain ⟨d,e,he,hi⟩ := h.split
  exact ⟨d,⟨⟨h,e,he,hi⟩⟩⟩

namespace TorusCoordinates

open ZTangent

variable {ι : Type} (c : TorusCoordinates T ι)
include c

def char (i : ι) : T →* ℂˣ :=
  (Pi.evalMonoidHom _ i).comp c.equiv.toMonoidHom

lemma regular_char (i : ι) : Regular (c.char i) :=
  (regular_apply i).comp c.regular

def power (m : ι → ℤ) : ℂˣ →* T :=
  c.equiv.symm.toMonoidHom.comp (MonoidHom.pi fun i => zpowGroupHom (m i))

lemma regular_power (m : ι → ℤ) : Regular (c.power m) :=
  c.inverse.comp (regular_monoidHom_pi fun _ => regular_id'.zpow _)

lemma equiv_power (m : ι → ℤ) (t : ℂˣ) (i : ι) : c.equiv (c.power m t) i = t ^ m i :=
  congrFun (c.equiv.apply_symm_apply _) i

variable [Fintype ι]

/-- Lie coordinates in a splitting. -/
def lieEquiv : lieOf T ≃ₗ[ℂ] (ι → ℂ) :=
  (tangentLie T).symm ≪≫ₗ
    ({ c.regular.dmapTo (map_one c.equiv) with
        invFun := c.inverse.dmapTo (map_one c.equiv.symm)
        left_inv := c.regular.dmapTo_leftInverse c.inverse _ _ c.equiv.left_inv
        right_inv := c.inverse.dmapTo_leftInverse c.regular _ _ c.equiv.right_inv } :
      ZTangent (1 : T) ≃ₗ[ℂ] ZTangent (1 : ι → ℂˣ)) ≪≫ₗ
    piEquiv 1 ≪≫ₗ LinearEquiv.piCongrRight fun _ => unitsEquiv _

lemma lieEquiv_apply (x : lieOf T) (i : ι) : c.lieEquiv x i = charLieDeriv (c.char i) x := by
  let D := (tangentLie T).symm x
  simp only [lieEquiv, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
    unitsEquiv_apply]
  rw [ZTangent.piEquiv_apply]
  change ((c.regular_char i).dmapTo (map_one _) D).eval Units.val =
    charDeriv (c.char i) D
  rw [charDeriv_eq, Regular.dmapTo_eval _ _ _ regular_units_val]

def lambda : (ι → ℤ) →ₗ[ℤ] lieOf T :=
  c.lieEquiv.symm.toLinearMap.restrictScalars ℤ ∘ₗ
    LinearMap.pi (fun i => (Algebra.linearMap ℤ ℂ).comp (LinearMap.proj i))

lemma lieEquiv_lambda (m : ι → ℤ) (i : ι) :
    c.lieEquiv (c.lambda m) i = m i := by
  unfold lambda
  simp

lemma cocharLie_power (m : ι → ℤ) :
    cocharLie (c.power m) (c.regular_power m) = c.lambda m := by
  refine c.lieEquiv.injective (funext fun i => ?_)
  rw [lieEquiv_lambda, lieEquiv_apply, charLieDeriv_cocharLie_iff _ (c.regular_char i)]
  exact fun t => c.equiv_power m t i

lemma mem_cocharacters (x : lieOf T) :
    x.val ∈ cocharacters T ↔ ∃ m : ι → ℤ, ∀ i, c.lieEquiv x i = m i := by
  constructor
  · intro hx
    obtain ⟨f,hf,rfl⟩ := c.torus.coe_mem_cocharacters.mp hx
    choose m hm using fun i =>
      (regular_iff_zpowGroupHom _).mp ((c.regular_char i).monoidHom_comp hf)
    refine ⟨m, fun i => ?_⟩
    rw [lieEquiv_apply]
    exact charLieDeriv_cocharLie _ (c.regular_char i) _ hf _ (hm i)
  · rintro ⟨m,hm⟩
    refine c.torus.coe_mem_cocharacters.mpr ⟨_, c.regular_power m, ?_⟩
    rw [cocharLie_power]
    exact c.lieEquiv.injective (funext fun i => by rw [lieEquiv_lambda, hm])

lemma lambda_mem (m : ι → ℤ) : (c.lambda m).val ∈ cocharacters T :=
  (c.mem_cocharacters _).mpr ⟨_, c.lieEquiv_lambda m⟩

def latticeMap : (ι → ℤ) →ₗ[ℤ] cocharacters T where
  toFun m := ⟨_, c.lambda_mem m⟩
  map_add' u v := Subtype.ext (congrArg (fun t : lieOf T => t.val) (map_add c.lambda u v))
  map_smul' a u := Subtype.ext (congrArg (fun t : lieOf T => t.val) (map_smul c.lambda a u))

lemma latticeMap_bijective : Bijective c.latticeMap := by
  constructor
  · intro u v h
    have he : c.lambda u = c.lambda v := Subtype.ext (congrArg (fun t : cocharacters T => t.val) h)
    funext i
    have he := congrArg (fun x => c.lieEquiv x i) he
    simpa only [lieEquiv_lambda, Int.cast_inj] using he
  · rintro ⟨x,hx⟩
    let x' : lieOf T := ⟨_, cocharacters_le_lieOf T hx⟩
    obtain ⟨m,hm⟩ := (c.mem_cocharacters x').mp hx
    have he : c.lambda m = x' :=
      c.lieEquiv.injective (funext fun i => by rw [lieEquiv_lambda, hm])
    exact ⟨m, Subtype.ext (congrArg (fun t : lieOf T => t.val) he)⟩

def lattice : (ι → ℤ) ≃ₗ[ℤ] cocharacters T :=
  LinearEquiv.ofBijective _ c.latticeMap_bijective

lemma coe_lattice (m : ι → ℤ) : (c.lattice m).val = (c.lambda m).val := rfl

lemma basis :
    ∃ (b : Basis ι ℂ (lieOf T)) (a : Basis ι ℤ (cocharacters T)),
      ∀ i, (b i).val = (a i).val := by
  classical
  refine ⟨(Pi.basisFun ℂ ι).map c.lieEquiv.symm,
    (Pi.basisFun ℤ ι).map c.lattice, fun i => ?_⟩
  simp only [Basis.map_apply, coe_lattice]
  apply congrArg Subtype.val
  apply c.lieEquiv.injective
  funext j
  rw [lieEquiv_lambda, LinearEquiv.apply_symm_apply]
  simp [Pi.single_apply]

end TorusCoordinates

lemma IsTorus.basis (h : IsTorus T) :
    ∃ (d : ℕ) (b : Basis (Fin d) ℂ (lieOf T)) (a : Basis (Fin d) ℤ (cocharacters T)),
      ∀ i, (b i).val = (a i).val := by
  obtain ⟨d,⟨c⟩⟩ := h.exists_coordinates
  exact ⟨d, c.basis⟩

lemma IsTorus.through (h : IsTorus T) {d : ℕ} (hd : 0 < d) {ζ : ℂˣ} (hζ : orderOf ζ = d)
    {t} (ht : t ∈ T) (he : t ^ d = 1) :
    ∃ f : ℂˣ →* GL n ℂ, Regular f ∧ (∀ z, f z ∈ T) ∧ f ζ = t := by
  let : NeZero d := ⟨hd.ne'⟩
  have hprim : IsPrimitiveRoot (ζ : ℂ) d := by
    rw [← hζ, ← orderOf_units]
    exact IsPrimitiveRoot.orderOf _
  obtain ⟨r, ⟨c⟩⟩ := h.exists_coordinates
  let t' : T := ⟨t,ht⟩
  have he' : t' ^ d = 1 := Subtype.ext he
  have (i : Fin r) : ∃ m : ℤ, ζ ^ m = c.equiv t' i := by
    have hi : (c.char i t' : ℂ) ^ d = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, he', map_one]
      rfl
    obtain ⟨m,-,hm⟩ := hprim.eq_pow_of_pow_eq_one hi
    exact ⟨m, by rw [zpow_natCast]; exact Units.ext hm⟩
  choose m hm using this
  refine ⟨T.subtype.comp (c.power m), (c.regular_power m).subtype_val,
    fun z => (c.power m z).prop, ?_⟩
  have he : c.power m ζ = t' :=
    c.equiv.injective (funext fun i => by rw [c.equiv_power, hm])
  exact congrArg Subtype.val he

variable {m : Type} [Fintype m] [DecidableEq m] {H S : Subgroup (GL m ℂ)}

lemma charLieDeriv_comp (χ : H →* ℂˣ) (hχ : Regular χ)
    (f : G →* H) (hf : Regular f) (x : lieOf G) :
    charLieDeriv (χ.comp f) x = charLieDeriv χ (lieMap f hf x) := by
  obtain ⟨D,rfl⟩ := (tangentLie G).surjective x
  simp [charLieDeriv, lieMap_tangentLie, charDeriv_comp χ hχ f hf]

namespace IsTorus

/-! ## The exponential map -/

variable (h : IsTorus T)
include h
local notation "τ" => (2 * (Real.pi : ℂ) * Complex.I)

lemma exists_exp (x : lieOf T) :
    ∃ t, ∀ χ : T →* ℂˣ, Regular χ → (χ t : ℂ) = Complex.exp (charLieDeriv χ x * τ) := by
  let D := (tangentLie T).symm x
  let F : characters T →* ℂˣ :=
    { toFun χ := Units.mk0 (Complex.exp (charDeriv χ.val D * τ)) (Complex.exp_ne_zero _)
      map_one' := Units.ext (by
        change Complex.exp (charDeriv 1 D * τ) = 1
        rw [charDeriv_one, LinearMap.zero_apply, zero_mul, Complex.exp_zero])
      map_mul' χ ψ := Units.ext (by
        change Complex.exp (charDeriv (χ.val * ψ.val) D * τ) = _
        rw [charDeriv_mul _ _ χ.prop ψ.prop, LinearMap.add_apply, add_mul, Complex.exp_add]
        rfl) }
  have := h.closed.affine_subgroup
  obtain ⟨t,ht⟩ := h.diagonalizable.charEval_bijective.2 F
  exact ⟨t, fun χ hχ => congrArg Units.val (DFunLike.congr_fun ht ⟨χ,hχ⟩)⟩

/-- Exponential, normalized with period 1. -/
def exp (x : lieOf T) : T :=
  (h.exists_exp x).choose

lemma char_exp (χ : T →* ℂˣ) (hχ : Regular χ) (x : lieOf T) :
    (χ (h.exp x) : ℂ) = Complex.exp (charLieDeriv χ x * τ) :=
  (h.exists_exp x).choose_spec χ hχ

lemma exp_zero : h.exp 0 = 1 := by
  refine h.diagonalizable.ext fun χ hχ => Units.ext ?_
  rw [h.char_exp χ hχ, map_zero, zero_mul, Complex.exp_zero, map_one]
  rfl

lemma exp_add (x y : lieOf T) : h.exp (x + y) = h.exp x * h.exp y := by
  refine h.diagonalizable.ext fun χ hχ => Units.ext ?_
  rw [map_mul, Units.val_mul, h.char_exp χ hχ, h.char_exp χ hχ, h.char_exp χ hχ,
    map_add, add_mul, Complex.exp_add]

lemma map_exp (h' : IsTorus S) (f : T →* S) (hf : Regular f) (x : lieOf T) :
    f (h.exp x) = h'.exp (lieMap f hf x) := by
  refine h'.diagonalizable.ext fun χ hχ => Units.ext ?_
  rw [h'.char_exp χ hχ, ← charLieDeriv_comp _ hχ]
  exact h.char_exp _ (hχ.monoidHom_comp hf) x

lemma char_exp_eq_one_iff (χ : T →* ℂˣ) (hχ : Regular χ) (x : lieOf T) :
    χ (h.exp x) = 1 ↔ ∃ i : ℤ, charLieDeriv χ x = i := by
  rw [← Units.val_inj, char_exp _ χ hχ, Units.val_one, Complex.exp_eq_one_iff]
  simp only [mul_left_inj' Complex.two_pi_I_ne_zero]

lemma exp_eq_one_iff (x : lieOf T) : h.exp x = 1 ↔ x.val ∈ cocharacters T := by
  obtain ⟨d,⟨c⟩⟩ := h.exists_coordinates
  rw [← c.equiv.injective.eq_iff, map_one, funext_iff]
  change (∀ i, c.char i (h.exp x) = 1) ↔ _
  simp only [h.char_exp_eq_one_iff _ (c.regular_char _), c.mem_cocharacters x, c.lieEquiv_apply]
  exact Classical.skolem

lemma exp_surjective : Surjective h.exp := by
  intro t
  obtain ⟨d,⟨c⟩⟩ := h.exists_coordinates
  refine ⟨c.lieEquiv.symm (fun i => Complex.log (c.char i t) / τ),
    c.equiv.injective (funext fun i => Units.ext ?_)⟩
  change (c.char i (h.exp _) : ℂ) = _
  rw [h.char_exp _ (c.regular_char i), ← c.lieEquiv_apply, LinearEquiv.apply_symm_apply,
    div_mul_cancel₀ _ Complex.two_pi_I_ne_zero, Complex.exp_log (Units.ne_zero _)]
  rfl

open Multiplicative

omit h in
def latticeIncl (T : Subgroup (GL n ℂ)) : cocharacters T →+ lieOf T where
  toFun x := ⟨_, cocharacters_le_lieOf T x.prop⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Compute an isogeny kernel by exponentials. -/
lemma crossing [TangentTheory] (hle : T ≤ G)
    (p : H →* G) (hp : Regular p) (hs : Surjective p) (hf : _root_.Finite p.ker)
    (ht : IsTorus ((T.comap (G.subtype.comp p)).map H.subtype)) :
    ∃ F : Multiplicative (cocharacters T) →* p.ker,
      Surjective F ∧ ∀ x : cocharacters T,
        F (.ofAdd x) = 1 ↔
        ∃ f : ℂˣ →* H, Regular f ∧ cocharDeriv (fun t => (p (f t)).val) = x.val := by
  let S' := (T.comap (G.subtype.comp p)).map H.subtype
  change IsTorus S' at ht
  have hle' : S' ≤ H := by rintro _ ⟨u,-,rfl⟩; exact u.prop
  let j := Subgroup.inclusion hle'
  have hj : Regular j := regular_subtype_val.subtype_mk _
  have hj' : Injective j := Subgroup.inclusion_injective _
  let q : S' →* T := (G.subtype.comp (p.comp j)).codRestrict _ (by
    rintro ⟨_,u,hu,rfl⟩
    exact hu)
  have hq : Regular q := (hp.comp hj).subtype_val.subtype_mk _
  have hq' (u : S') : q u = 1 ↔ p (j u) = 1 :=
    by rw [Subtype.ext_iff, Subtype.ext_iff (a1 := p (j u))]; rfl
  have hqs : Surjective q := by
    intro t
    obtain ⟨u,hu⟩ := hs ⟨_, hle t.prop⟩
    have he : (p u).val = t.val := congrArg Subtype.val hu
    have hm : (p u).val ∈ T := he.symm ▸ t.prop
    exact ⟨⟨u.val, u,hm,rfl⟩, Subtype.ext he⟩
  have hqf : _root_.Finite q.ker :=
    Finite.of_injective (fun u => (⟨j u.val, (hq' _).mp u.prop⟩ : p.ker))
      (fun _ _ e => Subtype.ext (hj' (congrArg Subtype.val e)))
  let e : lieOf S' ≃ₗ[ℂ] lieOf T :=
    LinearEquiv.ofBijective (lieMap q hq).toLinearMap
      ⟨(ht.closed.lieAPI.lieMap_injective_iff h.closed q hq).mpr hqf,
        ht.closed.lieAPI.lieMap_surjective h.closed q hq hqs⟩
  let expUp (x : cocharacters T) := ht.exp (e.symm (latticeIncl T x))
  have exp_mem (x) : j (expUp x) ∈ p.ker := by
    apply (hq' _).mp
    rw [show q (expUp x) = _ from ht.map_exp h q hq _]
    change h.exp (e (e.symm _)) = _
    rw [e.apply_symm_apply, h.exp_eq_one_iff]
    exact x.prop
  let F : Multiplicative (cocharacters T) →* p.ker :=
    { toFun := fun x => ⟨_, exp_mem x.toAdd⟩
      map_one' := Subtype.ext (by
        change j (ht.exp (e.symm (latticeIncl T 0))) = 1
        rw [map_zero, map_zero, ht.exp_zero, map_one])
      map_mul' := fun x y => Subtype.ext (by
        change j (ht.exp (e.symm (latticeIncl T (x.toAdd + y.toAdd)))) = _
        rw [map_add, map_add, ht.exp_add, map_mul]
        rfl) }
  refine ⟨F, ?_, fun x => ?_⟩
  · rintro ⟨u,hu : p u = 1⟩
    have hm : (p u).val ∈ T := by rw [hu]; exact T.one_mem
    let z : S' := ⟨_, u, hm, rfl⟩
    obtain ⟨y,hy⟩ := ht.exp_surjective z
    have hx : (e y).val ∈ cocharacters T := by
      rw [← h.exp_eq_one_iff]
      change h.exp (lieMap q hq y) = 1
      rw [← ht.map_exp h q hq, hy, hq']
      exact hu
    refine ⟨ofAdd ⟨_,hx⟩,Subtype.ext ?_⟩
    change j (ht.exp (e.symm (e y))) = u
    rw [e.symm_apply_apply, hy]
    rfl
  rw [Subtype.ext_iff]
  change j (ht.exp _) = 1 ↔ _
  rw [map_eq_one_iff j hj', ht.exp_eq_one_iff, ht.coe_mem_cocharacters]
  have key (f : ℂˣ →* S') (hr : Regular f) :
      cocharLie f hr = e.symm (latticeIncl T x) ↔
      cocharDeriv (fun t => (p (j (f t))).val) = x.val := by
    rw [← e.injective.eq_iff, e.apply_symm_apply, Subtype.ext_iff]
    change (lieMap q hq (cocharLie f hr)).val = _ ↔ _
    rw [lieMap_cocharLie, coe_cocharLie]
    rfl
  constructor
  · rintro ⟨f,hr,he⟩
    exact ⟨j.comp f,hj.comp hr,(key _ _).mp he⟩
  · rintro ⟨f,hr,he⟩
    have hm : ∀ t, (p (f t)).val ∈ T :=
      h.closed.lieAPI.cochar_mem ((G.subtype.comp p).comp f) (hp.comp hr).subtype_val (by
        change cocharDeriv (fun t => (p (f t)).val) ∈ _
        rw [he]
        exact cocharacters_le_lieOf T x.prop)
    let f' : ℂˣ →* S' := (H.subtype.comp f).codRestrict _ (fun t => ⟨f t, hm t,rfl⟩)
    exact ⟨f', hr.subtype_val.subtype_mk _, (key _ _).mpr he⟩

end IsTorus


/-! ## Integral eigenvalues -/

/-- Weight integrality for sl₂. Cf. Mathlib's
`IsSl2Triple.exists_hasPrimitiveVectorWith` for the highest weight argument. -/
lemma sl2_integral {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    [FiniteDimensional ℂ V]
    {h e f : L} (t : IsSl2Triple h e f) {μ : ℂ} {v : V}
    (hv : v ≠ 0) (he : ⁅h,v⁆ = μ • v) :
    ∃ i : ℤ, μ = i := by
  let w (n : ℕ) := ((LieModule.toEnd ℂ L V e)^n) v
  have hz : ∃ n, w n = 0 := by
    by_contra! hne
    have hi : Injective (fun n : ℕ => μ + 2 * (n : ℂ)) := by
      intro a b
      simp
    have : Finite ℕ := ((LieModule.toEnd ℂ L V h).eigenvectors_linearIndependent' _ hi w
      (fun n => ⟨Module.End.mem_eigenspace_iff.mpr (t.lie_h_pow_toEnd_e he n), hne n⟩)).finite
    exact _root_.not_finite ℕ
  obtain ⟨n,hn,hn'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hv hz
  have hp : t.HasPrimitiveVectorWith (w n) (μ + 2 * (n : ℂ)) :=
    { ne_zero := hn
      lie_h := t.lie_h_pow_toEnd_e he n
      lie_e := (IsSl2Triple.lie_e_pow_toEnd_e n).trans hn' }
  obtain ⟨j,hj⟩ := hp.exists_nat
  exact ⟨j - 2 * (n : ℤ), by push_cast; rw [eq_sub_iff_add_eq, hj]⟩

lemma Diagonalizable.weight_basis (hd : Diagonalizable G) :
    ∃ (b : Basis n ℂ (n → ℂ)) (χ : n → G →* ℂˣ),
      (∀ i, Regular (χ i)) ∧
      (∀ g : G, ∀ i, g.val.val *ᵥ b i = (χ i g : ℂ) • b i) ∧
      (∀ x : lieOf G, ∀ i, x.val *ᵥ b i = charLieDeriv (χ i) x • b i) := by
  have hr := coeffRegular_taut G
  obtain ⟨b,χ,hb⟩ := (hd.split hr).exists_basis (Pi.basisFun ℂ n)
  have hχ (i) : Regular (χ i) :=
    hr.regular_weight (fun he => b.ne_zero i (Submodule.mem_bot ℂ |>.mp (he ▸ hb i)))
  refine ⟨b,χ,hχ,fun g i => hb i g, fun x i => ?_⟩
  have hh := lieDeriv_charWeight hr.vRegular (hχ i) x (hb i)
  rw [lieDeriv_taut] at hh
  exact hh

lemma matrix_ext_basis (b : Basis n ℂ (n → ℂ)) {x y : Matrix n n ℂ}
    (h : ∀ i, x *ᵥ b i = y *ᵥ b i) : x = y :=
  Matrix.toLin'.injective (b.ext h)

/-- Test integrality on the tautological representation. -/
lemma IsTorus.mem_cocharacters_of_integral (ht : IsTorus T)
    {x} (hx : x ∈ lieOf T)
    (h : ∀ (a : ℂ) (v : n → ℂ), v ≠ 0 → x *ᵥ v = a • v → ∃ j : ℤ, a = j) :
    x ∈ cocharacters T := by
  let y : lieOf T := ⟨_,hx⟩
  obtain ⟨b,χ,hχ,hb,hb'⟩ := ht.diagonalizable.weight_basis
  refine (ht.exp_eq_one_iff y).mp (Subtype.ext (Units.ext (matrix_ext_basis b fun i => ?_)))
  have he : χ i (ht.exp y) = 1 :=
    (ht.char_exp_eq_one_iff _ (hχ i) y).mpr (h _ _ (b.ne_zero i) (hb' y i))
  rw [hb, he, hb, map_one]

lemma IsTorus.sl2 (ht : IsTorus T) {h e f} (hh : h ∈ lieOf T)
    (htr : IsSl2Triple h e f) :
    h ∈ cocharacters T := by
  let L := (Matrix.toLinAlgEquiv' (n := n) (R := ℂ)).toAlgHom.toLieHom
  have ht' : IsSl2Triple (L h) (L e) (L f) :=
    (TorusTheory.triple_iff L Matrix.toLinAlgEquiv'.injective h e f).mpr htr
  exact ht.mem_cocharacters_of_integral hh (fun a v hv he => sl2_integral ht' hv he)

/-! ## Trace form -/

lemma trace_of_eigenbasis (b : Basis n ℂ (n → ℂ)) {x : Matrix n n ℂ}
    (d : n → ℂ) (h : ∀ i, x *ᵥ b i = d i • b i) :
    x.trace = ∑ i, d i := by
  rw [← trace_toLin'_eq, LinearMap.trace_eq_matrix_trace _ b]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [LinearMap.toMatrix_apply, h]

lemma IsTorus.le_of_cochar (ht : IsTorus T)
    (P : Submodule ℂ (Matrix n n ℂ))
    (hp : ∀ x ∈ cocharacters T, x ∈ P) :
    (lieOf T).toSubmodule ≤ P := by
  obtain ⟨d,b,a,ha⟩ := ht.basis
  have htop : ⊤ ≤ P.comap (lieOf T).toSubmodule.subtype := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    change (b i).val ∈ P
    rw [ha]
    exact hp _ (a i).prop
  exact fun x hx => @htop ⟨x,hx⟩ trivial

lemma IsTorus.charLieDeriv_int (ht : IsTorus T) (χ : T →* ℂˣ) (hχ : Regular χ)
    (x : lieOf T) (hx : x.val ∈ cocharacters T) :
    ∃ i : ℤ, charLieDeriv χ x = i :=
  (ht.char_exp_eq_one_iff _ hχ x).mp (by rw [(ht.exp_eq_one_iff _).mpr hx, map_one])

lemma IsTorus.exists_galois (ht : IsTorus T) (σ : ℂ →+* ℂ) (x : lieOf T) :
    ∃ y : lieOf T, ∀ χ : T →* ℂˣ, Regular χ → charLieDeriv χ y = σ (charLieDeriv χ x) := by
  obtain ⟨d,b,a,ha⟩ := ht.basis
  refine ⟨∑ i, σ (b.repr x i) • b i, fun χ hχ => ?_⟩
  conv_rhs => rw [← b.sum_repr x, map_sum, map_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  obtain ⟨_,he⟩ := ht.charLieDeriv_int χ hχ (b i) (ha i ▸ (a i).prop)
  rw [map_smul, map_smul, he, smul_eq_mul, smul_eq_mul, map_mul, map_intCast]

lemma IsTorus.trace_conj_nonzero (ht : IsTorus T)
    (x y : lieOf T)
    (hc : ∀ χ : T →* ℂˣ, Regular χ → charLieDeriv χ y = starRingEnd ℂ (charLieDeriv χ x))
    (hx : x ≠ 0) :
    (x.val * y.val).trace ≠ 0 := by
  obtain ⟨b,χ,hχ,-,hb⟩ := ht.diagonalizable.weight_basis
  have ht : (x.val * y.val).trace = ((∑ i, Complex.normSq (charLieDeriv (χ i) x)) : ℝ) := by
    rw [Complex.ofReal_sum]
    refine trace_of_eigenbasis b _ (fun i => ?_)
    rw [← mulVec_mulVec, hb, mulVec_smul, hb, smul_smul, hc _ (hχ i),
      mul_comm, Complex.mul_conj]
  rw [ht, Ne, Complex.ofReal_eq_zero]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)]
  intro hz
  refine hx (Subtype.ext (matrix_ext_basis b fun i => ?_))
  rw [hb, Complex.normSq_eq_zero.mp (hz i (Finset.mem_univ _)), zero_smul]
  exact (zero_mulVec _).symm

/-- Nondegenerate trace form on a torus. -/
lemma IsTorus.trace_ext (ht : IsTorus T) {x} (hx : x ∈ lieOf T)
    (h : ∀ y ∈ lieOf T, (x * y).trace = 0) : x = 0 := by
  obtain ⟨y,hy⟩ := ht.exists_galois (starRingEnd ℂ) ⟨x,hx⟩
  by_contra hne
  exact ht.trace_conj_nonzero _ _ hy (fun e => hne (congrArg Subtype.val e)) (h _ y.prop)

end Matrix

end OAI.NumberTheory.Transcendence.Groups
