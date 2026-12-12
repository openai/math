module

public import OAI.NumberTheory.Transcendence.Groups.Lie.Defs
public import OAI.NumberTheory.Transcendence.Groups.Tangent.Scalar
public import OAI.NumberTheory.Transcendence.Groups.Representation.Weight

/-!
# Differentiating cocharacters

We develop some more API for differentiated representations (`lieDeriv`),
in particular on cocharacter derivatives. For a cocharacter `f` of GL, the
derivative at 1, `cocharDeriv f`, acts by `i` on weight `i`.

We also show compatibility with field automorphisms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

attribute [local instance 100] LieRing.ofAssociativeRing

open Module Matrix ZTangent

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable {G : Subgroup (GL n ℂ)} {H : Subgroup (GL m ℂ)}

section
variable {X : Type} [Preaffine X]

@[simp] theorem lieOf_top :
    lieOf (⊤ : Subgroup (GL n ℂ)) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨D, rfl⟩ := (glEquiv 1).surjective x
  exact deriv_mem_lieOf (G := ⊤) regular_id (fun _ => trivial) rfl D

@[simp] theorem lieOf_bot :
    lieOf (⊥ : Subgroup (GL n ℂ)) = ⊥ := by
  apply bot_unique
  rintro _ ⟨D, rfl⟩
  change D.deriv _ = 0
  exact (D.deriv_congr (fun z => congrArg Units.val (show z.val = 1 from z.prop))).trans
    (D.deriv_const _)

theorem lieOf_le_matSpan (P : Submodule ℂ (Matrix n n ℂ))
    (h : ∀ g ∈ G, g.val - 1 ∈ P) : (lieOf G).toSubmodule ≤ P := by
  rintro _ ⟨D, rfl⟩
  have hd := D.deriv_mem P (fun g => h g.val g.prop)
  rw [D.deriv_sub regular_subtype_val.units_val.vMatrix vRegular_const, D.deriv_const, sub_zero] at hd
  exact hd

theorem coeffRegular_adjointRep :
    CoeffRegular (adjointRep G) := coeffRegular_iff_vRegular.mpr (vRegular_adjointRep G)

variable {V W : Type*}
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

theorem ZTangent.deriv_apply {p : X → V →ₗ[ℂ] W} {x : X} (D : ZTangent x)
    (hp : VRegular p) (v : V) :
    D.deriv p v = D.deriv fun z => p z v :=
  (D.deriv_map hp (LinearMap.applyₗ v)).symm

theorem ZTangent.deriv_app {p : X → V →ₗ[ℂ] W} {u : X → V}
    {x : X} (D : ZTangent x) (hp : VRegular p) (hu : VRegular u) :
    (D.deriv fun z => p z (u z)) = D.deriv p (u x) + p x (D.deriv u) :=
  D.deriv_bilinear hp hu .id

theorem ZTangent.deriv_toRep [Monoid X] {f : X →* GL n ℂ} {x : X} (D : ZTangent x)
    (hf : Regular f) :
    D.deriv (toRep f) = toLin' (D.deriv fun z => (f z).val) :=
  D.deriv_map hf.units_val.vMatrix toLin'.toLinearMap

theorem ZTangent.deriv_toRep_apply [Monoid X] {f : X →* GL n ℂ} {x : X} (D : ZTangent x)
    (hf : Regular f) (v : n → ℂ) :
    D.deriv (toRep f) v = (D.deriv fun z => (f z).val) *ᵥ v := by
  rw [D.deriv_toRep hf]
  rfl

theorem ZTangent.deriv_repMatrix [Group X] {ρ : Representation ℂ X V}
    {x : X} (D : ZTangent x) (hr : CoeffRegular ρ) (b : Basis n ℂ V) :
    (D.deriv fun z => (repMatrix ρ b z).val) = LinearMap.toMatrix b b (D.deriv ρ) :=
  D.deriv_map hr.vRegular (LinearMap.toMatrix b b).toLinearMap

variable {ρ : Representation ℂ G V} {τ : Representation ℂ G W}

theorem lieDeriv_apply (ρ : Representation ℂ G V) (hr : VRegular ρ)
    (x : lieOf G) (v : V) :
    lieDeriv ρ hr x v = ((tangentLie G).symm x).deriv fun g => ρ g v :=
  ZTangent.deriv_apply _ hr v

theorem RepStable.lieDeriv_mem {P : Submodule ℂ V} (hp : RepStable ρ P) (hr : VRegular ρ)
    (x : lieOf G) {v : V} (hv : v ∈ P) : lieDeriv ρ hr x v ∈ P := by
  rw [lieDeriv_apply]
  exact deriv_mem _ P (fun g => hp g hv)

theorem map_lieDeriv_apply (hr : VRegular ρ) (ht : VRegular τ) (p : V →ₗ[ℂ] W)
    (hp : ∀ g v, p (ρ g v) = τ g (p v)) (x : lieOf G) (v : V) :
    p (lieDeriv ρ hr x v) = lieDeriv τ ht x (p v) := by
  rw [lieDeriv_apply, lieDeriv_apply, ← deriv_map _ (vRegular_linearMap.mp hr v)]
  exact deriv_congr _ (fun g => hp g v)

theorem lieDeriv_res (hr : CoeffRegular ρ) {P : Submodule ℂ V} (hp : RepStable ρ P)
    (x : lieOf G) (v : P) :
    (lieDeriv (ρ.subrepresentation P hp.le_comap) (hr.sub P hp).vRegular x v : V)
      = lieDeriv ρ hr.vRegular x v :=
  map_lieDeriv_apply _ _ P.subtype (fun _ _ => rfl) _ _

theorem lieDeriv_quotient (hr : CoeffRegular ρ) {P : Submodule ℂ V} (hp : RepStable ρ P)
    (x : lieOf G) (v : V) :
    lieDeriv (ρ.quotient P hp.le_comap) (hr.quotient P hp).vRegular x (P.mkQ v)
      = P.mkQ (lieDeriv ρ hr.vRegular x v) :=
  (map_lieDeriv_apply _ _ P.mkQ (fun _ _ => rfl) _ _).symm

theorem lieDeriv_taut (x : lieOf G) :
    lieDeriv (tautRep G) (coeffRegular_taut G).vRegular x = toLin' x.val := by
  obtain ⟨D, rfl⟩ := (tangentLie G).surjective x
  rw [lieDeriv_tangentLie]
  exact D.deriv_toRep (f := G.subtype) regular_subtype_val

theorem lieDeriv_taut_apply (x : lieOf G) (v : n → ℂ) :
    lieDeriv (tautRep G) (coeffRegular_taut G).vRegular x v = x.val *ᵥ v := by
  rw [lieDeriv_taut]
  rfl

theorem lieDeriv_linHom (hr : CoeffRegular ρ) (ht : CoeffRegular τ) (x : lieOf G)
    (p : V →ₗ[ℂ] W) (v : V) :
    lieDeriv (ρ.linHom τ) (hr.linHom ht).vRegular x p v =
      lieDeriv τ ht.vRegular x (p v) - p (lieDeriv ρ hr.vRegular x v) := by
  let D := (tangentLie G).symm x
  have h := D.deriv_app ((hr.linHom ht).orbit p) (hr.orbit v)
  have he (g : G) : ρ.linHom τ g p (ρ g v) = τ g (p v) := by
    simp
  simp only [he, map_one, End.one_apply] at h
  rw [lieDeriv_apply, lieDeriv_apply, lieDeriv_apply, eq_sub_iff_add_eq]
  exact h.symm

theorem lieDeriv_eq_zero (hr : VRegular ρ) (x : lieOf G) {v : V}
    (h : ∀ g, ρ g v = v) :
    lieDeriv ρ hr x v = 0 := by
  rw [lieDeriv_apply]
  simp [h]

theorem lieDeriv_trivial (x : lieOf G) (v : V) :
    lieDeriv (Representation.trivial ℂ G V) coeffRegular_trivial.vRegular x v = 0 :=
  lieDeriv_eq_zero _ _ (fun _ => rfl)

theorem lieDeriv_dual (hr : CoeffRegular ρ) (x : lieOf G) (l : Dual ℂ V) (v : V) :
    lieDeriv ρ.dual hr.dual.vRegular x l v = - l (lieDeriv ρ hr.vRegular x v) := by
  have h := lieDeriv_linHom hr coeffRegular_trivial x l v
  rw [lieDeriv_trivial, zero_sub] at h
  exact h

open scoped TensorProduct

theorem lieDeriv_tprod (hr : CoeffRegular ρ) (ht : CoeffRegular τ) (x : lieOf G)
    (v : V) (w : W) :
    lieDeriv (ρ.tprod τ) (hr.tprod ht).vRegular x (v ⊗ₜ w) =
      lieDeriv ρ hr.vRegular x v ⊗ₜ w + v ⊗ₜ lieDeriv τ ht.vRegular x w := by
  rw [lieDeriv_apply, lieDeriv_apply, lieDeriv_apply]
  have h := ((tangentLie G).symm x).deriv_bilinear (hr.orbit v) (ht.orbit w)
    (TensorProduct.mk ..)
  simpa using h

theorem ZTangent.deriv_mem_direction {x : X} (D : ZTangent x)
    {f : X → V} (s : AffineSubspace ℂ V) (h : ∀ z, f z ∈ s) :
    D.deriv f ∈ s.direction := by
  by_cases hf : VRegular f
  · have H := D.deriv_mem s.direction
      (fun z => show f z - f x ∈ s.direction from s.vsub_mem_direction (h z) (h x))
    rwa [D.deriv_sub hf vRegular_const, D.deriv_const, sub_zero] at H
  · rw [D.deriv_of_not hf]
    exact zero_mem _

theorem lieDeriv_mem_direction (hr : VRegular ρ) (x : lieOf G) (s : AffineSubspace ℂ V)
    {v : V} (h : ∀ g, ρ g v ∈ s) :
    lieDeriv ρ hr x v ∈ s.direction := by
  rw [lieDeriv_apply]
  exact deriv_mem_direction _ s h

/-- Differentiate a matrix-representation. -/
def lieMatrixMap (f : G →* GL m ℂ) (hf : Regular f) :
    lieOf G →ₗ⁅ℂ⁆ Matrix m m ℂ :=
  lieDeriv ((Units.coeHom _).comp f) hf.units_val.vMatrix

theorem lieMatrixMap_eq (f : G →* GL m ℂ) (hf : Regular f) (x : lieOf G) :
    lieMatrixMap f hf x = ((tangentLie G).symm x).deriv (fun g => (f g).val) := rfl

@[simp]
theorem lieMatrixMap_tangentLie (f : G →* GL m ℂ) (hf : Regular f) (D : ZTangent (1 : G)) :
    lieMatrixMap f hf (tangentLie G D) = D.deriv (fun g => (f g).val) := by
  rw [lieMatrixMap_eq, LinearEquiv.symm_apply_apply]

theorem lieMatrixMap_comp {k : Type} [Fintype k] [DecidableEq k]
    (g : H →* GL k ℂ) (hg : Regular g)
    (f : G →* H) (hf : Regular f) (x : lieOf G) :
    lieMatrixMap (g.comp f) (hg.comp hf) x = lieMatrixMap g hg (lieMap f hf x) :=
  lieDeriv_comp ((Units.coeHom _).comp g) hg.units_val.vMatrix f hf x

theorem lieMatrixMap_subtype (x : lieOf G) :
    lieMatrixMap G.subtype regular_subtype_val x = x.val :=
  lieDeriv_matIncl x

theorem lieMatrixMap_subtype_comp (f : G →* H) (hf : Regular f) (x : lieOf G) :
    lieMatrixMap (H.subtype.comp f) hf.subtype_val x = (lieMap f hf x).val := rfl

theorem lieMatrixMap_conj (f : G →* GL m ℂ) (hf : Regular f) (g : G) (x : lieOf G) :
    lieMatrixMap f hf (lieConj g x) =
      (f g).val * lieMatrixMap f hf x * ((f g)⁻¹).val := by
  rw [← map_inv]
  exact lieDeriv_conj _ _ _ _

theorem lieMatrixMap_mem (f : G →* GL m ℂ) (hf : Regular f)
    (h : ∀ g, f g ∈ H) (x : lieOf G) :
    lieMatrixMap f hf x ∈ lieOf H :=
  deriv_mem_lieOf hf h (map_one f) _

theorem lieMatrixMap_mem_range (f : G →* GL m ℂ) (hf : Regular f) (x : lieOf G) :
    lieMatrixMap f hf x ∈ lieOf f.range :=
  lieMatrixMap_mem (H := f.range) f hf (fun _ => ⟨_, rfl⟩) x

theorem lieMatrixMap_repMatrix (hr : CoeffRegular ρ) (b : Basis m ℂ V) (x : lieOf G) :
    lieMatrixMap (repMatrix ρ b) (hr.regular_repMatrix b) x =
      LinearMap.toMatrix b b (lieDeriv ρ hr.vRegular x) :=
  deriv_repMatrix _ hr b

theorem lieDeriv_toRep (f : G →* GL m ℂ) (hf : Regular f) (x : lieOf G) :
    lieDeriv (toRep f) hf.coeff_toRep.vRegular x = toLin' (lieMatrixMap f hf x) :=
  deriv_toRep _ hf

theorem lieMatrixMap_mulVec (f : G →* GL m ℂ) (hf : Regular f) (x : lieOf G) (v : m → ℂ) :
    lieMatrixMap f hf x *ᵥ v = lieDeriv (toRep f) hf.coeff_toRep.vRegular x v := by
  rw [lieDeriv_toRep]
  rfl

end

/-! ## Character weights -/

section
variable {X : Type} [Preaffine X] [Group X]

/-- Derivative of a character. -/
def charDeriv (χ : X →* ℂˣ) : Dual ℂ (ZTangent (1 : X)) :=
  derivMap 1 (charFn χ)

theorem charDeriv_eq (χ : X →* ℂˣ) (D : ZTangent (1 : X)) :
    charDeriv χ D = D.eval fun g => (χ g : ℂ) :=
  D.deriv_complex _

theorem charDeriv_mul (χ ψ : X →* ℂˣ) (hc : Regular χ) (hp : Regular ψ) :
    charDeriv (χ * ψ) = charDeriv χ + charDeriv ψ := by
  ext D
  simpa [charDeriv_eq] using D.eval_mul hc.units_val hp.units_val

@[simp]
theorem charDeriv_one : charDeriv (1 : X →* ℂˣ) = 0 := by
  ext D
  exact D.deriv_const _

theorem charDeriv_zpow (χ : X →* ℂˣ) (hc : Regular χ) (i : ℤ) :
    charDeriv (χ ^ i) = (i : ℂ) • charDeriv χ := by
  ext D
  simpa [charDeriv_eq, mul_comm] using D.eval_zpow_at_one hc (map_one χ) i

@[simp]
theorem charDeriv_zpowGroupHom (i : ℤ) :
    charDeriv (zpowGroupHom i) unitsDir = i := by
  simp [charDeriv_eq]

theorem charDeriv_comp {Y : Type} [Preaffine Y] [Group Y]
    (χ : Y →* ℂˣ) (hc : Regular χ) (f : X →* Y) (hf : Regular f)
    (D : ZTangent (1 : X)) :
    charDeriv (χ.comp f) D = charDeriv χ (hf.dmapTo (map_one f) D) :=
  (D.dmapTo_deriv _ _ hc.charFn.vComplex).symm

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem ZTangent.deriv_charWeight {ρ : Representation ℂ X V} (D : ZTangent (1 : X))
    (hr : VRegular ρ) {χ : X →* ℂˣ} (hc : Regular χ) {v : V}
    (hv : v ∈ charWeight ρ χ) :
    D.deriv ρ v = charDeriv χ D • v := by
  rw [D.deriv_apply hr, D.deriv_congr (mem_charWeight.mp hv),
    D.deriv_smul hc.units_val vRegular_const, D.deriv_const, smul_zero, add_zero,
    charDeriv_eq]

theorem lieDeriv_charWeight {ρ : Representation ℂ G V}
    (hr : VRegular ρ) {χ : G →* ℂˣ} (hc : Regular χ) (x : lieOf G) {v : V}
    (hv : v ∈ charWeight ρ χ) :
    lieDeriv ρ hr x v = charDeriv χ ((tangentLie G).symm x) • v :=
  deriv_charWeight _ hr hc hv

end

/-! ## Cocharacters -/

section
variable {V W : Type*}
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
variable {ρ : Representation ℂ ℂˣ V}

namespace CoeffRegular

theorem units_deriv (hr : CoeffRegular ρ) {i : ℤ} {v : V}
    (hv : v ∈ cocharWeight ρ i) :
    unitsDir.deriv ρ v = (i : ℂ) • v := by
  rw [deriv_charWeight _ hr.vRegular ((regular_iff_zpowGroupHom _).mpr ⟨_, rfl⟩) hv,
    charDeriv_zpowGroupHom]

theorem proj_units_deriv (hr : CoeffRegular ρ) (i : ℤ) (v : V) :
    weightProj ρ (zpowGroupHom i) (unitsDir.deriv ρ v) =
      (i : ℂ) • weightProj ρ (zpowGroupHom i) v := by
  induction v using hr.cochar_induction with
  | weight j w hw =>
    rw [hr.units_deriv hw, map_smul]
    by_cases h : i = j
    · rw [h]
    · rw [weightProj_eq_zero (zpowGroupHom_injective.ne h) hw, smul_zero, smul_zero]
  | add v w hv hw => simp [hv, hw, smul_add]

theorem mem_cocharWeight_iff (hr : CoeffRegular ρ) (i : ℤ) (v : V) :
    v ∈ cocharWeight ρ i ↔ unitsDir.deriv ρ v = (i : ℂ) • v := by
  refine ⟨hr.units_deriv, fun hv => ?_⟩
  rw [← hr.sum_cocharProj (Finset.Subset.refl _) v]
  apply Submodule.sum_mem
  intro j _
  by_cases h : i = j
  · rw [h]
    exact hr.cocharProj_mem j v
  · have he := hr.proj_units_deriv j v
    rw [hv, map_smul] at he
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at he
    rw [he.resolve_left (sub_ne_zero.mpr (Int.cast_injective.ne h))]
    exact zero_mem _

theorem intertwines_iff_units_deriv (hr : CoeffRegular ρ)
    {τ : Representation ℂ ℂˣ W} (ht : CoeffRegular τ) (p : V →ₗ[ℂ] W) :
    (∀ t v, p (ρ t v) = τ t (p v)) ↔
      ∀ v, p (unitsDir.deriv ρ v) = unitsDir.deriv τ (p v) := by
  constructor
  · intro he v
    rw [unitsDir.deriv_apply hr.vRegular, unitsDir.deriv_apply ht.vRegular,
      ← unitsDir.deriv_map (hr.orbit v)]
    exact unitsDir.deriv_congr fun t => he t v
  · intro he t v
    induction v using hr.cochar_induction with
    | weight i w hw =>
      have hm : p w ∈ cocharWeight τ i := by
        rw [ht.mem_cocharWeight_iff, ← he, hr.units_deriv hw, map_smul]
      rw [mem_cocharWeight.mp hw, mem_cocharWeight.mp hm, map_smul]
    | add v w hv hw => simp [hv, hw]

theorem eq_of_units_deriv (hr : CoeffRegular ρ) {τ : Representation ℂ ℂˣ V}
    (ht : CoeffRegular τ) (he : unitsDir.deriv ρ = unitsDir.deriv τ) :
    ρ = τ := by
  have h := (hr.intertwines_iff_units_deriv ht LinearMap.id).mpr (fun v => by rw [he]; rfl)
  exact MonoidHom.ext fun t => LinearMap.ext fun v => h t v

end CoeffRegular

end

/-- Derivative of a cocharacter in matrix coordinates. -/
def cocharDeriv (f : ℂˣ → GL n ℂ) : Matrix n n ℂ :=
  unitsDir.deriv fun t => (f t).val

theorem cocharDeriv_mem (f : ℂˣ →* GL n ℂ) (hf : Regular f)
    (hm : ∀ t, f t ∈ G) :
    cocharDeriv f ∈ lieOf G :=
  deriv_mem_lieOf hf hm (map_one f) unitsDir

theorem toLin_cocharDeriv (f : ℂˣ →* GL n ℂ) (hf : Regular f) :
    toLin' (cocharDeriv f) = unitsDir.deriv (toRep f) :=
  (unitsDir.deriv_toRep hf).symm

theorem mem_cocharWeight_toRep (f : ℂˣ →* GL n ℂ) (hf : Regular f)
    (i : ℤ) (v : n → ℂ) :
    v ∈ cocharWeight (toRep f) i ↔ cocharDeriv f *ᵥ v = (i : ℂ) • v := by
  rw [hf.coeff_toRep.mem_cocharWeight_iff, ← toLin_cocharDeriv f hf]
  rfl

theorem cocharDeriv_mulVec_of_mem_cocharWeight (f : ℂˣ →* GL n ℂ) (hf : Regular f)
    {i : ℤ} {v : n → ℂ} (hv : v ∈ cocharWeight (toRep f) i) :
    cocharDeriv f *ᵥ v = (i : ℂ) • v :=
  (mem_cocharWeight_toRep f hf i v).mp hv

theorem eq_of_cocharDeriv {f g : ℂˣ →* GL n ℂ} (hf : Regular f) (hg : Regular g)
    (he : cocharDeriv f = cocharDeriv g) :
    f = g := by
  rw [← toLin'.injective.eq_iff, toLin_cocharDeriv f hf, toLin_cocharDeriv g hg] at he
  have h := hf.coeff_toRep.eq_of_units_deriv hg.coeff_toRep he
  exact MonoidHom.ext fun t => Units.ext (toLin'.injective (DFunLike.congr_fun h t))

theorem cocharDeriv_conj {f : ℂˣ → GL n ℂ} (hf : Regular f) (g : GL n ℂ) :
    cocharDeriv (fun t => g * f t * g⁻¹) = g.val * cocharDeriv f * (g⁻¹).val := by
  simp only [cocharDeriv, Units.val_mul]
  rw [unitsDir.deriv_mul_const (vRegular_const.mul hf.units_val.vMatrix),
    unitsDir.deriv_const_mul hf.units_val.vMatrix]

theorem cocharDeriv_prod (f g : ℂˣ →* GL n ℂ) (hf : Regular f) (hg : Regular g) :
    cocharDeriv (fun t => f t * g t) = cocharDeriv f + cocharDeriv g := by
  simp [cocharDeriv, unitsDir.deriv_mul hf.units_val.vMatrix hg.units_val.vMatrix]

theorem cocharDeriv_zpow (f : ℂˣ → GL n ℂ) (hf : Regular f) (i : ℤ) :
    cocharDeriv (fun t => f (t ^ i)) = (i : ℂ) • cocharDeriv f := by
  have h : Regular (zpowGroupHom (α := ℂˣ) i) := (regular_iff_zpowGroupHom _).mpr ⟨_, rfl⟩
  have he := eq_smul_unitsDir (h.dmapTo (map_one _) unitsDir)
  rw [Regular.dmapTo_eval _ _ _ regular_units_val] at he
  simp only [zpowGroupHom_apply, Units.val_zpow_eq_zpow_val, unitsDir_eval_zpow] at he
  have hd := unitsDir.dmapTo_deriv h (map_one _) hf.units_val.vMatrix
  rw [he, smul_deriv] at hd
  exact hd.symm

/-- Derivative of a cocharacter as a Lie element. -/
def cocharLie (f : ℂˣ →* G) (hf : Regular f) : lieOf G :=
  tangentLie G (hf.dmapTo (map_one f) unitsDir)

theorem coe_cocharLie (f : ℂˣ →* G) (hf : Regular f) :
    (cocharLie f hf).val = cocharDeriv (fun t => (f t).val) :=
  tangentMat_dmapTo hf (map_one f) unitsDir

theorem lieMap_cocharLie (p : G →* H) (hp : Regular p)
    (f : ℂˣ →* G) (hf : Regular f) :
    lieMap p hp (cocharLie f hf) = cocharLie (p.comp f) (hp.comp hf) := by
  rw [cocharLie, lieMap_tangentLie, Regular.dmapTo_dmapTo]
  rfl

theorem lieMatrixMap_cocharLie (p : G →* GL m ℂ) (hp : Regular p)
    (f : ℂˣ →* G) (hf : Regular f) :
    lieMatrixMap p hp (cocharLie f hf) = cocharDeriv (p.comp f) := by
  rw [cocharLie, lieMatrixMap_tangentLie, dmapTo_deriv _ _ _ hp.units_val.vMatrix]
  rfl

theorem lieDeriv_cocharLie {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (ρ : G →* A) (hr : VRegular ρ) (f : ℂˣ →* G) (hf : Regular f) :
    lieDeriv ρ hr (cocharLie f hf) = unitsDir.deriv (ρ.comp f) := by
  rw [cocharLie, lieDeriv_tangentLie, dmapTo_deriv _ _ _ hr]
  rfl

theorem mem_cocharWeight_comp {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ρ : Representation ℂ G V}
    (hr : CoeffRegular ρ) (f : ℂˣ →* G) (hf : Regular f) (i : ℤ) (v : V) :
    v ∈ cocharWeight (ρ.comp f) i ↔
      lieDeriv ρ hr.vRegular (cocharLie f hf) v = (i : ℂ) • v := by
  rw [(hr.comp hf).mem_cocharWeight_iff, lieDeriv_cocharLie]

theorem mem_cocharWeight_adjoint (f : ℂˣ →* G) (hf : Regular f)
    (i : ℤ) (x : lieOf G) :
    x ∈ cocharWeight ((adjointRep G).comp f) i ↔
      ⁅cocharLie f hf, x⁆ = (i : ℂ) • x := by
  rw [mem_cocharWeight_comp coeffRegular_adjointRep f hf, lieDeriv_adjointRep]

theorem cocharDeriv_mulVec_of_char (f : ℂˣ → GL n ℂ) (hf : Regular f)
    (v : n → ℂ) (w : ℤ) (h : ∀ t, (f t).val *ᵥ v = (t : ℂ)^w • v) :
    cocharDeriv f *ᵥ v = (w : ℂ) • v := by
  let p : Matrix n n ℂ →ₗ[ℂ] (n → ℂ) := (LinearMap.applyₗ v).comp toLin'.toLinearMap
  change p (unitsDir.deriv _) = _
  have hr : Regular fun t : ℂˣ => (t : ℂ)^w := by
    simpa using ((regular_iff_zpowGroupHom _).mpr ⟨w, rfl⟩).units_val
  rw [← unitsDir.deriv_map hf.units_val.vMatrix p,
    unitsDir.deriv_congr (show ∀ t, p (f t).val = _ from h), unitsDir.deriv_smul hr vRegular_const,
    unitsDir_eval_zpow, unitsDir.deriv_const, smul_zero, add_zero]

theorem cocharDeriv_of_fromBlocks (f : ℂˣ → GL n ℂ) (g : ℂˣ → GL m ℂ)
    (hf : Regular f) (hg : Regular g) (p : ℂˣ → GL (n ⊕ m) ℂ)
    (hp : ∀ t, (p t).val = fromBlocks (f t).val 0 0 (g t).val) :
    cocharDeriv p = fromBlocks (cocharDeriv f) 0 0 (cocharDeriv g) := by
  have hr : Regular fun t => (p t).val := by
    simp only [hp]
    apply regular_matrix_iff.mpr
    rintro (i|i) (j|j)
    · exact regular_matrix_iff.mp hf.units_val i j
    · exact regular_const
    · exact regular_const
    · exact regular_matrix_iff.mp hg.units_val i j
  ext (i|i) (j|j) <;>
    rw [cocharDeriv, deriv_matrix_apply _ hr] <;>
    simp [hp, cocharDeriv,
      deriv_matrix_apply _ hf.units_val, deriv_matrix_apply _ hg.units_val]

/-! ## Field automorphisms -/

theorem twist_cocharDeriv (σ : GalC) {f g : ℂˣ → GL n ℂ}
    (hf : Regular f) (hg : Regular g) (he : ∀ t, twist σ (f t) = g (twist σ t)) :
    twist σ (cocharDeriv f) = cocharDeriv g := by
  have h := (sigmaRegular_twist σ).deriv_matrix (twist_one σ) unitsDir
    hg.units_val hf.units_val (fun t => (congrArg Units.val (he t)).symm)
  rw [twist_unitsDir] at h
  exact h.symm

variable {K : Type} [Field K] [Algebra K ℂ]

theorem EquivariantOver.cocharDeriv {f : ℂˣ → GL n ℂ} (he : EquivariantOver K f)
    (hf : Regular f) : IsRationalPoint K (Groups.cocharDeriv f) :=
  fun σ h => twist_cocharDeriv σ hf hf (he σ h)

/-- Tangent map of a twist into another subgroup. -/
def twistTangent {G' : Subgroup (GL n ℂ)} (σ : GalC)
    (h : Set.MapsTo (twist σ) (G : Set (GL n ℂ)) G') :
    ZTangent (1 : G) →ₛₗ[σ.toRingHom] ZTangent (1 : G') :=
  (sigmaRegular_twistOn σ h).dmapTo (Subtype.ext (twist_one σ))

theorem tangentMat_twist {G' : Subgroup (GL n ℂ)} (σ : GalC)
    (h : Set.MapsTo (twist σ) (G : Set (GL n ℂ)) G') (D : ZTangent (1 : G)) :
    tangentMat _ (twistTangent σ h D) = twist σ (tangentMat _ D) :=
  (sigmaRegular_twistOn σ h).deriv_matrix _ D regular_subtype_val.units_val
    regular_subtype_val.units_val (fun _ => rfl)

theorem twist_lieOf {G' : Subgroup (GL n ℂ)} (σ : GalC)
    (h : Set.MapsTo (twist σ) (G : Set (GL n ℂ)) G') :
    Set.MapsTo (twist σ) (lieOf G : Set (Matrix n n ℂ)) (lieOf G') := by
  rintro _ ⟨D, rfl⟩
  exact ⟨_, tangentMat_twist σ h D⟩

theorem DefinedOver.lieOf (h : DefinedOver K (G : Set (GL n ℂ))) :
    DefinedOver K (Groups.lieOf G : Set (Matrix n n ℂ)) :=
  fun σ hσ => twist_lieOf σ (h σ hσ)

theorem twist_lieMatrixMap {G' : Subgroup (GL n ℂ)} (σ : GalC)
    (h : Set.MapsTo (twist σ) (G : Set (GL n ℂ)) G')
    {f : G →* GL m ℂ} {g : G' →* GL m ℂ}
    (hf : Regular f) (hg : Regular g)
    (he : ∀ t : G, twist σ (f t) = g ⟨_, h t.prop⟩)
    (x : lieOf G) (y : lieOf G') (he' : twist σ x.val = y.val) :
    twist σ (lieMatrixMap f hf x) = lieMatrixMap g hg y := by
  obtain ⟨D, rfl⟩ := (tangentLie G).surjective x
  have hy : tangentLie G' (twistTangent σ h D) = y :=
    Subtype.ext ((tangentMat_twist σ h D).trans he')
  rw [← hy, lieMatrixMap_tangentLie, lieMatrixMap_tangentLie]
  exact ((sigmaRegular_twistOn σ h).deriv_matrix _ D hg.units_val hf.units_val
    (fun t => (congrArg Units.val (he t)).symm)).symm

theorem RationalOn.lieMatrixMap {f : G →* GL m ℂ} (hr : RationalOn K f)
    (hG : DefinedOver K (G : Set (GL n ℂ))) (hf : Regular f) :
    RationalOn K (Groups.lieMatrixMap f hf) :=
  fun σ hσ _ _ _ =>
    twist_lieMatrixMap σ (hG σ hσ) hf hf (fun _ => hr σ hσ _ _ _) _ _ rfl

theorem RationalOn.lieMap {f : G →* H} (hr : RationalOn K (fun x => (f x).val))
    (hG : DefinedOver K (G : Set (GL n ℂ))) (hf : Regular f) :
    RationalOn K (fun x => (Groups.lieMap f hf x).val) :=
  RationalOn.lieMatrixMap (f := H.subtype.comp f) hr hG hf.subtype_val

end OAI.NumberTheory.Transcendence.Groups
