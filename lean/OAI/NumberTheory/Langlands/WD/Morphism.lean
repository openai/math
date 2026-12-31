module

public import OAI.NumberTheory.Langlands.WD.Defs

/-!
# More on morphisms of pairs
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  {A B C D : WD k W}

namespace Hom

variable (f : A.Hom B)

/-- Underlying linear map. -/
abbrev toLinearMap : A →ₗ[k] B := f.r.toLinearMap

@[simp] theorem coe_toLinearMap : ⇑f.toLinearMap = f := rfl

theorem toLinearMap_injective : Function.Injective (toLinearMap : A.Hom B → _) :=
  fun _ _ h => ext fun x => DFunLike.congr_fun h x

/-- A linear map commuting with both Weil and monodromy actions defines a morphism.
For an intertwiner on the Weil actions, use the constructor instead. -/
def ofLinear (l : A →ₗ[k] B)
    (hw : ∀ g x, l (A.r.ρ g x) = B.r.ρ g (l x))
    (hN : ∀ x, l (A.N x) = B.N (l x)) : A.Hom B :=
  ⟨⟨l, fun g => LinearMap.ext (hw g)⟩, hN⟩

@[simp] theorem ofLinear_apply (l : A →ₗ[k] B) (hw hN) (x : A) :
    ofLinear l hw hN x = l x := rfl

theorem map_N_pow (n : ℕ) (x : A) : f ((A.N ^ n) x) = (B.N ^ n) (f x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, map_N, ih]; rfl

theorem semiconj_N : Function.Semiconj f A.N B.N := map_N f

theorem semiconj (g : W) : Function.Semiconj f (A.r.ρ g) (B.r.ρ g) := intertwine f g

theorem comp_assoc (h : C.Hom D) (g : B.Hom C) (f : A.Hom B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp] theorem id_comp : (id B).comp f = f := rfl

@[simp] theorem comp_id : f.comp (id A) = f := rfl

/-! ### Linear structure -/

instance : Zero (A.Hom B) := ⟨⟨0, fun _ => (map_zero B.N).symm⟩⟩

instance : Add (A.Hom B) := ⟨fun f g => ⟨f.r + g.r, fun x => by
  change f _ + g _ = B.N (f x + g x)
  rw [map_add, map_N, map_N]⟩⟩

instance : Neg (A.Hom B) := ⟨fun f => ⟨-f.r, fun x => by
  change -f _ = B.N (-f x)
  rw [map_neg, map_N]⟩⟩

instance : Sub (A.Hom B) := ⟨fun f g => ⟨f.r - g.r, fun x => by
  change f _ - g _ = B.N (f x - g x)
  rw [map_sub, map_N, map_N]⟩⟩

instance : SMul k (A.Hom B) := ⟨fun a f => ⟨a • f.r, fun x => by
  change a • f _ = B.N (a • f x)
  rw [map_smul, map_N]⟩⟩

@[simp] theorem zero_apply (x : A) : (0 : A.Hom B) x = 0 := rfl

@[simp] theorem add_apply (g : A.Hom B) (x : A) : (f + g) x = f x + g x := rfl

@[simp] theorem neg_apply (x : A) : (-f) x = -f x := rfl

@[simp] theorem sub_apply (g : A.Hom B) (x : A) : (f - g) x = f x - g x := rfl

@[simp] theorem smul_apply (a : k) (x : A) : (a • f) x = a • f x := rfl

instance : AddCommGroup (A.Hom B) where
  add_assoc _ _ _ := ext fun _ => add_assoc ..
  zero_add _ := ext fun _ => zero_add _
  add_zero _ := ext fun _ => add_zero _
  neg_add_cancel _ := ext fun _ => neg_add_cancel _
  add_comm _ _ := ext fun _ => add_comm ..
  sub_eq_add_neg _ _ := ext fun _ => sub_eq_add_neg ..
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module k (A.Hom B) :=
  Function.Injective.module k
    ⟨⟨toLinearMap, rfl⟩, fun _ _ => rfl⟩ toLinearMap_injective (fun _ _ => rfl)

/-- Underlying linear map, as a linear map. -/
def toLinearMapₗ : (A.Hom B) →ₗ[k] (A →ₗ[k] B) :=
  ⟨⟨toLinearMap, fun _ _ => rfl⟩, fun _ _ => rfl⟩

instance : FiniteDimensional k (A.Hom B) :=
  FiniteDimensional.of_injective toLinearMapₗ toLinearMap_injective

/-- Evaluation at a vector. -/
def eval (x : A) : (A.Hom B) →ₗ[k] B :=
  ⟨⟨fun f => f x, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → A.Hom B) (x : A) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (eval x) f s

@[simp] theorem zero_comp : (0 : B.Hom C).comp f = 0 := ext fun _ => rfl

@[simp] theorem comp_zero : f.comp (0 : C.Hom A) = 0 := ext fun _ => map_zero f

/-- Bilinearity of composition. -/
def compₗ : (B.Hom C) →ₗ[k] (A.Hom B) →ₗ[k] (A.Hom C) where
  toFun g :=
    { toFun := g.comp
      map_add' _ _ := ext fun _ => map_add g _ _
      map_smul' _ _ := ext fun _ => map_smul g _ _ }
  map_add' _ _ := LinearMap.ext fun _ => ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => ext fun _ => rfl

end Hom

namespace Equiv

variable (e : A.Equiv B)

/-- Underlying linear equivalence. -/
abbrev toLinearEquiv : A ≃ₗ[k] B := e.r.toLinearEquiv

@[simp] theorem coe_toLinearEquiv : ⇑e.toLinearEquiv = e := rfl

@[simp] theorem symm_symm : e.symm.symm = e := ext fun _ => rfl

@[simp] theorem ofLinear_apply (l : A ≃ₗ[k] B) (hw hN) (x : A) :
    ofLinear l hw hN x = l x := rfl

@[simp] theorem ofBijective_apply (f : A.Hom B) (hf : Function.Bijective f) (x : A) :
    ofBijective f hf x = f x := rfl

theorem trans_assoc (d : B.Equiv C) (c : C.Equiv D) :
    (e.trans d).trans c = e.trans (d.trans c) := ext fun _ => rfl

@[simp] theorem refl_trans : (refl _).trans e = e := ext fun _ => rfl

@[simp] theorem trans_refl : e.trans (refl _) = e := ext fun _ => rfl

@[simp] theorem trans_symm : e.trans e.symm = refl _ := ext fun x => symm_apply_apply e x

@[simp] theorem symm_trans : e.symm.trans e = refl _ := ext fun x => apply_symm_apply e x

theorem map_N_pow (n : ℕ) (x : A) : e ((A.N ^ n) x) = (B.N ^ n) (e x) :=
  e.toHom.map_N_pow n x

theorem conj_N : e.toLinearEquiv.conj A.N = B.N := by
  ext x
  change e (A.N (e.symm x)) = B.N x
  rw [map_N, apply_symm_apply]

theorem conj (g : W) : e.toLinearEquiv.conj (A.r.ρ g) = B.r.ρ g :=
  e.r.conj_apply_self g

/-- Transport Hom along isomorphisms. -/
def homCongr (d : C.Equiv D) : A.Hom C ≃ₗ[k] B.Hom D where
  toFun f := d.toHom.comp (f.comp e.symm.toHom)
  invFun f := d.symm.toHom.comp (f.comp e.toHom)
  left_inv f := by ext; simp
  right_inv f := by ext; simp
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem homCongr_apply (d : C.Equiv D) (f : A.Hom C) (x : B) :
    e.homCongr d f x = d (f (e.symm x)) := rfl

end Equiv

/-- A bijective morphism gives an isomorphism. -/
theorem Hom.iso (f : A.Hom B) (hf : Function.Bijective f) : A.Iso B :=
  (Equiv.ofBijective f hf).iso

/-- Injectivity suffices given a dimension bound. -/
theorem Hom.bijective_of_injective (f : A.Hom B) (hf : Function.Injective f)
    (h : B.r.dim ≤ A.r.dim) : Function.Bijective f :=
  ⟨hf, (f.toLinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (f.toLinearMap.finrank_le_finrank_of_injective hf) h)).mp hf⟩

/-- Surjectivity suffices given a dimension bound. -/
theorem Hom.bijective_of_surjective (f : A.Hom B) (hf : Function.Surjective f)
    (h : A.r.dim ≤ B.r.dim) : Function.Bijective f :=
  ⟨(f.toLinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm h (f.toLinearMap.finrank_le_finrank_of_surjective hf))).mpr hf, hf⟩

section sameCarrier

variable (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Extensionality when the carrier is definitionally the same.
Use `apply WD.ext (V := ...)` (and explicit `k`, `W` as needed). -/
theorem ext {r r' : Representation k W V} {N N' : Module.End k V}
    {hn hp ho hn' hp' ho'}
    (hw : ∀ g x, r g x = r' g x) (hN : ∀ x, N x = N' x) :
    (⟨FRep.of r, N, hn, hp, ho⟩ : WD k W) = ⟨FRep.of r', N', hn', hp', ho'⟩ := by
  obtain rfl : r = r' := MonoidHom.ext fun g => LinearMap.ext (hw g)
  obtain rfl := LinearMap.ext hN
  rfl

end sameCarrier

end OAI.NumberTheory.Langlands.WD
