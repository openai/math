module

public import OAI.NumberTheory.Langlands.WD.FssBasic
public import OAI.NumberTheory.Langlands.FRep.FssWeil
import OAI.NumberTheory.Langlands.WD.TwistChar
import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-!
# Frobenius semisimplification: operations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  (A B : WD k W)
  {ι : Type} [Finite ι] (Z : ι → WD k W)

open Module End

theorem pointwiseSs_fss : FRep.PointwiseSs A.r.ρ A.fss.r.ρ := A.ρ_fss

theorem r_fss : A.fss.r = A.r.fss A.openKer :=
  A.pointwiseSs_fss.eq_fss _

@[simp] theorem dim_fss : A.fss.r.dim = A.r.dim := rfl

@[simp] theorem char_fss : A.fss.r.char = A.r.char := by rw [r_fss, FRep.char_fss]

@[simp] theorem charpoly_fss : A.fss.r.charpoly = A.r.charpoly := by rw [r_fss, FRep.charpoly_fss]

@[simp] theorem roots_fss : A.fss.r.roots = A.r.roots := by rw [r_fss, FRep.roots_fss]

theorem ρ_fss_of_deg_zero {g : W} (hg : deg g = 0) : A.fss.r.ρ g = A.r.ρ g := by
  rw [ρ_fss]
  exact Jordan.ss_eq_self.mpr ((A.openKer.semisimple_ρ_iff g).mpr (.inl hg))

@[simp] theorem Fss_zero : (0 : WD k W).Fss := by simp [fss_iff_semisimple]

@[simp] theorem Fss_one : (1 : WD k W).Fss := by simp [fss_iff_semisimple]

@[simp] theorem fss_zero : (0 : WD k W).fss = 0 := Fss_zero.fss_eq

@[simp] theorem fss_one : (1 : WD k W).fss = 1 := Fss_one.fss_eq

@[simp] theorem fss_prod_iff : (A.prod B).Fss ↔ A.Fss ∧ B.Fss := by
  simp [fss_iff_semisimple]

@[simp] theorem fss_pi_iff : (pi Z).Fss ↔ ∀ i, (Z i).Fss := by simp [fss_iff_semisimple]

@[simp] theorem fss_dual_iff : A.dual.Fss ↔ A.Fss := by simp [fss_iff_semisimple]

theorem fss_eq {A B : WD k W} (hr : A.r.fss A.openKer = B.r) (hn : HEq A.N B.N) :
    A.fss = B :=
  ext_r ((r_fss A).trans hr) ((heq_of_eq (N_fss A)).trans hn)

theorem fss_prod : (A.prod B).fss = A.fss.prod B.fss := by
  refine fss_eq ?_ HEq.rfl
  rw [r_prod A.fss, r_fss, r_fss]
  exact FRep.fss_prod A.openKer B.openKer

theorem fss_tensor : (A.tensor B).fss = A.fss.tensor B.fss := by
  refine fss_eq ?_ HEq.rfl
  rw [r_tensor A.fss, r_fss, r_fss]
  exact FRep.fss_tensor A.openKer B.openKer

theorem fss_linHom : (A.linHom B).fss = A.fss.linHom B.fss := by
  refine fss_eq ?_ HEq.rfl
  rw [r_linHom A.fss, r_fss, r_fss]
  exact FRep.fss_linHom A.openKer B.openKer

theorem fss_dual : (A.dual).fss = A.fss.dual := by
  refine fss_eq ?_ HEq.rfl
  rw [r_dual A.fss, r_fss]
  exact FRep.fss_dual A.openKer

theorem fss_pi : (pi Z).fss = pi (fun i => (Z i).fss) := by
  refine fss_eq ?_ HEq.rfl
  simp only [r_pi (fun i => (Z i).fss), r_fss]
  exact FRep.fss_pi (fun i => (Z i).openKer)

theorem fss_ofZero {X : FRep k W} (hx : X.OpenKer) :
    (ofZero X hx).fss = ofZero (X.fss hx) hx.fss :=
  fss_eq rfl HEq.rfl

@[simp] theorem fss_ofZero_iff {X : FRep k W} (hx : X.OpenKer) :
    (ofZero X hx).Fss ↔ X.Semisimple :=
  fss_iff_semisimple _

theorem fss_scale (a : k) : (A.scale a).fss = A.fss.scale a :=
  fss_eq (r_fss A).symm HEq.rfl

@[simp] theorem fss_scale_iff (a : k) : (A.scale a).Fss ↔ A.Fss := Iff.rfl

theorem fss_twistChar (χ : W →* k) (hχ : IsOpen (χ.ker : Set W)) :
    (A.twistChar χ hχ).fss = A.fss.twistChar χ hχ := by
  refine fss_eq ?_ HEq.rfl
  rw [r_twistChar A.fss, r_fss]
  exact FRep.fss_twist A.openKer χ hχ

@[simp] theorem fss_twistChar_iff (χ : W →* k) (hχ : IsOpen (χ.ker : Set W)) :
    (A.twistChar χ hχ).Fss ↔ A.Fss := by simp [fss_iff_semisimple]

theorem fss_unram (a : kˣ) : (A.unram a).fss = A.fss.unram a := fss_twistChar A _ _

theorem fss_tate (n : ℤ) : (A.tate n).fss = A.fss.tate n := fss_unram A _

@[simp] theorem fss_unram_iff (a : kˣ) : (A.unram a).Fss ↔ A.Fss :=
  fss_twistChar_iff A _ _

@[simp] theorem fss_tate_iff (n : ℤ) : (A.tate n).Fss ↔ A.Fss :=
  fss_unram_iff A _

variable {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']
  (f : W' →* W) (hf : Compatible f)

theorem fss_comp : (A.comp f hf).fss = A.fss.comp f hf := by
  refine fss_eq ?_ HEq.rfl
  rw [r_comp A.fss, r_fss]
  exact FRep.fss_comp A.openKer f hf.continuous

@[simp] theorem fss_comp_iff : (A.comp f hf).Fss ↔ A.Fss := by
  rw [fss_iff_semisimple, fss_iff_semisimple]
  exact A.openKer.semisimple_comp_iff f hf

namespace Fss

variable {A B Z}

theorem prod (ha : A.Fss) (hb : B.Fss) : (A.prod B).Fss :=
  (fss_prod_iff ..).mpr ⟨ha, hb⟩

theorem pi (h : ∀ i, (Z i).Fss) : (pi Z).Fss := (fss_pi_iff _).mpr h

theorem dual (ha : A.Fss) : A.dual.Fss := (fss_dual_iff _).mpr ha

theorem unram (ha : A.Fss) (a : kˣ) : (A.unram a).Fss := (fss_unram_iff ..).mpr ha

theorem tate (ha : A.Fss) (n : ℤ) : (A.tate n).Fss := (fss_tate_iff ..).mpr ha

theorem comp (ha : A.Fss) : (A.comp f hf).Fss := (fss_comp_iff ..).mpr ha

theorem tensor (ha : A.Fss) (hb : B.Fss) : (A.tensor B).Fss :=
  fss_eq_self.mp (by rw [fss_tensor, ha.fss_eq, hb.fss_eq])

theorem linHom (ha : A.Fss) (hb : B.Fss) : (A.linHom B).Fss :=
  fss_eq_self.mp (by rw [fss_linHom, ha.fss_eq, hb.fss_eq])

end Fss

/-! ### Unipotent parts -/

theorem U_formula (x : A) :
    A.U x = Jordan.ss (A.r.ρ (frob W)⁻¹) (A.r.ρ (frob W) x) := by
  rw [← ρ_fss, ← A.ρ_fss_mul, mul_apply, Representation.inv_self_apply, deg_frob, zpow_one]
  rfl

theorem U_comp (x : A) :
    (A.comp f hf).U x = (A.unipotent ^ hf.d) x := by
  change (Equiv.opUnit (A.comp f hf).unipotent).val x = _
  rw [opUnit_unipotent]
  rw [show (A.comp f hf).r.ρu (frob W') = A.r.ρu (f (frob W')) from Units.ext rfl]
  rw [U_ρu, hf.deg_eq, deg_frob, mul_one, zpow_natCast]
  rfl

open Function

variable {A B} in
theorem semiconj_U_of_smul (φ : A →ₗ[k] B) (b : k)
    (h : ∀ x, B.r.ρ (frob W) (φ x) = b • φ (A.r.ρ (frob W) x)) :
    Semiconj φ A.U B.U := by
  change Semiconj φ (Equiv.opUnit A.unipotent).val (Equiv.opUnit B.unipotent).val
  rw [opUnit_unipotent, opUnit_unipotent]
  exact Jordan.semiconj_U_of_smul φ b h

theorem U_twistChar (χ : W →* k) (hχ : IsOpen (χ.ker : Set W)) (x : A) :
    (A.twistChar χ hχ).U x = A.U x :=
  (semiconj_U_of_smul (A := A) (B := A.twistChar χ hχ) LinearMap.id
    (χ (frob W)) (fun _ => rfl) x).symm

theorem U_unram (a : kˣ) (x : A) : (A.unram a).U x = A.U x := U_twistChar A _ _ x
theorem U_tate (n : ℤ) (x : A) : (A.tate n).U x = A.U x := U_unram A _ x
theorem U_scale (a : k) (x : A) : (A.scale a).U x = A.U x := by rw [U_formula, U_formula]; rfl

theorem U_prod (x : A × B) :
    (A.prod B).U x = (A.U x.1, B.U x.2) :=
  Prod.ext ((fst A B).semiconj_U x) ((snd A B).semiconj_U x)

theorem U_pi (x : ∀ i, Z i) (i : ι) :
    (pi Z).U x i = (Z i).U (x i) :=
  (proj Z i).semiconj_U x

open scoped TensorProduct

theorem U_tensor_tmul (x : A) (y : B) :
    (A.tensor B).U (x ⊗ₜ[k] y) = A.U x ⊗ₜ[k] B.U y := by
  rw [U_formula, U_formula A, U_formula B]
  have h (g : W) : (A.tensor B).r.ρ g = TensorProduct.map (A.r.ρ g) (B.r.ρ g) := rfl
  rw [h, h, Jordan.ss_tensor, TensorProduct.map_tmul, TensorProduct.map_tmul]

variable {A B}

/-- Compatibility with bilinear maps. -/
theorem U_bilinear {C : WD k W} (p : A →ₗ[k] B →ₗ[k] C)
    (h : ∀ g x y, p (A.r.ρ g x) (B.r.ρ g y) = C.r.ρ g (p x y))
    (x : A) (y : B) :
    p (A.U x) (B.U y) = C.U (p x y) := by
  let t : (A.tensor B) →ₗ[k] C := TensorProduct.lift p
  have ht (x y) : t (x ⊗ₜ[k] y) = p x y := TensorProduct.lift.tmul _ _
  rw [← ht, ← U_tensor_tmul, ← ht]
  apply ((semiconj_iff t).mp _).2
  intro g z
  change A ⊗[k] B at z
  change t (TensorProduct.map (A.r.ρ g) (B.r.ρ g) z) = _
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => rw [TensorProduct.map_tmul, ht, ht, h]

variable (A B)

theorem U_linHom (φ : A →ₗ[k] B) :
    (A.linHom B).U φ = B.unipotent.op ∘ₗ φ ∘ₗ A.unipotent.symm.op := by
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := A.unipotent.surjective x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Equiv.op_apply, Equiv.op_apply,
    Equiv.symm_apply_apply]
  apply U_bilinear (A := A.linHom B) (B := A) (C := B) LinearMap.id _ φ x
  intro g ψ y
  change B.r.ρ g ((show A →ₗ[k] B from ψ) (A.r.ρ g⁻¹ _)) = _
  rw [Representation.inv_self_apply]
  rfl

theorem U_dual (φ : Dual k A) :
    A.dual.U φ = φ ∘ₗ A.unipotent.symm.op := by
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := A.unipotent.surjective x
  rw [LinearMap.comp_apply, Equiv.op_apply, Equiv.symm_apply_apply]
  have h := U_bilinear (A := A.dual) (B := A) (C := 1) LinearMap.id (by
    intro g ψ y
    change (show Dual k A from ψ) (A.r.ρ g⁻¹ (A.r.ρ g y)) = _
    rw [Representation.inv_self_apply]; rfl) φ x
  rw [(U_eq_id _).mpr Fss_one] at h
  exact h

end OAI.NumberTheory.Langlands.WD
