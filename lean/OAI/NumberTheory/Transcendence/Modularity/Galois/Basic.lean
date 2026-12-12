module

public import OAI.NumberTheory.Transcendence.Modularity.Galois.Coeff

/-!
# Rank-two representations: elementary operations

Adds simp lemmas reducing traces and determinants of representation operations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local Matrix

namespace GR

variable {p q : Nat.Primes}
variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable {G : Type*}

section
variable [Monoid G] (ρ : GR G A) (g : G)

lemma ext {ρ σ : GR G A} (h : ∀ g i j, ρ g i j = σ g i j) : ρ = σ :=
  MonoidHom.ext fun g ↦ GeneralLinearGroup.ext (h g)

lemma det_apply : (ρ.det g).val = (ρ g).val.det := rfl

lemma tr_mul (h : G) : ρ.tr (g*h) = ρ.tr (h*g) := by
  simp only [tr, _root_.map_mul, Units.val_mul]
  exact trace_mul_comm ..

section
variable (f : A →+* B)

lemma map_apply : ρ.map f g = GeneralLinearGroup.map f (ρ g) := rfl

lemma map_apply_val : (ρ.map f g).val = f.mapMatrix (ρ g).val := rfl

@[simp] lemma map_apply_apply (i j : Fin 2) : ρ.map f g i j = f (ρ g i j) := rfl

@[simp] lemma tr_map : (ρ.map f).tr g = f (ρ.tr g) :=
  by simp [tr, trace]

@[simp] lemma det_map : (ρ.map f).det g = Units.map f.toMonoidHom (ρ.det g) :=
  GeneralLinearGroup.map_det ..

lemma map_map (h : B →+* C) :
    (ρ.map f).map h = ρ.map (h.comp f) :=
  ext fun _ _ _ ↦ rfl

lemma map_injective (hf : Function.Injective f) :
    Function.Injective (fun σ : GR G A ↦ σ.map f) :=
  fun _ _ h ↦ ext fun g i j ↦ hf (congrArg (fun σ : GR G B ↦ σ g i j) h)

end

def change (s : GL (Fin 2) A) : GR G A :=
  (MulAut.conj s).toMonoidHom.comp ρ

section
variable (s : GL (Fin 2) A)

lemma change_apply : ρ.change s g = s * ρ g * s⁻¹ := rfl

@[simp] lemma tr_change : (ρ.change s).tr g = ρ.tr g := by
  rw [tr, change_apply, Units.val_mul, trace_mul_comm, ← Units.val_mul, inv_mul_cancel_left]
  rfl

@[simp] lemma det_change : (ρ.change s).det = ρ.det := by
  refine MonoidHom.ext fun g ↦ ?_
  simp [det, change_apply]

lemma change_change (t : GL (Fin 2) A) :
    (ρ.change s).change t = ρ.change (t*s) := by
  refine MonoidHom.ext fun g ↦ ?_
  simp [change_apply, mul_assoc]

@[simp] lemma change_one : ρ.change 1 = ρ := by
  refine MonoidHom.ext fun g ↦ ?_
  simp [change_apply]

lemma map_change (f : A →+* B) :
    (ρ.change s).map f = (ρ.map f).change (GeneralLinearGroup.map f s) := by
  refine MonoidHom.ext fun g ↦ ?_
  simp [map_apply, change_apply]

end

section
variable (χ : G →* Aˣ)

def twist : GR G A where
  toFun g := GeneralLinearGroup.scalar _ (χ g) * ρ g
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul, map_mul, map_mul, mul_assoc, ← mul_assoc _ (ρ x),
      GeneralLinearGroup.scalar_commute _ (ρ x)]
    simp only [mul_assoc]

lemma twist_apply :
    ρ.twist χ g = GeneralLinearGroup.scalar _ (χ g) * ρ g := rfl

lemma twist_apply_val :
    (ρ.twist χ g).val = (χ g).val • (ρ g).val := by
  rw [twist_apply, Units.val_mul, GeneralLinearGroup.coe_scalar, Algebra.smul_def]
  rfl

@[simp] lemma tr_twist :
    (ρ.twist χ).tr g = (χ g).val * ρ.tr g := by
  rw [tr, twist_apply_val, trace_smul]
  rfl

@[simp] lemma det_twist :
    (ρ.twist χ).det g = χ g ^ 2 * ρ.det g := by
  simp [det, twist_apply, GeneralLinearGroup.det_scalar]

lemma twist_twist (χ' : G →* Aˣ) :
    (ρ.twist χ).twist χ' = ρ.twist (χ'*χ) := by
  refine MonoidHom.ext fun g ↦ ?_
  simp [twist_apply, mul_assoc]

@[simp] lemma twist_one : ρ.twist 1 = ρ := by
  refine MonoidHom.ext fun g ↦ ?_
  simp [twist_apply]

lemma map_twist (f : A →+* B) :
    (ρ.twist χ).map f = (ρ.map f).twist ((Units.map f.toMonoidHom).comp χ) := by
  refine MonoidHom.ext fun g ↦ ?_
  simp [map_apply, twist_apply, GeneralLinearGroup.map_scalar]

end
end

section
variable [Group G] (ρ : GR G A)

lemma tr_conj (s g : G) : ρ.tr (s * g * s⁻¹) = ρ.tr g := by
  rw [tr_mul, inv_mul_cancel_left]

lemma tr_conj' (s g : G) : ρ.tr (s⁻¹ * g * s) = ρ.tr g := by
  rw [tr_mul, mul_inv_cancel_left]

lemma det_conj (s g : G) : ρ.det (s * g * s⁻¹) = ρ.det g := by
  simp

end

section
variable (ρ : GR GQ A) (q : Nat.Primes)

lemma loc_apply (g : GQp q) : ρ.loc q g = ρ (Modularity.loc q g) := rfl

@[simp] lemma tr_loc (g : GQp q) :
    (ρ.loc q).tr g = ρ.tr (Modularity.loc q g) := rfl

@[simp] lemma det_loc (g : GQp q) :
    (ρ.loc q).det g = ρ.det (Modularity.loc q g) := rfl

lemma loc_map (f : A →+* B) : (ρ.map f).loc q = (ρ.loc q).map f := rfl

lemma loc_change (s : GL (Fin 2) A) :
    (ρ.change s).loc q = (ρ.loc q).change s := rfl

lemma loc_twist (χ : GQ →* Aˣ) :
    (ρ.twist χ).loc q = (ρ.loc q).twist (χ.comp (Modularity.loc q)) := rfl

@[simp] lemma gap_map (f : A →+* B) :
    (ρ.map f).gap q = f (ρ.gap q) := by
  simp [gap]

@[simp] lemma gap_change (s : GL (Fin 2) A) : (ρ.change s).gap q = ρ.gap q := by
  simp [gap]

@[simp] lemma gap_twist (χ : GQ →* Aˣ) : (ρ.twist χ).gap q = ρ.gap q := by
  simp only [gap, tr_twist, det_twist, mul_pow]
  rw [← Units.val_pow_eq_pow_val, mul_comm (_:A) ((ρ.tr _) ^ _),
      ← mul_assoc, mul_assoc, ← Units.val_mul,
      mul_inv, mul_inv_cancel_left]

end

lemma Unram.map {ρ : GR (GQp q) A} (h : ρ.Unram) (f : A →+* B) :
    (ρ.map f).Unram := by
  intro g hg
  rw [map_apply, h g hg, map_one]

lemma Unram.change {ρ : GR (GQp q) A} (h : ρ.Unram) (s : GL (Fin 2) A) :
    (ρ.change s).Unram := by
  intro g hg
  rw [change_apply, h g hg, mul_one, mul_inv_cancel]

lemma Unram.twist {ρ : GR (GQp q) A} (h : ρ.Unram) {χ : GQp q →* Aˣ}
    (hχ : ∀ g ∈ inertia q, χ g = 1) : (ρ.twist χ).Unram := by
  intro g hg
  rw [twist_apply, h g hg, hχ g hg, map_one, mul_one]

section
variable [Group G] [TopologicalSpace G] [TopologicalSpace A]
variable {ρ : GR G A}

lemma continuous_iff_val [ContinuousInv G] :
    Continuous ρ ↔ Continuous (fun g => (ρ g).val) := by
  refine Units.continuous_iff.trans ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
  simp_rw [← map_inv]
  exact h.comp continuous_inv

lemma continuous_iff [ContinuousInv G] :
    Continuous ρ ↔ ∀ i j, Continuous (fun g => ρ g i j) :=
  continuous_iff_val.trans ⟨fun h i j ↦ h.matrix_elem i j, continuous_matrix⟩

lemma continuous_map [TopologicalSpace B] {f : A →+* B}
    (h : Continuous ρ) (hf : Continuous f) :
    Continuous (ρ.map f) :=
  hf.generalLinearGroup_map.comp h

lemma continuous_loc {ρ : GR GQ A} (h : Continuous ρ) (q : Nat.Primes) :
    Continuous (ρ.loc q) :=
  h.comp (continuous_resQ (embed q))

variable [IsTopologicalRing A]

lemma continuous_tr (h : Continuous ρ) : Continuous ρ.tr :=
  (Units.continuous_val.comp h).matrix_trace

lemma continuous_det (h : Continuous ρ) : Continuous ρ.det :=
  GeneralLinearGroup.continuous_det.comp h

lemma continuous_change (h : Continuous ρ) (s : GL (Fin 2) A) :
    Continuous (ρ.change s) :=
  (continuous_const.mul h).mul continuous_const

lemma continuous_twist [ContinuousInv G] (h : Continuous ρ) {χ : G →* Aˣ} (hc : Continuous χ) :
    Continuous (ρ.twist χ) := by
  rw [continuous_iff_val]
  simp_rw [twist_apply_val]
  exact (Units.continuous_val.comp hc).smul (Units.continuous_val.comp h)

end

section
variable [Group G]

lemma exists_of_mul (m : G → Matrix (Fin 2) (Fin 2) A) (h₁ : m 1 = 1)
    (h : ∀ g g', m (g*g') = m g * m g') :
    ∃ ρ : GR G A, ∀ g, (ρ g).val = m g := by
  let f : G →* Matrix (Fin 2) (Fin 2) A := ⟨⟨m, h₁⟩, h⟩
  exact ⟨f.toHomUnits, fun _ ↦ rfl⟩

lemma exists_of_mem_range (ρ : GR G B) {f : A →+* B} (hf : Function.Injective f)
    (h : ∀ g i j, ρ g i j ∈ Set.range f) :
    ∃ σ : GR G A, σ.map f = ρ := by
  choose a ha using h
  let m g : Matrix (Fin 2) (Fin 2) A := Matrix.of (a g)
  have hm (g) : f.mapMatrix (m g) = (ρ g).val := Matrix.ext fun i j ↦ ha g i j
  have hi : Function.Injective (f.mapMatrix (m := Fin 2)) :=
    fun _ _ e ↦ Matrix.ext fun i j ↦ hf (congrArg (fun b : Matrix (Fin 2) (Fin 2) B ↦ b i j) e)
  obtain ⟨σ, hσ⟩ := exists_of_mul m (hi (by simp [hm]))
    (fun g g' ↦ hi (by simp only [hm, map_mul, Units.val_mul]))
  exact ⟨σ, MonoidHom.ext fun g ↦ Units.ext (by rw [map_apply_val, hσ, hm])⟩

end

lemma continuous_reduce {ρ : GR GQ ℤ_[p]} (h : Continuous ρ) :
    Continuous ρ.reduce :=
  continuous_map h continuous_toZMod

lemma continuous_reduceBar [Group G] [TopologicalSpace G] {ρ : GR G (OBar p)}
    (h : Continuous ρ) :
    Continuous ρ.reduceBar :=
  continuous_map h (continuous_residue _)

lemma reduceBar_zp (ρ : GR GQ ℤ_[p]) :
    (ρ.map (algebraMap _ (OBar p))).reduceBar = ρ.reduce.toBar :=
  ext fun _ _ _ ↦ residue_algebraMap_zp _ _ _

end GR

lemma Res.continuous_toBar {p : Nat.Primes} {ρ : Res p} (h : Continuous ρ) :
    Continuous ρ.toBar :=
  GR.continuous_map h continuous_of_discreteTopology

lemma continuous_cycMod (p : Nat.Primes) : Continuous (cycMod p) :=
  (Units.continuous_map (f := PadicInt.toZMod.toMonoidHom) continuous_toZMod).comp
    (continuous_cycQ p)

end OAI.NumberTheory.Transcendence.Modularity
