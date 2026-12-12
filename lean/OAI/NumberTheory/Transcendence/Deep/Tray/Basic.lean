module

public import OAI.NumberTheory.Transcendence.Deep.CDGA.Ideal
public import OAI.NumberTheory.Transcendence.Geo.Log.Prelog
public import Mathlib.RingTheory.DividedPowers.DPMorphism
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Data.ENat.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u

open Function

/-- Filtered dg ring with compatible divided powers. See `CDGA` for
the grading conventions: the homogeneous pieces need not be independent
or span, and we have strict graded commutativity. -/
structure Tray.Frame extends CDGA where
  nonneg : toGA.Nonneg
  F : ℕ → toCDGA.DGIdeal
  F_zero : F 0 = ⊤
  F_anti : Antitone F
  F_mul {i j x y} : x ∈ F i → y ∈ F j → x * y ∈ F (i + j)
  deg_F {i : ℕ} {x} : x ∈ deg i → x ∈ F i
  shadow (x : carrier) : ∃ a : toGA.deg0, x - a ∈ F 1
  pd : DividedPowers (F 1).deg0
  F_dpow {i} {x : toGA.deg0} (n : ℕ) :
    1 ≤ i → x ∈ (F i).deg0 → pd n x ∈ (F (i * n)).deg0
  d_dpow (n : ℕ) {x} (hx : x ∈ (F 1).deg0) :
    d (pd (n + 1) x) = pd n x • d x

namespace Tray.Frame

instance : CoeSort Frame (Type _) := ⟨fun T => T.carrier⟩
instance : Coe Frame CDGA := ⟨toCDGA⟩

attribute [simp] F_zero

section
variable (T : Frame)

/-- The divided power ideal. -/
abbrev J : Ideal T.deg0 := (T.F 1).deg0

/-- Filtration stops. -/
def At (L : ℕ∞) : Prop := ∀ i : ℕ, L ≤ i → T.F i = ⊥

/-- With this hypothesis, the PD ideal of T (and of every tray under
it) is nil, after truncating at L. -/
def Safe (L : ℕ∞) : Prop := L = ⊤ → ∃ n : ℕ, 0 < n ∧ (n : T) = 0

/-- Unit condition in degree zero. -/
def UnitOK : Prop := ∀ ⦃x⦄, x ∈ T.J → IsUnit (1 + x)

end

/-- Morphism (filtered, PD, dg). -/
structure Hom (T S : Frame) extends toCDGA : CDGA.Hom T S where
  map_F {i x} : x ∈ T.F i → f x ∈ S.F i
  map_dpow (n : ℕ) {x} : x ∈ T.J → toGA.f0 (T.pd n x) = S.pd n (toGA.f0 x)

end Tray.Frame

/-- A PD tray: a filtered dg ring with divided powers (see `Frame`)
and integral log structure. We require the PD ideal to lie in the
Jacobson radical; not required nil. -/
structure Tray extends Tray.Frame.{u} where
  unitOK : toFrame.UnitOK
  log : Prelog.{u,u} toGA.deg0
  isLog : log.IsLog
  cancel : IsCancelMul log.M
  dlog : log.M → carrier
  dlog_mem (m) : dlog m ∈ deg 1
  d_dlog (m) : d (dlog m) = 0
  dlog_mul (m n) : dlog (m * n) = dlog m + dlog n
  d_α (m) : d (log.α m) = log.α m • dlog m

namespace Tray

instance : CoeSort Tray (Type _) := ⟨fun T => T.carrier⟩
instance : Coe Tray Frame := ⟨toFrame⟩
attribute [instance] cancel
attribute [simp] dlog_mul dlog_mem d_dlog

/-- Underlying log ring. -/
abbrev src (T : Tray) : PLRing := T.log.bundle

/-- Morphism of trays. In addition to the frame map (including
`φ.f` total ring map, `φ.f0` degree zero), a monoid map `φ.map`
compatible with α and dlog. -/
structure Hom (T S : Tray) extends toFrame : Frame.Hom T S where
  log : T.log.Hom S.log toGA.f0
  map_dlog (m) : f (T.dlog m) = S.dlog (log.map m)

attribute [simp] Hom.map_dlog

/-! ## Frame API -/

namespace Frame
variable {A B T S : Frame} {L L' : ℕ∞}

section
variable (T)

lemma mem_J {x : T.deg0} : x ∈ T.J ↔ (x : T) ∈ T.F 1 := Iff.rfl

lemma F_pow {i} {x : T} (hx : x ∈ T.F i) (n : ℕ) :
    x ^ n ∈ T.F (i * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact T.F_mul ih hx

lemma eq_zero_neg {i : ℤ} {x : T} (hi : i < 0) (hx : x ∈ T.deg i) : x = 0 := by
  rw [T.nonneg i hi] at hx; exact hx

lemma deg_F_of_le {i : ℤ} {n : ℕ} {x : T} (hi : (n : ℤ) ≤ i)
    (hx : x ∈ T.deg i) : x ∈ T.F n := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
  exact T.F_anti (by exact_mod_cast hi : n ≤ m) (T.deg_F hx)

lemma deg_F_one {i : ℤ} {x : T} (hi : i ≠ 0) (hx : x ∈ T.deg i) : x ∈ T.F 1 := by
  rcases lt_or_gt_of_ne hi with h|h
  · rw [T.eq_zero_neg h hx]; exact zero_mem _
  · exact T.deg_F_of_le (by omega) hx

lemma d_mem_F_one (x : T) : T.d x ∈ T.F 1 := by
  obtain ⟨a, ha⟩ := T.shadow x
  have t := (T.F 1).d_mem ha
  have u := T.deg_F (i := 1) (T.d_mem a.property)
  simpa using add_mem t u

lemma sign_shadow (x : T) : T.sign x - x ∈ T.F 1 := by
  obtain ⟨a, ha⟩ := T.shadow x
  simpa using sub_mem ((T.F 1).sign_mem ha) ha

lemma F_dpow_one (n : ℕ) {x : T.deg0} (hx : x ∈ T.J) :
    T.pd n x ∈ (T.F n).deg0 := by
  simpa only [one_mul] using T.F_dpow n le_rfl hx

lemma d_dpow' (n : ℕ) (x : T.deg0) :
    T.d (T.pd (n + 1) x) = T.pd n x • T.d x := by
  by_cases h : x ∈ T.J
  · exact T.d_dpow n h
  · simp [T.pd.dpow_null h]

@[simp] lemma at_top : T.At ⊤ := by simp [At]

lemma at_coe (n : ℕ) : T.At n ↔ T.F n = ⊥ := by
  refine ⟨fun h => h n le_rfl, fun h i hi => ?_⟩
  exact le_bot_iff.mp ((T.F_anti (by exact_mod_cast hi : n ≤ i)).trans h.le)

lemma safe_of_ne_top (h : L ≠ ⊤) : T.Safe L := fun e => False.elim (h e)

@[simp] lemma safe_coe (n : ℕ) : T.Safe n := T.safe_of_ne_top (by simp)

lemma safe_of_char {n : ℕ} (hn : 0 < n) (h : (n : T) = 0) : T.Safe L :=
  fun _ => ⟨n, hn, h⟩

lemma pow_zero_of_char {n : ℕ} (hn : 0 < n) (h : (n : T) = 0)
    {x} (hx : x ∈ T.J) : x ^ n = 0 := by
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hn le_rfl
  rw [← T.pd.factorial_mul_dpow_eq_pow hx, hm]
  apply GA.Piece.ext
  simp [h]

end

lemma At.mono (ha : T.At L) (h : L ≤ L') : T.At L' :=
  fun i hi => ha i (h.trans hi)

lemma At.eq_zero (ha : T.At L) {i : ℕ} (hi : L ≤ i)
    {x : T} (hx : x ∈ T.F i) : x = 0 := by
  rw [ha _ hi] at hx; exact hx

lemma At.pow_zero (ha : T.At L) {i : ℕ} (hi : L ≤ i) {x : T}
    (hx : x ∈ T.F 1) : x ^ i = 0 :=
  ha.eq_zero hi (by simpa using T.F_pow hx i)

lemma At.dpow_zero (ha : T.At L) {i : ℕ} (hi : L ≤ i)
    {x} (hx : x ∈ T.J) : T.pd i x = 0 :=
  GA.Piece.ext (ha.eq_zero hi (T.F_dpow_one i hx))

lemma Safe.mono (hs : T.Safe L) (h : L' ≤ L) : T.Safe L' :=
  fun e => hs (top_unique (e ▸ h))

lemma Safe.nil (hs : T.Safe L) (ha : T.At L) {x}
    (hx : x ∈ T.J) : IsNilpotent x := by
  induction L using ENat.recTopCoe with
  | top =>
    obtain ⟨_, hn, h⟩ := hs rfl
    exact ⟨_, T.pow_zero_of_char hn h hx⟩
  | coe n =>
    exact ⟨n, GA.Piece.ext (ha.pow_zero le_rfl hx)⟩

lemma Safe.unitOK (hs : T.Safe L) (ha : T.At L) : T.UnitOK :=
  fun _ hx => (hs.nil ha hx).isUnit_one_add

lemma UnitOK.unit_one (h : T.UnitOK) {x : T.deg0}
    (hx : x - 1 ∈ T.J) : IsUnit x := by simpa using h hx

lemma UnitOK.unit (h : T.UnitOK) {x y : T.deg0}
    (he : x - y ∈ T.J) (hy : IsUnit y) : IsUnit x := by
  have t := T.J.mul_mem_right (↑hy.unit⁻¹) he
  rw [sub_mul, hy.mul_val_inv] at t
  exact isUnit_of_mul_isUnit_left (h.unit_one t)

lemma UnitOK.unit_iff (h : T.UnitOK) {x y : T.deg0}
    (he : x - y ∈ T.J) : IsUnit x ↔ IsUnit y :=
  ⟨h.unit (by simpa using neg_mem he), h.unit he⟩

lemma Safe.map (hs : T.Safe L) (φ : T.Hom S) : S.Safe L := by
  intro e
  obtain ⟨n, hn, h⟩ := hs e
  exact ⟨n, hn, by simpa using congrArg φ.f h⟩

namespace Hom

instance : Coe (T.Hom S) (CDGA.Hom T S) := ⟨toCDGA⟩

lemma toCDGA_injective : Injective (toCDGA : T.Hom S → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext] lemma ext {φ ψ : T.Hom S} (h : ∀ x, φ.f x = ψ.f x) : φ = ψ :=
  toCDGA_injective (CDGA.Hom.ext h)

lemma congr_f {φ ψ : T.Hom S} (h : φ = ψ) (x : T) : φ.f x = ψ.f x := h ▸ rfl

lemma congr_f0 {φ ψ : T.Hom S} (h : φ = ψ) (x : T.deg0) : φ.f0 x = ψ.f0 x := h ▸ rfl

lemma map_F0 (φ : T.Hom S) {i x} (hx : x ∈ (T.F i).deg0) :
    φ.f0 x ∈ (S.F i).deg0 := φ.map_F hx

lemma map_J (φ : T.Hom S) {x} (hx : x ∈ T.J) : φ.f0 x ∈ S.J :=
  φ.map_F0 hx

lemma isDPMorphism (φ : T.Hom S) : DividedPowers.IsDPMorphism T.pd S.pd φ.f0 where
  ideal_comp := Ideal.map_le_iff_le_comap.mpr (fun _ => φ.map_J)
  dpow_comp _ hx := (φ.map_dpow _ hx).symm

def id (T : Frame) : T.Hom T where
  toCDGA := .id _
  map_F h := h
  map_dpow _ _ _ := rfl

@[simp] lemma id_toCDGA : (id T).toCDGA = .id _ := rfl

def comp (ψ : T.Hom S) (φ : A.Hom T) : A.Hom S where
  toCDGA := ψ.toCDGA.comp φ.toCDGA
  map_F h := ψ.map_F (φ.map_F h)
  map_dpow n _ hx :=
    (congrArg ψ.f0 (φ.map_dpow n hx)).trans (ψ.map_dpow n (φ.map_J hx))

@[simp] lemma comp_toCDGA (ψ : T.Hom S) (φ : A.Hom T) :
    (ψ.comp φ).toCDGA = ψ.toCDGA.comp φ.toCDGA := rfl

@[simp] lemma id_comp (φ : T.Hom S) : (id S).comp φ = φ := rfl

@[simp] lemma comp_id (φ : T.Hom S) : φ.comp (id T) = φ := rfl

lemma comp_assoc (χ : S.Hom B) (ψ : T.Hom S) (φ : A.Hom T) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := rfl

/-- Bijective on ring, degrees and filtration. -/
structure IsoFrame (φ : T.Hom S) : Prop extends GA.Hom.Bijective φ.toGA where
  mem_F {i x} : φ.f x ∈ S.F i → x ∈ T.F i

lemma isoFrame {φ : T.Hom S} {σ : S.Hom T}
    (hl : σ.comp φ = id T) (hr : φ.comp σ = id S) : φ.IsoFrame where
  toBijective := CDGA.Hom.bijective (σ := σ.toCDGA)
    (congrArg toCDGA hl) (congrArg toCDGA hr)
  mem_F {i x} hx := by
    have e : σ.f (φ.f x) = x := congr_f hl x
    exact e ▸ σ.map_F hx

lemma id_isoFrame : (id T).IsoFrame := isoFrame (σ := id T) rfl rfl

lemma IsoFrame.comp {ψ : T.Hom S} {φ : A.Hom T}
    (k : ψ.IsoFrame) (h : φ.IsoFrame) : (ψ.comp φ).IsoFrame where
  toBijective := k.toBijective.comp h.toBijective
  mem_F hx := h.mem_F (k.mem_F hx)

section
variable {φ : T.Hom S} (h : φ.IsoFrame)
include h

lemma IsoFrame.mem_F_iff {i x} : φ.f x ∈ S.F i ↔ x ∈ T.F i :=
  ⟨h.mem_F, φ.map_F⟩

lemma IsoFrame.mem_F0_iff {i x} : φ.f0 x ∈ (S.F i).deg0 ↔ x ∈ (T.F i).deg0 :=
  h.mem_F_iff

lemma IsoFrame.mem_J_iff {x} : φ.f0 x ∈ S.J ↔ x ∈ T.J :=
  h.mem_F0_iff

end

def symm (φ : T.Hom S) (h : φ.IsoFrame) : S.Hom T where
  toCDGA := φ.toCDGA.symm h.toBijective
  map_F hx := h.mem_F (by simpa)
  map_dpow n x hx := by
    have k (y : S.deg0) : φ.f0 ((φ.toCDGA.symm h.toBijective).f0 y) = y :=
      GA.Piece.ext (CDGA.Hom.f_symm_apply φ.toCDGA h.toBijective y)
    apply h.f0_bijective.1
    rw [k, φ.map_dpow n (h.mem_J_iff.mp (by rw [k]; exact hx)), k]

variable {φ : T.Hom S} (h : φ.IsoFrame)

lemma symm_toCDGA : (φ.symm h).toCDGA = φ.toCDGA.symm h.toBijective := rfl

@[simp] lemma symm_comp : (φ.symm h).comp φ = id T :=
  toCDGA_injective (CDGA.Hom.symm_comp φ.toCDGA h.toBijective)

@[simp] lemma comp_symm : φ.comp (φ.symm h) = id S :=
  toCDGA_injective (CDGA.Hom.comp_symm φ.toCDGA h.toBijective)

lemma IsoFrame.symm : (φ.symm h).IsoFrame :=
  isoFrame (comp_symm h) (symm_comp h)

@[simp] lemma symm_f_apply (x : T) : (φ.symm h).f (φ.f x) = x :=
  congr_f (symm_comp h) x

@[simp] lemma f_symm_apply (y : S) : φ.f ((φ.symm h).f y) = y :=
  congr_f (comp_symm h) y

@[simp] lemma symm_f0_apply (x : T.deg0) : (φ.symm h).f0 (φ.f0 x) = x :=
  congr_f0 (symm_comp h) x

@[simp] lemma f0_symm_apply (y : S.deg0) : φ.f0 ((φ.symm h).f0 y) = y :=
  congr_f0 (comp_symm h) y

end Hom

lemma At.of_injective (ha : S.At L) {φ : T.Hom S} (h : Injective φ.f) : T.At L :=
  fun _ hi => le_bot_iff.mp fun _ hx => CDGA.DGIdeal.mem_bot.mpr
    (h ((ha.eq_zero hi (φ.map_F hx)).trans (map_zero _).symm))

lemma Hom.IsoFrame.at_iff {φ : T.Hom S} (h : φ.IsoFrame) : T.At L ↔ S.At L :=
  ⟨fun ha => ha.of_injective h.symm.injective, fun ha => ha.of_injective h.injective⟩

lemma Safe.of_injective (hs : S.Safe L) {φ : T.Hom S} (h : Injective φ.f) : T.Safe L := by
  intro e
  obtain ⟨n, hn, k⟩ := hs e
  exact ⟨n, hn, h (by simpa using k)⟩

lemma Hom.IsoFrame.safe_iff {φ : T.Hom S} (h : φ.IsoFrame) : T.Safe L ↔ S.Safe L :=
  ⟨fun hs => hs.map φ, fun hs => hs.of_injective h.injective⟩

end Frame

/-! ## dlog of a unit

Makes sense in any CDGA.
-/

end Tray

namespace CDGA

variable (A : CDGA)

def dlogUnit (u : A.deg0ˣ) : A :=
  (u⁻¹ : A.deg0ˣ).val • A.d u.val

@[simp] lemma dlogUnit_mem (u : A.deg0ˣ) : A.dlogUnit u ∈ A.deg 1 :=
  A.deg0_smul_mem _ (A.d_mem u.val.property)

@[simp] lemma unit_dlogUnit (u : A.deg0ˣ) :
    u.val • A.dlogUnit u = A.d u.val := by
  simp [dlogUnit, ← mul_smul]

lemma eq_dlogUnit (u : A.deg0ˣ) {x : A} (h : u.val • x = A.d u.val) :
    x = A.dlogUnit u := by
  simp [dlogUnit, ← h, ← mul_smul]

lemma d_mul_deg0 (a b : A.deg0) :
    A.d (a * b : A.deg0) = a • A.d b + b • A.d a := by
  rw [GA.Piece.val_mul, A.d_mul, A.sign_deg0, A.deg0_smul, A.deg0_smul,
      A.comm_deg0 b, add_comm]

@[simp] lemma dlogUnit_mul (u v : A.deg0ˣ) :
    A.dlogUnit (u * v) = A.dlogUnit u + A.dlogUnit v := by
  refine (A.eq_dlogUnit _ ?_).symm
  rw [Units.val_mul, A.d_mul_deg0, smul_add, add_comm]
  rw [mul_smul, A.unit_dlogUnit, mul_comm, mul_smul, A.unit_dlogUnit]

@[simp] lemma dlogUnit_one : A.dlogUnit 1 = 0 := by simp [dlogUnit]

@[simp] lemma dlogUnit_inv (u : A.deg0ˣ) : A.dlogUnit u⁻¹ = - A.dlogUnit u :=
  eq_neg_of_add_eq_zero_left (by rw [← A.dlogUnit_mul]; simp)

@[simp] lemma d_dlogUnit (u : A.deg0ˣ) : A.d (A.dlogUnit u) = 0 := by
  have e := A.d_smul u.val (A.dlogUnit u)
  rw [A.unit_dlogUnit, A.d_d, ← A.unit_dlogUnit, smul_mul_assoc,
    A.mul_self_odd odd_one (A.dlogUnit_mem u), smul_zero, zero_add] at e
  simpa [← mul_smul] using congrArg ((u⁻¹).val • ·) e.symm

@[simp] lemma Hom.map_dlogUnit {A B : CDGA} (φ : A.Hom B) (u : A.deg0ˣ) :
    φ.f (A.dlogUnit u) = B.dlogUnit (Units.map φ.f0 u) := by
  apply B.eq_dlogUnit
  exact (φ.map_smul u.val (A.dlogUnit u)).symm.trans (by simp)

end CDGA

namespace Tray
variable {A B T S : Tray}

section
variable (T)

@[simp] lemma dlog_one : T.dlog 1 = 0 := by simpa using T.dlog_mul 1 1

@[simp] lemma dlog_pow (m : T.log.M) (n : ℕ) : T.dlog (m ^ n) = n • T.dlog m := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, T.dlog_mul, ih, succ_nsmul]

lemma dlog_unit (u : T.deg0ˣ) : T.dlog (T.isLog.unit u) = T.dlogUnit u := by
  apply T.eq_dlogUnit
  simpa using (T.d_α (T.isLog.unit u)).symm

lemma dlog_mem_F (m : T.log.M) : T.dlog m ∈ T.F 1 :=
  T.deg_F (T.dlog_mem m)

end

/-! ## Tray morphisms -/

namespace Hom

instance : Coe (T.Hom S) (Frame.Hom T S) := ⟨toFrame⟩

abbrev map (φ : T.Hom S) : T.log.M →* S.log.M := φ.log.map

lemma comm (φ : T.Hom S) (m : T.log.M) :
    S.log.α (φ.map m) = φ.f0 (T.log.α m) := φ.log.comm m

lemma map_unit (φ : T.Hom S) (u : T.deg0ˣ) :
    φ.map (T.isLog.unit u) = S.isLog.unit (Units.map φ.f0 u) :=
  φ.log.map_unit T.isLog S.isLog u

def src (φ : T.Hom S) : T.src.Hom S.src := ⟨φ.f0, φ.log⟩

@[simp] lemma src_ring (φ : T.Hom S) : φ.src.ring = φ.f0 := rfl

@[simp] lemma src_map (φ : T.Hom S) : φ.src.map = φ.map := rfl

lemma ext' {φ ψ : T.Hom S} (h : φ.toFrame = ψ.toFrame) (k : φ.map = ψ.map) : φ = ψ := by
  cases φ; cases ψ; cases h; cases Prelog.Hom.ext k; rfl

@[ext] lemma ext {φ ψ : T.Hom S}
    (h : ∀ x, φ.f x = ψ.f x) (k : ∀ m, φ.map m = ψ.map m) : φ = ψ :=
  ext' (Frame.Hom.ext h) (MonoidHom.ext k)

lemma congr_f {φ ψ : T.Hom S} (h : φ = ψ) (x : T) : φ.f x = ψ.f x := h ▸ rfl

lemma congr_f0 {φ ψ : T.Hom S} (h : φ = ψ) (x : T.deg0) : φ.f0 x = ψ.f0 x := h ▸ rfl

lemma congr_map {φ ψ : T.Hom S} (h : φ = ψ) (m : T.log.M) : φ.map m = ψ.map m :=
  h ▸ rfl

def id (T : Tray) : T.Hom T where
  toFrame := .id _
  log := .id _
  map_dlog _ := rfl

@[simp] lemma id_toFrame : (id T).toFrame = .id _ := rfl

@[simp] lemma id_map : (id T).map = MonoidHom.id _ := rfl

@[simp] lemma id_src : (id T).src = .id _ := rfl

def comp (ψ : T.Hom S) (φ : A.Hom T) : A.Hom S where
  toFrame := ψ.toFrame.comp φ.toFrame
  log := ψ.log.comp φ.log
  map_dlog _ := by simp

@[simp] lemma comp_toFrame (ψ : T.Hom S) (φ : A.Hom T) :
    (ψ.comp φ).toFrame = ψ.toFrame.comp φ.toFrame := rfl

@[simp] lemma comp_map (ψ : T.Hom S) (φ : A.Hom T) :
    (ψ.comp φ).map = ψ.map.comp φ.map := rfl

@[simp] lemma comp_src (ψ : T.Hom S) (φ : A.Hom T) :
    (ψ.comp φ).src = ψ.src.comp φ.src := rfl

@[simp] lemma id_comp (φ : T.Hom S) : (id S).comp φ = φ := rfl

@[simp] lemma comp_id (φ : T.Hom S) : φ.comp (id T) = φ := rfl

lemma comp_assoc (χ : S.Hom B) (ψ : T.Hom S) (φ : A.Hom T) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := rfl

lemma safe (φ : T.Hom S) {L} (h : T.Safe L) : S.Safe L := h.map φ.toFrame

lemma cancel_left {ψ : T.Hom S} (hf : Injective ψ.f) (hm : Injective ψ.map)
    {φ φ' : A.Hom T} (e : ψ.comp φ = ψ.comp φ') : φ = φ' :=
  ext (fun x => hf (congr_f e x)) (fun x => hm (congr_map e x))

lemma cancel_right {φ : A.Hom T} (hf : Surjective φ.f) (hm : Surjective φ.map)
    {ψ ψ' : T.Hom S} (e : ψ.comp φ = ψ'.comp φ) : ψ = ψ' :=
  ext (fun x => by obtain ⟨y, rfl⟩ := hf x; exact congr_f e y)
      (fun m => by obtain ⟨n, rfl⟩ := hm m; exact congr_map e n)

/-- Bijective on ring, degrees, filtration and monoid. -/
structure IsIso (φ : T.Hom S) : Prop extends Frame.Hom.IsoFrame φ.toFrame where
  map_bijective : Bijective φ.map

lemma isIso {φ : T.Hom S} {σ : S.Hom T}
    (hl : σ.comp φ = id T) (hr : φ.comp σ = id S) : φ.IsIso where
  toIsoFrame := Frame.Hom.isoFrame (σ := σ.toFrame)
    (congrArg toFrame hl) (congrArg toFrame hr)
  map_bijective :=
    ⟨(show LeftInverse σ.map φ.map from congr_map hl).injective,
     fun _ => ⟨_, congr_map hr _⟩⟩

lemma id_isIso : (id T).IsIso := isIso (σ := id T) rfl rfl

lemma IsIso.comp {ψ : T.Hom S} {φ : A.Hom T}
    (k : ψ.IsIso) (h : φ.IsIso) : (ψ.comp φ).IsIso where
  toIsoFrame := k.toIsoFrame.comp h.toIsoFrame
  map_bijective := k.map_bijective.comp h.map_bijective

def mulEquiv (φ : T.Hom S) (h : φ.IsIso) : T.log.M ≃* S.log.M :=
  MulEquiv.ofBijective φ.map h.map_bijective

variable {φ : T.Hom S} (h : φ.IsIso)

@[simp] lemma mulEquiv_apply (m) : φ.mulEquiv h m = φ.map m := rfl

@[simp] lemma map_mulEquiv_symm (m) : φ.map ((φ.mulEquiv h).symm m) = m :=
  (φ.mulEquiv h).apply_symm_apply m

def symm (φ : T.Hom S) (h : φ.IsIso) : S.Hom T where
  toFrame := φ.toFrame.symm h.toIsoFrame
  log := {
    map := (φ.mulEquiv h).symm
    comm := by
      intro m
      apply h.f0_bijective.injective
      rw [← φ.comm, Frame.Hom.f0_symm_apply]
      simp
  }
  map_dlog m := by
    apply h.injective
    change _ = φ.f (T.dlog ((φ.mulEquiv h).symm m))
    simp

lemma symm_toFrame : (φ.symm h).toFrame = φ.toFrame.symm h.toIsoFrame := rfl

@[simp] lemma symm_comp : (φ.symm h).comp φ = id T :=
  ext' (Frame.Hom.symm_comp h.toIsoFrame)
    (MonoidHom.ext fun m => (φ.mulEquiv h).symm_apply_apply m)

@[simp] lemma comp_symm : φ.comp (φ.symm h) = id S :=
  ext' (Frame.Hom.comp_symm h.toIsoFrame)
    (MonoidHom.ext fun m => (φ.mulEquiv h).apply_symm_apply m)

lemma IsIso.symm : (φ.symm h).IsIso :=
  isIso (comp_symm h) (symm_comp h)

@[simp] lemma symm_f_apply (x : T) : (φ.symm h).f (φ.f x) = x :=
  congr_f (symm_comp h) x

@[simp] lemma f_symm_apply (y : S) : φ.f ((φ.symm h).f y) = y :=
  congr_f (comp_symm h) y

@[simp] lemma symm_f0_apply (x : T.deg0) : (φ.symm h).f0 (φ.f0 x) = x :=
  congr_f0 (symm_comp h) x

@[simp] lemma f0_symm_apply (y : S.deg0) : φ.f0 ((φ.symm h).f0 y) = y :=
  congr_f0 (comp_symm h) y

@[simp] lemma symm_map_apply (m : T.log.M) : (φ.symm h).map (φ.map m) = m :=
  congr_map (symm_comp h) m

@[simp] lemma map_symm_apply (m : S.log.M) : φ.map ((φ.symm h).map m) = m :=
  congr_map (comp_symm h) m

include h

lemma IsIso.cancel_left {ψ ψ' : A.Hom T} :
    φ.comp ψ = φ.comp ψ' ↔ ψ = ψ' :=
  ⟨Hom.cancel_left h.injective h.map_bijective.injective, congrArg _⟩

lemma IsIso.cancel_right {ψ ψ' : S.Hom A} :
    ψ.comp φ = ψ'.comp φ ↔ ψ = ψ' :=
  ⟨Hom.cancel_right h.surjective h.map_bijective.surjective, fun e => e ▸ rfl⟩

lemma IsIso.of_comp_left {ψ : A.Hom T} (k : (φ.comp ψ).IsIso) : ψ.IsIso := by
  simpa only [← comp_assoc, symm_comp, id_comp] using h.symm.comp k

lemma IsIso.of_comp_right {ψ : S.Hom A} (k : (ψ.comp φ).IsIso) : ψ.IsIso := by
  simpa only [comp_assoc, comp_symm, comp_id] using k.comp h.symm

end Hom

/-! ## Unit log structure -/

namespace Frame
variable {R R' : Frame}

/-- Tray with just units. -/
abbrev units (R : Frame) (h : R.UnitOK) : Tray where
  toFrame := R
  unitOK := h
  log := Prelog.units _
  isLog := Prelog.units_isLog _
  cancel := inferInstance
  dlog := R.dlogUnit
  dlog_mem := R.dlogUnit_mem
  d_dlog := R.d_dlogUnit
  dlog_mul := R.dlogUnit_mul
  d_α u := (R.unit_dlogUnit u).symm

variable (h : R.UnitOK)

/-- Promote a map to a tray map, source log structure trivial. -/
def unitsLift (φ : R.Hom T.toFrame) : (R.units h).Hom T where
  toFrame := φ
  log := Prelog.unitsHom T.isLog φ.f0
  map_dlog u := (φ.map_dlogUnit u).trans (T.dlog_unit _).symm

@[simp] lemma unitsLift_toFrame (φ : R.Hom T.toFrame) :
    (R.unitsLift h φ).toFrame = φ := rfl

lemma map_units (φ : (R.units h).Hom T) (u : R.deg0ˣ) :
    φ.map u = T.isLog.unit (Units.map φ.f0 u) :=
  T.isLog.eq_unit (φ.comm u)

lemma units_ext {h : R.UnitOK} {φ ψ : (R.units h).Hom T}
    (e : φ.toFrame = ψ.toFrame) : φ = ψ :=
  Tray.Hom.ext' e (MonoidHom.ext fun u => by rw [map_units, map_units, e])

@[simp] lemma unitsLift_apply (φ : (R.units h).Hom T) :
    R.unitsLift h φ.toFrame = φ :=
  units_ext rfl

def unitsEquiv : (R.Hom T.toFrame) ≃ (R.units h).Hom T where
  toFun := R.unitsLift h
  invFun := Tray.Hom.toFrame
  left_inv _ := rfl
  right_inv := unitsLift_apply h

/-- Functoriality. -/
def unitsMap (h' : R'.UnitOK) (φ : R.Hom R') :
    (R.units h).Hom (R'.units h') where
  toFrame := φ
  log := Prelog.unitsMap φ.f0
  map_dlog := φ.map_dlogUnit

@[simp] lemma unitsMap_toFrame (h' : R'.UnitOK) (φ : R.Hom R') :
    (unitsMap h h' φ).toFrame = φ := rfl

@[simp] lemma unitsMap_map (h' : R'.UnitOK) (φ : R.Hom R') :
    (unitsMap h h' φ).map = Units.map φ.f0 := rfl

end Frame
end Tray
end OAI.NumberTheory.Transcendence
