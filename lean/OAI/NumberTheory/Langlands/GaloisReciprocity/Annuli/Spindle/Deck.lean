module

import OAI.NumberTheory.Langlands.Witt.Laurent.PAdic
import OAI.NumberTheory.Langlands.TeichMul

public import OAI.ArithmeticGeometry.Langlands.FF.B.WittMaps
public import OAI.NumberTheory.Langlands.TiltOfCp

/-!
# Closed annuli and loading raw (bounded Witt) series

Slope conventions here are reciprocal to FF.Region.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands OAI.NumberTheory.Langlands FF Witt Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle

abbrev Fiber (p : ℕ) [Fact p.Prime] := Tilt p (Cp p)
abbrev Raw (p : ℕ) [Fact p.Prime] := Bounded p (Fiber p)

/-- A closed annulus. Convention: d.lo and d.hi are *slopes*, i.e.
reciprocals of FF radii. -/
structure Deck where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  le : lo ≤ hi

namespace Deck
variable (d : Deck)

lemma pos' : 0 < d.hi := d.pos.trans_le d.le

def region : Region :=
  .Icc d.hi⁻¹ d.lo⁻¹ (inv_pos.mpr d.pos') ((inv_le_inv₀ d.pos' d.pos).mpr d.le)

instance : d.region.IsBounded := by unfold region; infer_instance

lemma free : ¬ d.region.plus := fun h => h

instance : Membership ℝ Deck := ⟨fun d x => d.lo ≤ x ∧ x ≤ d.hi⟩

lemma mem {x : ℝ} : x ∈ d ↔ d.lo ≤ x ∧ x ≤ d.hi := Iff.rfl

lemma good {x : ℝ} (h : x ∈ d) : 0 < x := d.pos.trans_le h.1

lemma left : d.lo ∈ d := ⟨le_rfl, d.le⟩
lemma right : d.hi ∈ d := ⟨d.le, le_rfl⟩

lemma reg {x} (h : x ∈ d) : x⁻¹ ∈ d.region :=
  ⟨(inv_le_inv₀ d.pos' (d.good h)).mpr h.2, (inv_le_inv₀ (d.good h) d.pos).mpr h.1⟩

lemma inv {x} (h : x ∈ d.region) : x⁻¹ ∈ d := by
  constructor
  · simpa using (inv_le_inv₀ (inv_pos.mpr d.pos) (d.region.pos h)).mpr h.2
  · simpa using (inv_le_inv₀ (d.region.pos h) (inv_pos.mpr d.pos')).mpr h.1

instance : Preorder Deck := Preorder.lift fun d => {x | x ∈ d}

lemma le_of {e} (l : e.lo ≤ d.lo) (u : d.hi ≤ e.hi) : d ≤ e :=
  fun _ h => ⟨l.trans h.1, h.2.trans u⟩

variable {d} in
lemma restrict {e} (h : e ≤ d) : e.region ≤ d.region :=
  Region.icc_le (d.reg (h e.right)) (d.reg (h e.left))

end Deck

variable (p : ℕ) [Fact p.Prime] [Theory]

abbrev Bath (d : Deck) := B p (Fiber p) d.region

omit [Theory] in
scoped instance algRaw : Algebra (AinfC p) (Raw p) :=
  (Bounded.of.comp Laurent.of).toAlgebra

variable [WittData] (d : Deck)

scoped instance algBath : Algebra (AinfC p) (Bath p d) :=
  (B.ofWitt ..).toAlgebra

variable {p}

def load : Raw p →ₐ[AinfC p] Bath p d where
  __ := (B.ofBounded _ _ d.free).toRingHom
  commutes' _ := B.ofBounded_of _

lemma load_eq (x : Raw p) : load d x = B.ofBounded p _ d.free x := rfl

variable (p) in
lemma dense_load : DenseRange (load d : Raw p →ₐ[_] _) := B.denseRange_ofBounded d.free

lemma norm_cast_le (a : AinfC p) : ‖algebraMap _ (Bath p d) a‖ ≤ 1 :=
  B.norm_ofWitt_le a

variable {d} {e f : Deck}

def pour (h : e ≤ d) : Bath p d →ₐ[AinfC p] Bath p e where
  __ := (B.res p _ (Deck.restrict h)).toRingHom
  commutes' _ := B.res_ofWitt _

lemma pour_eq (h : e ≤ d) (x : Bath p d) :
    pour h x = B.res p _ (Deck.restrict h) x := rfl

@[simp] lemma pour_load (h : e ≤ d) (x : Raw p) : pour h (load d x) = load e x :=
  B.res_ofBounded (hi:=d.free) _

lemma norm_pour (h : e ≤ d) (x : Bath p d) : ‖pour h x‖ ≤ ‖x‖ := B.norm_res_le _ _

@[simp] lemma pour_pour (h : e ≤ d) (g : f ≤ e) (x : Bath p d) :
    pour g (pour h x) = pour (g.trans h) x :=
  B.res_res _

lemma pour_inj (h : e ≤ d) : Function.Injective (pour (p:=p) h) :=
  B.res_injective (Deck.restrict h)

lemma continuous_pour (h : e ≤ d) : Continuous (pour (p:=p) h) := B.continuous_res

omit [Theory] [WittData] in
lemma prad_mul (p : ℕ) (x y : ℝ) : pRad p (x * y) = pRad p x ^ y := by
  unfold pRad
  rw [←neg_mul, Real.rpow_mul (Nat.cast_nonneg p)]

omit [Theory] [WittData] in
lemma prad_int (p : ℕ) (i : ℤ) : pRad p i = (p:ℝ) ^ (-i) := by
  unfold pRad
  rw [←Int.cast_neg, Real.rpow_intCast]

omit [Theory] [WittData] in
lemma norm_pi_int (i : ℤ) : ‖(p:ℚ_[p]) ^ i‖ = pRad p i := by
  rw [norm_zpow, Padic.norm_p, inv_zpow, prad_int, zpow_neg]

lemma gauss_load {s} (hs : s ∈ d) (x : Raw p) (v : ℝ) :
    B.gauss s⁻¹ (load d x) ≤ pRad p v ↔ ∀ j, ‖x.digit j‖ ≤ pRad p (s * (v - j)) := by
  rw [load_eq, B.gauss_ofBounded (d.reg hs)]
  have s0 := inv_pos.mpr (d.good hs)
  have k (j : ℤ) :
      Bounded.weight s⁻¹ x j ≤ pRad p v ↔ ‖x.digit j‖ ≤ pRad p (s * (v - j)) := by
    unfold Bounded.weight
    rw [←prad_int, ←Real.rpow_le_rpow_iff (norm_nonneg _) (pRad_nonneg ..) s0,
      ←prad_mul, mul_comm s, mul_assoc, mul_inv_cancel₀ (d.good hs).ne', mul_one]
    nth_rw 2 [←mul_le_mul_iff_right₀ (pRad_pos p (j:ℝ))]
    rw [←pRad_add, add_sub_cancel]
  exact ⟨fun h j => (k j).mp ((x.weight_le_gauss s0 j).trans h),
    fun h => Bounded.gauss_le fun j => (k j).mpr (h j)⟩

omit [WittData] in
lemma bath_norm (x : Bath p d) (v : ℝ) :
    ‖x‖ ≤ v ↔ ∀ s ∈ d, B.gauss s⁻¹ x ≤ v := by
  rw [B.norm_le_iff]
  exact ⟨fun h _ hs => h _ (d.reg hs), fun h s hs => by simpa using h _ (d.inv hs)⟩

def orb (p : ℕ) [Fact p.Prime] (i : ℤ) (q : ℚ) : Raw p :=
  (p:ℚ_[p]) ^ i • Bounded.teich p (Tilt.scale p q)

lemma gauss_orb {r} (h : r ∈ d.region) (i q) :
    B.gauss r (load d (orb p i q)) = pRad p (i + q * r) := by
  rw [load_eq, orb, map_smul, B.gauss_smul, B.ofBounded_teich,
    B.gauss_teich h _ (fun h => (d.free h).elim), Tilt.norm_scale, norm_pi_int,
    pRad_add, prad_mul]

omit [Theory] [WittData]

variable (p)

lemma orb_mul (i j q r) : orb p i q * orb p j r = orb p (i + j) (q + r) := by
  unfold orb
  rw [zpow_add₀, Tilt.scale_add, map_mul, smul_mul_assoc, mul_smul_comm, mul_smul]
  exact_mod_cast (Fact.out : p.Prime).ne_zero

@[simp] lemma orb_zero : orb p 0 0 = 1 := by simp [orb]

@[simp] lemma orb_cancel (i q) : orb p i q * orb p (-i) (-q) = 1 := by simp [orb_mul]

lemma digit_orb (i q j) : (orb p i q).digit j = if j = i then Tilt.scale p q else 0 := by
  unfold orb Bounded.digit
  rw [Bounded.toLaurent_smul, Bounded.toLaurent_teich, Algebra.smul_def]
  rw [Laurent.algebraMap_p_zpow, Laurent.pz, mul_comm, Laurent.digit_mul_zpow]
  simp [sub_eq_zero]

lemma digit_orb_zero_mul (q) (x : Raw p) (j) :
    (orb p 0 q * x).digit j = Tilt.scale p q * x.digit j := by
  simp [orb, Bounded.digit, Laurent.digit_teich_mul]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle
