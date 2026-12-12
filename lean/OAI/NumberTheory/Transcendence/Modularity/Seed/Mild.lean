module

public import OAI.NumberTheory.Transcendence.Modularity.Seed.Kernel
public import OAI.NumberTheory.Transcendence.Modularity.Galois.Art
import OAI.NumberTheory.Transcendence.Modularity.Galois.AbsIrr

/-!
# Tame linear algebra

First we consider Galois representations with an eigenvalue 1 for every
element of inertia. We see they aren't absolutely irreducible.
When the residual inertial determinant is trivial, they are tame.

The special case is parameterized by an inertia trace condition together
with the unramified parameter λ. We check it applies to every ramified
trace-2-inertial candidate; we track the reduction of the parameter.

Then we treat the complementary case of nonscalar-type inertia.
For a fixed regular model, equal inertia traces for a lift of the
residual representation force actual conjugacy on inertia. We give
a gauge-fixed form of this conjugacy statement with a total of
four parameters (including Frobenius).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity.Seed
open Arith Arith.Local Filter Topology
open Nat (Primes)

variable {p q : Primes}

open scoped Matrix
open IsLocalRing

variable {A : Type*} [CommRing A]

def Mild (s : GR (GQp q) A) : Prop :=
  ∀ g ∈ inertia q, s.tr g = 1 + (s.det g).val

lemma tr_step {G : Type*} [Group G] (s : GR G A) (x y : G) :
    s.tr (x*(x*y)) = s.tr x * s.tr (x*y) - (s.det x).val * s.tr y := by
  rw [← mul_assoc, GR.tr, map_mul, map_mul, Units.val_mul, Units.val_mul, ← sq, char_two]
  simp [GR.tr, sub_mul, GR.det_apply]

lemma Mild.tr_invariant [IsDomain A] {s : GR (GQp q) A} (h : Mild s)
    {g : GQp q} (hg : g ∈ inertia q) (hd : s.det g = 1) (x : GQp q) :
    s.tr (x * g) = s.tr x := by
  have t : s.tr g = 2 := by rw [h _ hg, hd, Units.val_one, one_add_one_eq_two]
  have hc : s.tr ((x*g)⁻¹ * (g*x)) = 2 := by
    rw [h]
    · simp [one_add_one_eq_two, hd]
    · rw [mul_inv_rev, mul_assoc, ← mul_assoc x⁻¹]
      exact mul_mem (inv_mem hg) (Subgroup.Normal.conj_mem' inferInstance _ hg _)
  have e := tr_step s (x*g) ((x*g)⁻¹ * (g*x))
  rw [mul_inv_cancel_left, hc, map_mul, hd, mul_one, s.tr_mul g x] at e
  rw [mul_assoc, s.tr_mul, mul_assoc, mul_assoc, tr_step s g, s.tr_mul g (x*x),
      mul_assoc x x g, tr_step, ← sq x, tr_sq, hd, t, Units.val_one] at e
  rw [← sub_eq_zero, ← sq_eq_zero_iff]
  linear_combination -e

lemma Mild.not_absIrr [IsDomain A] {s : GR (GQp q) A} (h : Mild s) :
    ¬s.AbsIrr := by
  intro hi
  have co (g g') : s (g*g') = s (g'*g) := by
    refine hi.eq (fun x ↦ ?_)
    simpa only [mul_assoc, mul_inv_cancel_left] using h.tr_invariant
      (g := (g'*g)⁻¹ * (g*g'))
      (absDegree_eq_one.mp (by rw [map_mul, map_inv, map_mul, map_mul, inv_mul_eq_one, mul_comm]))
      (by rw [map_mul, map_inv, map_mul, map_mul, inv_mul_eq_one, mul_comm]) (x * (g'*g))
  have zero (m : M₂ A) : m 0 1 = 0 := by
    induction m using hi.induction with
    | zero => rfl
    | add => simp_all only [Matrix.add_apply, add_zero]
    | smul => simp_all only [Matrix.smul_apply, smul_zero]
    | rep g =>
      obtain ⟨a,ha⟩ := hi.schur (s g).val (fun g' ↦ by
        rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, co])
      rw [← ha]
      simp
  simpa using zero (Matrix.single 0 1 1)

lemma det_minus (x : M₂ A) (h : Matrix.trace x = 1 + Matrix.det x) :
    Matrix.det (x - 1) = 0 := by
  simpa [h] using det_shift x 1

lemma eq_sum_of_det_minus (x : M₂ A) (h : Matrix.det (x - 1) = 0) :
    Matrix.trace x = 1 + Matrix.det x := by
  have e := det_shift x 1
  rw [one_smul, h] at e
  linear_combination e

lemma unipotent_pow (x : M₂ A) (ht : Matrix.trace x = 1 + Matrix.det x)
    (hd : Matrix.det x = 1) (n : ℕ) :
    x ^ n = 1 + (n : A) • (x - 1) := by
  have ha : (x - 1) * x = x - 1 := by
    rw [sub_mul, ← sq, char_two, ht, hd, add_smul, one_smul, one_smul, one_mul]; abel
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, add_mul, one_mul, smul_mul_assoc, ha,
      Nat.cast_succ, add_smul, one_smul]
    abel

lemma residual_wild_one (ne : q ≠ p) {s : GR (GQp q) (kBar p)} (hc : Continuous s)
    {g : GQp q} (hg : g ∈ wild q) (ht : s.tr g = 1 + (s.det g).val) (hd : s.det g = 1) :
    s g = 1 := by
  have htend := (hc.tendsto _).comp (tendsto_wild_pow hg)
  rw [map_one, nhds_discrete, tendsto_pure] at htend
  obtain ⟨n,hn⟩ := htend.exists
  have nz : (q.val : kBar p) ≠ 0 :=
    (CharP.cast_eq_zero_iff _ p _).not.mpr
      ((Nat.prime_dvd_prime_iff_eq p.2 q.2).not.mpr (fun e ↦ ne (Subtype.ext e.symm)))
  have e := congrArg Units.val hn
  rw [Function.comp_apply, map_pow, Units.val_pow_eq_pow_val,
    unipotent_pow (s g).val ht (congrArg Units.val hd),
    Units.val_one, add_eq_left, smul_eq_zero, Nat.cast_pow] at e
  exact Units.ext (sub_eq_zero.mp (e.resolve_left (pow_ne_zero _ nz)))

structure Tame (s : GR (GQp q) A) : Prop where
  wild : ∀ g ∈ wild q, s g = 1

lemma Tame.of_unram {s : GR (GQp q) A} (h : s.Unram) : Tame s :=
  ⟨fun _ hg ↦ h _ (wild_le_inertia hg)⟩

lemma Tame.map {s : GR (GQp q) A} (h : Tame s)
    {B : Type*} [CommRing B] (f : A →+* B) : Tame (s.map f) :=
  ⟨fun g hg ↦ by rw [GR.map_apply, h.wild g hg, map_one]⟩

lemma Mild.tame {s : GR (GQp q) (OBar p)} (h : Mild s)
    (ne : q ≠ p) (hc : Continuous s)
    (hd : ∀ g ∈ inertia q, s.reduceBar.det g = 1) : Tame s where
  wild g hg := wild_kernel_bar ne hc hg (residual_wild_one ne
    (GR.continuous_reduceBar hc) hg (by
      rw [GR.reduceBar, GR.tr_map, h _ (wild_le_inertia hg), GR.det_map, map_add, map_one]; rfl)
    (hd _ (wild_le_inertia hg)))

lemma Tame.unram {s : GR (GQp q) A} [TopologicalSpace A] [T2Space A]
    (h : Tame s) (hc : Continuous s) (ht : s (tau q) = 1) : s.Unram := by
  intro g hg
  obtain ⟨y,hy,hw⟩ := tau_wild hg
  have e := h.wild _ hw
  rw [map_div, div_eq_one] at e
  rw [e]
  exact closure_minimal (by rintro _ ⟨n,rfl⟩; simp [ht]) (isClosed_eq hc continuous_const) hy

def phi (s : GR (GQp q) A) : M₂ A := (s (Frob q)).val

def N (s : GR (GQp q) A) : M₂ A := (s (tau q)).val - 1

section

variable {s : GR (GQp q) A}

lemma phi_map {B : Type*} [CommRing B] (s : GR (GQp q) A) (f : A →+* B) :
    phi (s.map f) = f.mapMatrix (phi s) := rfl

lemma N_map {B : Type*} [CommRing B] (s : GR (GQp q) A) (f : A →+* B) :
    N (s.map f) = f.mapMatrix (N s) := by
  rw [N, N, map_sub, map_one]; rfl

lemma Tame.N_ne_zero [TopologicalSpace A] [T2Space A]
    (h : Tame s) (hc : Continuous s) (hr : ¬s.Unram) : N s ≠ 0 :=
  fun he ↦ hr (h.unram hc (Units.ext (sub_eq_zero.mp he)))

lemma Mild.N_det (h : Mild s) : Matrix.det (N s) = 0 :=
  det_minus _ (h _ (tau_mem q))

lemma Mild.N_trace (h : Mild s) : Matrix.trace (N s) = (s.det (tau q)).val - 1 := by
  rw [N, Matrix.trace_sub, ← GR.tr, h _ (tau_mem q)]
  simp
  ring

lemma Tame.frob {g : GQp q} (h : Tame s) (hg : g ∈ inertia q) :
    s (g ^ q.val) = s (Frob q * g * (Frob q)⁻¹) := by
  have e := h.wild _ ((isGeoFrob_Frob q).inv_conj_wild g hg)
  rw [inv_inv, map_div, div_eq_one] at e
  exact e.symm

lemma Tame.frob_mat {g : GQp q} (h : Tame s) (hg : g ∈ inertia q) :
    phi s * (s g).val = (s g).val ^ q.val * phi s := by
  rw [phi, ← Units.val_pow_eq_pow_val, ← map_pow, h.frob hg, map_mul, map_mul, map_inv,
    Units.val_mul, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]

lemma Mild.phi_commute [IsDomain A] (h : Mild s) (ht : Tame s) (hne : s.det (tau q) ≠ 1) :
    phi s * N s = N s * phi s := by
  let x := (s (tau q)).val
  have pow (n : ℕ) : ∃ a : A, x ^ n = 1 + a • N s := by
    have e : x = 1 + N s := by simp [x, N]
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨a,ha⟩ := ih
      refine ⟨a + (1 + a * Matrix.trace (N s)), ?_⟩
      rw [pow_succ, ha, e, mul_add, mul_one, add_mul, one_mul, smul_mul_assoc, ← sq, char_two,
        h.N_det, zero_smul, sub_zero, smul_smul, add_smul, add_smul, one_smul, add_assoc]
  obtain ⟨a,ha⟩ := pow q.val
  have hm : Matrix.trace (x ^ q.val - 1) = Matrix.trace (N s) := by
    rw [Matrix.trace_sub, ← Units.val_pow_eq_pow_val, ← map_pow, ht.frob (tau_mem q),
      ← GR.tr, GR.tr_conj, N, Matrix.trace_sub]
    rfl
  rw [ha, add_sub_cancel_left, Matrix.trace_smul, h.N_trace, smul_eq_mul] at hm
  have ae : a = 1 := mul_right_cancel₀ (sub_ne_zero.mpr (mt Units.ext hne))
    (hm.trans (one_mul _).symm)
  rw [ae, one_smul, N, add_sub_cancel] at ha
  rw [N, mul_sub, ht.frob_mat (tau_mem q), ha, sub_mul, one_mul, mul_one]

end

/-- Unipotent inertia. -/
structure Uni (s : GR (GQp q) A) : Prop where
  trace (g) : g ∈ inertia q → s.tr g = 2
  det (g) : g ∈ inertia q → s.det g = 1

/-- Steinberg-shaped traces with a choice of unramified parameter. -/
structure Special (s : GR (GQp q) A) (a : A) : Prop extends Uni s where
  trace_phi : s.tr (Frob q) = (q.val + 1) * a
  det_phi : (s.det (Frob q)).val = q.val * a ^ 2

namespace Uni

variable {s : GR (GQp q) A}

lemma map {B : Type*} [CommRing B] (h : Uni s) (f : A →+* B) :
    Uni (s.map f) where
  trace g hg := by rw [GR.tr_map, h.trace g hg, map_ofNat]
  det g hg := by rw [GR.det_map, h.det g hg, map_one]

lemma mild (h : Uni s) : Mild s := fun g hg ↦ by
  rw [h.trace g hg, h.det g hg, Units.val_one, one_add_one_eq_two]

lemma tame {s : GR (GQp q) (OBar p)} (h : Uni s)
    (ne : q ≠ p) (hc : Continuous s) : Tame s :=
  h.mild.tame ne hc (h.map _).det

lemma N_trace (h : Uni s) : Matrix.trace (N s) = 0 := by
  rw [h.mild.N_trace, h.det _ (tau_mem q), Units.val_one, sub_self]

lemma trace_N_mul [IsDomain A] (h : Uni s) (g : GQp q) :
    Matrix.trace (N s * (s g).val) = 0 := by
  rw [Matrix.trace_mul_comm, N, mul_sub, mul_one, Matrix.trace_sub, ← Units.val_mul, ← map_mul,
    ← GR.tr, h.mild.tr_invariant (tau_mem q) (h.det _ (tau_mem q)), ← GR.tr, sub_self]

lemma phi_mul_N (h : Uni s) (ht : Tame s) :
    phi s * N s = (q.val : A) • (N s * phi s) := by
  rw [N, mul_sub, ht.frob_mat (tau_mem q),
    unipotent_pow _ (h.mild _ (tau_mem q)) (congrArg Units.val (h.det _ (tau_mem q))),
    add_mul, one_mul, smul_mul_assoc, mul_one, add_sub_cancel_left]

lemma N_mul_phi [IsDomain A] (h : Uni s) (ht : Tame s) :
    (q.val + 1 : A) • (N s * phi s) = s.tr (Frob q) • N s := by
  rw [add_smul, ← h.phi_mul_N ht, one_smul, add_comm, polar_two, h.N_trace, phi,
    h.trace_N_mul, zero_mul, sub_self, zero_smul, zero_smul, zero_add, add_zero, GR.tr]

lemma exists_special [IsDomain A] (h : Uni s) (ht : Tame s)
    (hd : (s.det (Frob q)).val = q.val) (hn : N s ≠ 0) :
    ∃ a : ℤ, a ^ 2 = 1 ∧ Special s (a : A) := by
  let d := (q.val + 1 : A)
  let t := s.tr (Frob q)
  let B := d • phi s - t • 1
  have hm : N s * B = 0 := by
    rw [show B = _ - _ from rfl, mul_sub, mul_smul_comm, mul_smul_comm,
      mul_one, h.N_mul_phi ht, sub_self]
  have hz : Matrix.det B • N s = 0 := by
    rw [← mul_one (N s), ← mul_smul_comm, ← Matrix.mul_adjugate, ← mul_assoc, hm, zero_mul]
  have he := (smul_eq_zero.mp hz).resolve_right hn
  rw [det_shift, Matrix.det_smul, Matrix.trace_smul, Fintype.card_fin, phi,
    ← GR.det_apply, hd, ← GR.tr, smul_eq_mul] at he
  have hne : (q.val : A) ≠ 0 := hd ▸ Units.ne_zero _
  have eq : t ^ 2 = d ^ 2 := by
    apply mul_left_cancel₀ hne
    unfold d t at *
    linear_combination -he
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ eq with e|e
  · exact ⟨1, one_pow _, h, by simpa [t,d] using e, by simp [hd]⟩
  · exact ⟨-1, neg_one_sq, h, by simpa [t,d] using e, by simp [hd]⟩

end Uni

namespace Special

variable {s : GR (GQp q) A} {a : A}

lemma map {B : Type*} [CommRing B] (h : Special s a) (f : A →+* B) :
    Special (s.map f) (f a) where
  toUni := h.toUni.map f
  trace_phi := by simp [h.trace_phi]
  det_phi := by simp [h.det_phi]

lemma isUnit (h : Special s a) : IsUnit a := by
  have u : IsUnit ((q.val : A) * (a * a)) := by rw [← sq, ← h.det_phi]; exact Units.isUnit _
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right u)

lemma N_mul [IsDomain A] [CharZero A] (h : Special s a) (ht : Tame s) :
    N s * phi s = a • N s := by
  have hd : (q.val + 1 : A) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q.val
  apply smul_right_injective _ hd
  dsimp only
  rw [h.toUni.N_mul_phi ht, h.trace_phi, smul_smul]

lemma map_N_mul {B : Type*} [CommRing B] [IsDomain A] [CharZero A]
    (h : Special s a) (ht : Tame s) (f : A →+* B) :
    N (s.map f) * phi (s.map f) = f a • N (s.map f) := by
  rw [N_map, phi_map, ← map_mul, h.N_mul ht]
  exact Matrix.ext (fun i j ↦ map_mul f _ _)

lemma residue_eq {s s' : GR (GQp q) (OBar p)} {a a' : OBar p}
    (ne : q ≠ p) (h : Special s a) (h' : Special s' a')
    (hc : Continuous s) (hc' : Continuous s')
    (he : s.reduceBar = s'.reduceBar) (hr : ¬s.reduceBar.Unram) :
    residue _ a = residue _ a' := by
  have ht := h.toUni.tame ne hc
  have hm : residue _ a • N s.reduceBar = residue _ a' • N s.reduceBar :=
    calc
      _ = N s.reduceBar * phi s.reduceBar := (h.map_N_mul ht (residue _)).symm
      _ = _ := by rw [he]; exact h'.map_N_mul (h'.toUni.tame ne hc') (residue _)
  exact smul_left_injective _ ((ht.map _).N_ne_zero (GR.continuous_reduceBar hc) hr) hm

end Special

/-! ### Complementary case: strict matching of inertia -/

lemma absIrr_of_unit_comm {G : Type*} [Monoid G] (s : GR G A)
    (g h : G) (hc : IsUnit ((s (g*h)).val - (s (h*g)).val)) : s.AbsIrr := by
  let V := Submodule.span A (Set.range (fun k ↦ (s k).val))
  have hv k : (s k).val ∈ V := Submodule.subset_span ⟨k,rfl⟩
  have right X (hX : X ∈ V) : X * (s h).val ∈ V := by
    induction hX using Submodule.span_induction with
    | mem _ e =>
      obtain ⟨k,rfl⟩ := e
      rw [← Units.val_mul, ← map_mul]
      exact hv _
    | zero => rw [zero_mul]; exact V.zero_mem
    | add _ _ _ _ a b => rw [add_mul]; exact V.add_mem a b
    | smul _ _ _ a => rw [smul_mul_assoc]; exact V.smul_mem _ a
  have mem (X : M₂ A) :
      X * (s g).val + (s g).val * X - (s g).val.trace • X ∈ V := by
    rw [polar_two, add_sub_right_comm, add_sub_cancel_right]
    exact V.add_mem (V.smul_mem _ (hv _)) (V.smul_mem _ (by simpa using hv 1))
  have key (X : M₂ A) : X * ((s (g*h)).val - (s (h*g)).val) ∈ V := by
    have := V.sub_mem (right _ (mem X)) (mem (X * (s h).val))
    simp only [sub_mul, add_mul, smul_mul_assoc, mul_assoc, sub_sub_sub_cancel_right,
      add_sub_add_right_eq_sub] at this
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, mul_sub]
    exact this
  refine top_unique fun X _ ↦ ?_
  obtain ⟨u,hu⟩ := hc
  have := key (X * u⁻¹.val)
  rwa [← hu, mul_assoc, Units.inv_mul, mul_one] at this

abbrev inert (s : GR (GQp q) A) : GR (inertia q) A :=
  s.comp (inertia q).subtype

lemma inert_commute_of_not_absIrr {s : GR (GQp q) (OBar p)}
    (ne : q ≠ p) (hc : Continuous s) (hn : ¬(inert s).AbsIrr)
    {g h} (hg : g ∈ inertia q) (hh : h ∈ inertia q) : Commute (s g) (s h) := by
  let r := s.reduceBar
  let c := g*h / (h*g)
  have hv : ¬IsUnit ((r c).val - 1) := by
    intro hu
    apply hn
    rw [← GR.absIrr_map (inert s) (residue _)]
    refine absIrr_of_unit_comm _ ⟨g,hg⟩ ⟨h,hh⟩ ?_
    change IsUnit ((r (g*h)).val - (r (h*g)).val)
    have := hu.mul (r (h*g)).isUnit
    rwa [sub_mul, one_mul, ← Units.val_mul, ← map_mul, div_mul_cancel] at this
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hv
  have re : r c = 1 :=
    residual_wild_one ne (GR.continuous_reduceBar hc) (inertia_comm_wild hg hh)
      (eq_sum_of_det_minus _ hv) (by
        unfold c; rw [map_div, map_mul, map_mul, div_eq_one]; exact mul_comm ..)
  exact inertia_commute_red_bar ne hc hg hh (by
    unfold c at re
    rwa [map_div, div_eq_one, map_mul, map_mul] at re)

lemma exists_pairing_one [IsLocalRing A] (x : M₂ A)
    (hne : (residue A).mapMatrix x ≠ residue A (x 0 0) • 1) :
    ∃ y : M₂ A, Matrix.trace y = 0 ∧ Matrix.trace (y*x) = 1 := by
  suffices ∃ y, Matrix.trace y = 0 ∧ IsUnit (Matrix.trace (y*x)) by
    obtain ⟨y,t,u⟩ := this
    exact ⟨u.unit⁻¹.val • y, by simp [t], by
      rw [smul_mul_assoc, Matrix.trace_smul]
      exact u.unit.inv_mul⟩
  by_contra! hn
  have zero y (t : Matrix.trace y = 0) : residue A (Matrix.trace (y*x)) = 0 := by
    exact (not_ne_iff.mp (fun h ↦ hn y t (IsUnit.of_map (residue A) _
      (isUnit_iff_ne_zero.mpr h))))
  apply hne
  ext i j
  by_cases h : i = j
  · subst j
    have := zero (Matrix.single i i 1 - Matrix.single 0 0 1) (by simp)
    simpa [sub_mul, Matrix.trace_single_mul, sub_eq_zero] using this
  · simpa [Matrix.trace_single_mul, Matrix.one_apply, h] using
      zero (Matrix.single j i 1) (by simp [Ne.symm h])

structure Regular (s : GR (GQp q) (OBar p)) : Prop where
  ne : q ≠ p
  continuous : Continuous s
  exists_regular : ∃ g ∈ inertia q,
    s.tr g ^ 2 ≠ 4 * (s.det g).val ∧
    ∃ y, Matrix.trace y = 0 ∧ Matrix.trace (y * (s g).val) = 1

lemma Base.up_regular {s : GR (GQp q) ℤ_[p]} (hs : Base s) (hne : ¬Light s) :
    Regular (up s) where
  ne := hs.ne
  continuous := GR.continuous_map hs.continuous (continuous_algebraMap ..)
  exists_regular := by
    unfold Light at hne
    push Not at hne
    obtain ⟨g,hg,h⟩ := hne
    refine ⟨g,hg,?_,exists_pairing_one _ ?_⟩
    · rw [GR.tr_map, GR.det_map, hs.det _ hg, map_one, Units.val_one, mul_one, ← map_pow]
      exact fun e ↦ h (FaithfulSMul.algebraMap_injective _ (OBar p) (by rw [e, map_ofNat]))
    · change ((up s).reduceBar g).val ≠ ((up s).reduceBar g 0 0) • 1
      rw [up_red]
      intro e
      refine hs.regular hg h (red s g 0 0) (Matrix.ext fun i j ↦
        (algebraMap _ (kBar p)).injective ?_)
      simpa [Matrix.one_apply, apply_ite (algebraMap _ (kBar p))] using
        congrArg (fun m ↦ m i j) e

/-- Integral projection device for regular conjugacy. -/
def pair (y x z : M₂ A) : M₂ A :=
  y * z + z * x - Matrix.trace x • z

lemma pair_self {x z : M₂ A} (ht : Matrix.trace z = 0) (hp : Matrix.trace (z*x) = 1) :
    pair x x z = 1 := by rw [pair, add_comm, polar_two, ht, hp]; simp

lemma pair_intertwines (y x z : M₂ A) (ht : Matrix.trace y = Matrix.trace x)
    (hd : Matrix.det y = Matrix.det x) :
    pair y x z * x = y * pair y x z := by
  rw [pair, sub_mul, add_mul, mul_sub, mul_add, mul_assoc z, ← sq x, ← mul_assoc y y, ← sq y,
    char_two, char_two, ht, hd, mul_sub, sub_mul]
  simp only [mul_smul_comm, smul_mul_assoc, one_mul, mul_one, mul_assoc]
  abel

lemma pair_commutes (x z w : M₂ A) (h : w * x = x * w) :
    pair x x z * w = w * pair x x z := by
  rw [pair, polar_two, add_assoc, add_sub_cancel_left]
  simp [add_mul, mul_add, h]

lemma pair_extend (x z w : M₂ A) (h : w * x = x * w) :
    pair x x (z*w) = pair x x z * w := by
  rw [pair, pair, mul_assoc, h, sub_mul, add_mul, smul_mul_assoc, mul_assoc, mul_assoc]

lemma zero_of_pair [IsDomain A] [CharZero A] (x z y : M₂ A)
    (hd : Matrix.trace x ^ 2 ≠ 4 * Matrix.det x)
    (hp : pair x x z = 1)
    (hc : y*x = x*y) (ht : Matrix.trace y = 0) (ht' : Matrix.trace (x*y) = 0) :
    y = 0 := by
  have h : Matrix.trace (pair x x (z*y) * y) = 0 := by
    rw [pair, polar_two, add_assoc, add_sub_cancel_left]
    simp [add_mul, ht, ht']
  rw [pair_extend _ _ _ hc, hp, one_mul, ← sq, char_two, ht] at h
  have d : Matrix.det y = 0 := by simpa using h
  exact eq_zero_of_commute x y hd ht d hc

section
open Matrix (GeneralLinearGroup)

abbrev GLres (p : Primes) :=
  GeneralLinearGroup.map (n := Fin 2) (residue (OBar p))

lemma unit_res [IsLocalRing A] {m : M₂ A}
    (h : (residue A).mapMatrix m = 1) : IsUnit m := by
  rw [Matrix.isUnit_iff_isUnit_det, ← isUnit_map_iff (residue A),
    RingHom.map_det, h, Matrix.det_one]
  exact isUnit_one

lemma inert_det [IsDomain A] [CharZero A] {s t : GR (GQp q) A}
    (h : ∀ g ∈ inertia q, t.tr g = s.tr g) {g} (hg : g ∈ inertia q) :
    t.det g = s.det g := by
  have h' := h _ (pow_mem hg 2)
  rw [tr_sq, tr_sq, h g hg, sub_right_inj] at h'
  exact Units.ext (mul_left_cancel₀ two_ne_zero h')

variable {s t : GR (GQp q) (OBar p)}

lemma Regular.align (hs : Regular s) (ht : Continuous t)
    (he : t.reduceBar = s.reduceBar) (h : ∀ g ∈ inertia q, t.tr g = s.tr g) :
    ∃ C, GLres p C = 1 ∧ ∀ g ∈ inertia q, C * s g = t g * C := by
  by_cases hi : (inert s).AbsIrr
  · have ht' : (inert s).tr = (inert t).tr := funext fun g ↦ (h _ g.prop).symm
    obtain ⟨C,hC,hr⟩ := hi.exists_strict ht' (residue _) (congrArg inert he.symm)
    refine ⟨C,hr,fun g hg ↦ ?_⟩
    have e := DFunLike.congr_fun hC ⟨g,hg⟩
    rw [GR.change_apply, mul_inv_eq_iff_eq_mul] at e
    exact e
  obtain ⟨k,hk,hd,z,hz,hp⟩ := hs.exists_regular
  let x := (s k).val
  let y := (t k).val
  have key : pair x x z = 1 := pair_self hz hp
  have hr : (residue _).mapMatrix (pair y x z) = 1 := by
    have : (residue _).mapMatrix y = (residue _).mapMatrix x :=
      congrArg Units.val (DFunLike.congr_fun he k)
    rw [← map_one ((residue (OBar p)).mapMatrix), ← key,
      pair, pair, map_sub, map_sub, map_add, map_add, map_mul, map_mul _ x, this]
  let C := (unit_res hr).unit
  let r := t.change C⁻¹
  have rk : r k = s k := by
    rw [GR.change_apply, inv_inv, mul_assoc, inv_mul_eq_iff_eq_mul]
    exact Units.ext (pair_intertwines y x z (h k hk)
      (congrArg Units.val (inert_det h hk))).symm
  refine ⟨C,Units.ext hr,fun g hg ↦ ?_⟩
  have comm := inert_commute_of_not_absIrr hs.ne hs.continuous hi hg hk
  have commT : Commute (t g) (t k) :=
    inertia_commute_red_bar hs.ne ht hg hk (by rw [he]; exact comm.map (GLres p))
  have commR : Commute (r g) (s k) := by
    rw [← rk]; exact commT.map (MulAut.conj C⁻¹)
  suffices r g = s g by
    rw [GR.change_apply, inv_inv, mul_assoc, inv_mul_eq_iff_eq_mul] at this
    exact this.symm
  refine Units.ext (sub_eq_zero.mp (zero_of_pair x z _ hd key ?_ ?_ ?_))
  · rw [sub_mul, mul_sub]
    exact congrArg₂ _ (congrArg Units.val commR.eq) (congrArg Units.val comm.eq)
  · rw [Matrix.trace_sub, ← GR.tr, GR.tr_change, ← GR.tr, h _ hg, sub_self]
  · have eq : r.tr (k*g) = s.tr (k*g) := by rw [GR.tr_change, h _ (mul_mem hk hg)]
    rw [GR.tr, GR.tr, map_mul, map_mul, rk] at eq
    rw [mul_sub, Matrix.trace_sub]
    exact sub_eq_zero.mpr eq

/-- Right-centralizer-linear projector to the inertia centralizer. -/
structure Gauge (s : GR (GQp q) A) (P : M₂ A →ₗ[A] M₂ A) : Prop where
  one : P 1 = 1
  comm (x) (g) : g ∈ inertia q → P x * (s g).val = (s g).val * P x
  right (x y) : (∀ g ∈ inertia q, y * (s g).val = (s g).val * y) → P (x*y) = P x * y

lemma gauge_of_absIrr {s : GR (GQp q) A} (h : (inert s).AbsIrr) : ∃ P, Gauge s P := by
  let P : M₂ A →ₗ[A] M₂ A :=
    { toFun := fun x ↦ x 0 0 • 1
      map_add' := by intros; simp [add_smul]
      map_smul' := by intros; simp [smul_smul] }
  refine ⟨P, ?_, ?_, ?_⟩
  · simp [P]
  · intro x g _
    simp [P]
  · intro x y hc
    obtain ⟨a,ha⟩ := h.schur y (fun g ↦ hc _ g.prop)
    rw [show y = a • 1 from ha.symm.trans (Algebra.algebraMap_eq_smul_one _),
      mul_smul_comm, mul_one, map_smul, mul_smul_comm, mul_one]

lemma Regular.exists_gauge (h : Regular s) : ∃ P, Gauge s P := by
  by_cases hi : (inert s).AbsIrr
  · exact gauge_of_absIrr hi
  obtain ⟨k,hk,-,z,hz,hp⟩ := h.exists_regular
  let x := (s k).val
  let P : M₂ (OBar p) →ₗ[OBar p] M₂ (OBar p) :=
    { toFun := fun m ↦ pair x x (z*m)
      map_add' := by intros; simp only [pair, mul_add, add_mul, smul_add]; abel
      map_smul' := by
        intro a m
        simp only [pair, RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_sub, smul_add]
        rw [smul_comm (Matrix.trace x)] }
  refine ⟨P, ?_, ?_, ?_⟩
  · change pair x x (z*1) = _
    rw [mul_one, pair_self hz hp]
  · exact fun m g hg ↦ pair_commutes x _ _ (congrArg Units.val
      (inert_commute_of_not_absIrr h.ne h.continuous hi hg hk).eq)
  · intro m y hc
    change pair x x (z * (m*y)) = _
    rw [← mul_assoc]
    exact pair_extend _ _ _ (hc _ hk)

lemma lin_eq_sum (P : M₂ A →ₗ[A] M₂ A) (x) :
    P x = ∑ i, ∑ j, x i j • P (Matrix.single i j 1) := by
  simp_rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one, ← map_sum]
  exact congrArg P (Matrix.matrix_eq_sum_single x)

lemma lin_congr (P : M₂ A →ₗ[A] M₂ A) {B : Type*} [CommRing B] (f : A →+* B) {x y}
    (h : f.mapMatrix x = f.mapMatrix y) :
    f.mapMatrix (P x) = f.mapMatrix (P y) := by
  have he (i j) : f (x i j) = f (y i j) := congrArg (fun z ↦ z i j) h
  rw [lin_eq_sum P x, lin_eq_sum P y]
  ext i j
  simp [he]

lemma gauge_align (hs : Regular s) {P} (hP : Gauge s P) (ht : Continuous t)
    (he : t.reduceBar = s.reduceBar) (h : ∀ g ∈ inertia q, t.tr g = s.tr g) :
    ∃ C, GLres p C = 1 ∧ P C.val = 1 ∧ ∀ g ∈ inertia q, C * s g = t g * C := by
  obtain ⟨D,hD,hk⟩ := hs.align ht he h
  have e : (residue _).mapMatrix (P D.val) = 1 :=
    (lin_congr P (residue _) (y := 1) (by rw [map_one]; exact congrArg Units.val hD)).trans
      (by rw [hP.one, map_one])
  let E := (unit_res e).unit
  have hE : GLres p E = 1 := Units.ext e

  have comm g (hg : g ∈ inertia q) : Commute E⁻¹ (s g) :=
    Commute.inv_left (Units.ext (hP.comm _ g hg))
  refine ⟨D * E⁻¹, by rw [map_mul, map_inv, hE, hD, inv_one, one_mul], ?_, fun g hg ↦ ?_⟩
  · rw [Units.val_mul, hP.right _ _ (fun g hg ↦ congrArg Units.val (comm g hg).eq)]
    exact E.mul_inv
  · rw [mul_assoc, (comm g hg).eq, ← mul_assoc, hk g hg, mul_assoc]

/-- The conjugator and the Frobenius correction can be encoded in
complementary parts of a single small matrix. -/
lemma gauge_chart (hs : Regular s) {P} (hP : Gauge s P) (ht : Continuous t)
    (he : t.reduceBar = s.reduceBar) (h : ∀ g ∈ inertia q, t.tr g = s.tr g) :
    ∃ (m : M₂ (OBar p)) (C Z : GL (Fin 2) (OBar p)),
      (residue _).mapMatrix m = 0 ∧
      C.val = 1 + m - P m ∧ Z.val = 1 + P m ∧
      t (Frob q) = C * (s (Frob q) * Z) * C⁻¹ ∧
      ∀ g ∈ inertia q, t g = C * s g * C⁻¹ := by
  obtain ⟨C,eC,pC,hC⟩ := gauge_align hs hP ht he h
  let f := Frob q
  let Z := (C * s f)⁻¹ * (t f * C)
  have cZ g (hg : g ∈ inertia q) : Z * s g = s g * Z := by
    have k := hC _ (Subgroup.Normal.conj_mem inferInstance _ hg f)
    simp only [map_mul, map_inv] at k
    dsimp only [Z]
    rw [mul_assoc, mul_assoc, hC _ hg, inv_mul_eq_iff_eq_mul]
    calc
      _ = (t f * t g * (t f)⁻¹) * (C * C⁻¹) * (t f * C) := by group
      _ = _ := by rw [← mul_assoc _ C C⁻¹, ← k]; group
  have pZ : P Z.val = Z.val := by
    rw [← one_mul Z.val, hP.right _ _ (fun g hg ↦ congrArg Units.val (cZ g hg)), hP.one]
  have eZ : GLres p Z = 1 := by
    have eq : GLres p (t f) = GLres p (s f) := DFunLike.congr_fun he f
    simp [Z,eC,eq]
  let m := (C.val - 1) + (Z.val - 1)
  have e : P m = Z.val - 1 := by simp [m,hP.one,pC,pZ]
  refine ⟨m,C,Z,?_, ?_, by rw [e, add_sub_cancel], ?_, fun g hg ↦
    by rw [hC g hg, mul_inv_cancel_right]⟩
  · have a : (residue _).mapMatrix C.val = 1 := congrArg Units.val eC
    have b : (residue _).mapMatrix Z.val = 1 := congrArg Units.val eZ
    rw [show m = _ + _ from rfl, map_add, map_sub, map_sub, a, b, map_one, sub_self, zero_add]
  · rw [e]; unfold m; abel
  · change t f = _
    dsimp only [Z,f]; group

end

end OAI.NumberTheory.Transcendence.Modularity.Seed
