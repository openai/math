module

public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Gauge
public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Whole
public import Mathlib.Topology.Algebra.Group.Units
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# A rational basis adapted to all local lattices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Period

open Matrix

variable {p : ℕ} [Fact p.Prime]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def std (ι : Type) [Fintype ι] [DecidableEq ι] : Period ι where
  real := 1
  fin _ _ := 1
  restricted := Filter.Eventually.of_forall (fun _ _ ↦ rfl)

@[simp] lemma real_std : (std ι).real = 1 := rfl

@[simp] lemma fin_std : (std ι).fin p = 1 := rfl

namespace Hasse

private def away (p : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] : Subgroup (GL ι ℚ) where
  carrier := {d | (std ι).Away (std ι) p d}
  one_mem' := Away.refl _
  mul_mem' := Away.mul
  inv_mem' := Away.symm

private def closed (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] :
    Subgroup (GL ι ℚ_[p]) :=
  ((away p ι).map (castQ ℚ_[p])).topologicalClosure

private lemma cast_mem {d : GL ι ℚ}
    (h : ∀ q [Fact q.Prime], q ≠ p → lat (castQ ℚ_[q] d) = lat 1) :
    castQ ℚ_[p] d ∈ closed p ι :=
  subset_closure (s := ((away p ι).map (castQ ℚ_[p]) : Set (GL ι ℚ_[p])))
    ⟨d, (show (std ι).Away (std ι) p d from fun q _ hq ↦ by simpa using h q hq), rfl⟩

private def power (p : ℕ) [Fact p.Prime] (k : ℤ) : ℚˣ :=
  Units.mk0 (p : ℚ) (by exact_mod_cast (Fact.out : p.Prime).ne_zero) ^ k

private lemma power_norm_away {q : ℕ} [Fact q.Prime] (hq : q ≠ p) (k : ℤ) :
    ‖algebraMap ℚ ℚ_[q] (power p k)‖ = 1 := by
  have h : ‖(p : ℚ_[q])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes Fact.out Fact.out).mpr hq)
  rw [power, Units.val_zpow_eq_zpow_val, Units.val_mk0, map_zpow₀, map_natCast, norm_zpow, h,
    one_zpow]

private lemma exists_scale (x : ℚ_[p]) (hx : x ≠ 0) :
    ∃ a : ℚˣ, ‖algebraMap ℚ ℚ_[p] a‖ = ‖x‖ ∧
      ∀ q [Fact q.Prime], q ≠ p → ‖algebraMap ℚ ℚ_[q] a‖ = 1 := by
  refine ⟨power p x.valuation, ?_, fun _ _ hq ↦ power_norm_away hq _⟩
  rw [power, Units.val_zpow_eq_zpow_val, Units.val_mk0, map_zpow₀, map_natCast, norm_zpow,
    Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hx, inv_zpow, zpow_neg]

private def tr {K : Type} [Field K] {i j : ι} (h : i ≠ j) (x : K) : GL ι K where
  val := transvection i j x
  inv := transvection i j (-x)
  val_inv := by simp [transvection_mul_transvection_same _ _ h]
  inv_val := by simp [transvection_mul_transvection_same _ _ h]

section Tr

variable {K : Type} [Field K] {i j : ι} (h : i ≠ j)

private lemma tr_apply (x : K) (a b : ι) :
    tr h x a b = if i = a ∧ j = b then x else if a = b then 1 else 0 := by
  simp only [tr, transvection, Matrix.add_apply, single, of_apply, one_apply]
  split_ifs with h' h'' <;> try simp
  grind

private lemma tr_conj (x : K) (u : ι → Kˣ) :
    gdiag u * tr h x = tr h ((u i).val * x / (u j).val) * gdiag u := by
  ext a b
  rw [gdiag_mul, mul_gdiag, tr_apply, tr_apply]
  split_ifs with h' h''
  · rcases h' with ⟨rfl, rfl⟩
    rw [div_mul_cancel₀ _ (Units.ne_zero _)]
  · simp [h'']
  · simp

private lemma tr_cast (x : ℚ) :
    castQ ℚ_[p] (tr h x) = tr h (algebraMap ℚ ℚ_[p] x) := by
  ext a b; rw [val_castQ, map_apply, tr_apply, tr_apply]
  split_ifs <;> simp

private lemma tr_whole {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) : Whole (tr h x) := by
  intro a b; rw [tr_apply]; split_ifs <;> simp [hx]

private lemma tr_cont : Continuous (tr h : ℚ_[p] → GL ι ℚ_[p]) := by
  have c : Continuous (fun x : ℚ_[p] ↦ (tr h x).val) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [tr_apply]
    split_ifs <;> fun_prop
  exact Units.continuous_iff.mpr ⟨c, c.comp continuous_neg⟩

private lemma tr_closed (x : ℚ_[p]) : tr h x ∈ closed p ι := by
  have : ∃ a : ℚˣ, ‖x‖ ≤ ‖algebraMap ℚ ℚ_[p] a‖ ∧
      ∀ q [Fact q.Prime], q ≠ p → ‖algebraMap ℚ ℚ_[q] a‖ = 1 := by
    rcases eq_or_ne x 0 with rfl|h
    · exact ⟨1, by simp⟩
    · obtain ⟨a, hx, h⟩ := exists_scale x h
      exact ⟨a, hx.ge, h⟩
  obtain ⟨a, hx, ha⟩ := this
  set c := algebraMap ℚ ℚ_[p] a
  have hc : c ≠ 0 := (map_ne_zero _).mpr a.ne_zero
  let y : ℤ_[p] := ⟨x/c, by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hc)).mpr hx⟩
  rw [show x = (y : ℚ_[p]) * c from (div_mul_cancel₀ _ hc).symm]
  refine PadicInt.denseRange_natCast.induction_on y ?_ ?_
  · exact isClosed_closure.preimage
      ((tr_cont h).comp (continuous_subtype_val.mul continuous_const))
  · intro n
    rw [PadicInt.coe_natCast, ← map_natCast (algebraMap ℚ ℚ_[p]), ← map_mul, ← tr_cast]
    refine cast_mem (fun q _ hq ↦ ?_)
    have : ‖algebraMap ℚ ℚ_[q] ((n : ℚ) * a)‖ ≤ 1 := by
      rw [map_mul, norm_mul, ha q hq, mul_one, map_natCast]
      exact IsUltrametricDist.norm_natCast_le_one _ _
    rw [tr_cast, ← same_iff_lat_eq, Same, mul_one, inv_one, one_mul]
    exact ⟨tr_whole h (by rwa [norm_neg]), tr_whole h this⟩

end Tr

private lemma gl_induction {K : Type} [Field K] (P : GL ι K → Prop) (g : GL ι K)
    (diag : ∀ d, P (gdiag d)) (tv : ∀ i j (h : i ≠ j) x, P (tr h x))
    (mul : ∀ g h, P g → P h → P (g * h)) : P g := by
  have : ∃ f : GL ι K, f.val = g.val ∧ P f := by
    apply diagonal_transvection_induction_of_det_ne_zero
      (fun m ↦ ∃ f : GL ι K, f.val = m ∧ P f) g.val g.det.ne_zero
    · intro d hd
      rw [det_diagonal, Finset.prod_ne_zero_iff] at hd
      refine ⟨gdiag (fun i ↦ Units.mk0 (d i) (hd i (Finset.mem_univ _))), rfl, diag _⟩
    · rintro ⟨i,j,h,x⟩
      exact ⟨tr h x, rfl, tv ..⟩
    · rintro _ _ _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
      exact ⟨a * b, rfl, mul a b ha hb⟩
  obtain ⟨f, he, hf⟩ := this
  rwa [← Units.ext he]

private def Small (u : ι → ℚ_[p]ˣ) : Prop := ∀ i, ‖(u i).val‖ = 1

private lemma lat_small {u : ι → ℚ_[p]ˣ} (h : Small u) : lat (gdiag u) = lat 1 := by
  rw [← same_iff_lat_eq, Same, inv_one, one_mul, mul_one, ← map_inv, whole_gdiag, whole_gdiag]
  exact ⟨fun i ↦ by simp [h i], fun i ↦ (h i).le⟩

/-- Propagate a unit diagonal from left to right producing an element of the closure. -/
private lemma approx (g : GL ι ℚ_[p]) :
    ∀ u, Small u → ∃ v, Small v ∧ gdiag u * g * (gdiag v)⁻¹ ∈ closed p ι := by
  induction g using gl_induction with
  | diag d =>
    intro u _
    rw [← map_mul]
    set w := u * d
    choose a ha h using fun i ↦ exists_scale _ (w i).ne_zero
    let b : ι → ℚ_[p]ˣ := fun i ↦ Units.map (algebraMap ℚ ℚ_[p]) (a i)
    have hb (i) : ‖(b i).val‖ = ‖(w i).val‖ := ha i
    refine ⟨b⁻¹ * w, fun i ↦ ?_, ?_⟩
    · simp only [Pi.mul_apply, Pi.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val, norm_mul,
        norm_inv, hb]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (w i).ne_zero)
    · simp only [map_mul, map_inv, _root_.mul_inv_rev, inv_inv, mul_inv_cancel_left]
      rw [show gdiag b = castQ ℚ_[p] (gdiag a) from (map_gdiag ..).symm]
      exact cast_mem (fun q _ hq ↦ by rw [castQ, map_gdiag]; exact lat_small (fun i ↦ h i q hq))
  | tv i j h x =>
    intro u hu
    exact ⟨u, hu, by rw [tr_conj, mul_inv_cancel_right]; exact tr_closed h _⟩
  | mul g h hg hh =>
    intro u hu
    obtain ⟨v, hv, h₁⟩ := hg u hu
    obtain ⟨w, hw, h₂⟩ := hh v hv
    exact ⟨w, hw, by simpa [mul_assoc] using mul_mem h₁ h₂⟩

end Hasse

lemma isOpen_lat_eq (g : GL ι ℚ_[p]) : IsOpen {h | lat h = lat g} := by
  have o : IsOpen {h : GL ι ℚ_[p] | Whole h} := by
    simp only [Whole, Set.ofPred_forall]
    refine isOpen_iInter_of_finite (fun i ↦ isOpen_iInter_of_finite (fun j ↦ ?_))
    simpa [Set.preimage, Metric.mem_closedBall] using
      (IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) one_ne_zero).preimage
        (show Continuous (fun h : GL ι ℚ_[p] ↦ h.val i j) from
          Units.continuous_val.matrix_elem _ _)
  simp only [← same_iff_lat_eq, Same, Set.ofPred_and]
  exact (o.preimage (continuous_inv.mul continuous_const)).inter
    (o.preimage (continuous_const.mul continuous_id))

open Hasse in
/-- A single prime modification of the standard lattice has an adapted rational basis. -/
lemma std_local_match (g : GL ι ℚ_[p]) :
    ∃ d, (std ι).Away (std ι) p d ∧ lat (castQ ℚ_[p] d) = lat g := by
  obtain ⟨v, hv, h⟩ := approx g 1 (by intro; simp)
  rw [map_one, one_mul] at h
  have he : lat (g * (gdiag v)⁻¹) = lat g := by
    have t : lat (gdiag v)⁻¹ = lat 1 := by
      simpa using (lat_mul_eq_mul (d := (gdiag v)⁻¹)).mpr (lat_small hv).symm
    simpa using (lat_mul_eq_mul (d := g)).mpr t
  change _ ∈ closure _ at h
  obtain ⟨_, h₁, d, hd, rfl⟩ := mem_closure_iff.mp h _ (isOpen_lat_eq g) he
  exact ⟨d, hd, h₁⟩

private lemma finite_match (Λ : Period ι) (s : Finset ℕ) (d : GL ι ℚ)
    (hd : ∀ p [Fact p.Prime], p ∉ s → lat (castQ ℚ_[p] d) = lat (Λ.fin p)) :
    ∃ d, (std ι).Match Λ d := by
  induction s using Finset.induction_on generalizing d with
  | empty => exact ⟨d, fun p _ ↦ by simpa using hd p (by simp)⟩
  | @insert p s _ ih =>
    by_cases hp : p.Prime
    · let : Fact p.Prime := ⟨hp⟩
      obtain ⟨e, ha, he⟩ := std_local_match ((castQ ℚ_[p] d)⁻¹ * Λ.fin p)
      apply ih (d * e)
      intro q _ hq
      rw [map_mul]
      rcases eq_or_ne q p with rfl|hne
      · simpa using (lat_mul_eq_mul (d := castQ _ d)).mpr he
      · have t : lat (castQ ℚ_[q] e) = lat 1 := by simpa using ha q hne
        rw [← hd q (by simp [hne, hq])]
        simpa using (lat_mul_eq_mul (d := castQ _ d)).mpr t
    · refine ih d (fun q _ hq ↦ hd q ?_)
      have : q ≠ p := by rintro rfl; exact hp Fact.out
      simp [this, hq]

lemma exists_match (Λ : Period ι) : ∃ d, (std ι).Match Λ d := by
  have h := Filter.mem_cofinite.mp Λ.restricted
  refine finite_match Λ h.toFinset 1 (fun p _ hp ↦ ?_)
  simp only [Set.Finite.mem_toFinset, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hp
  rw [map_one, hp]

end OAI.NumberTheory.Langlands.LatticeModifications.Period

/-!
# Basis and density
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Period

open Matrix

variable {p : ℕ} [Fact p.Prime]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Compression

lemma int_iff_norm (x : ℚ) :
    (∃ n : ℤ, (n : ℚ) = x) ↔ ∀ p [Fact p.Prime], ‖(x : ℚ_[p])‖ ≤ 1 := by
  constructor
  · rintro ⟨n, rfl⟩ p _
    rw [Rat.cast_intCast]
    exact Padic.norm_int_le_one _
  · intro h
    refine ⟨_, (x.den_eq_one_iff).mp ?_⟩
    by_contra hne
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
    let : Fact p.Prime := ⟨hp⟩
    have hu := PadicInt.isUnit_den x (h p)
    have : ‖(x.den : ℚ_[p])‖ = 1 := by
      simpa using PadicInt.isUnit_iff.mp hu
    exact hp.coprime_iff_not_dvd.mp (Padic.norm_natCast_eq_one_iff.mp this) hd

lemma mem_lat_one {x : ι → ℚ_[p]} : x ∈ lat 1 ↔ ∀ i, ‖x i‖ ≤ 1 := by
  simp only [mem_lat, lin_symm, inv_one, lin_one, pi_norm_le_iff_of_nonneg zero_le_one]

lemma mem_rat_std {x : ι → ℚ} :
    x ∈ (std ι).rat ↔ ∀ i, ∃ n : ℤ, (n : ℚ) = x i := by
  simp only [mem_rat, fin_std, mem_lat_one, place_apply, int_iff_norm]
  exact ⟨fun h i p _ ↦ h p i, fun h p _ i ↦ h i p⟩

lemma mem_ml_std {x : ι → ℝ} :
    (x, ()) ∈ (std ι).ml ↔ ∀ i, ∃ n : ℤ, (n : ℝ) = x i := by
  simp only [mem_ml, mem_rat_std, phys_apply, real_std, lin_one]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    obtain ⟨n, hn⟩ := hy i
    exact ⟨n, by rw [place_apply, ← hn, Rat.cast_intCast]⟩
  · intro h
    choose y hy using h
    refine ⟨fun i ↦ y i, fun i ↦ ⟨_, rfl⟩, ?_⟩
    ext i; simpa [place_apply] using hy i

variable (Λ : Period ι)

lemma mem_ml_proj {x : ι → ℝ} : x ∈ Λ.ml.proj ↔ (x, ()) ∈ Λ.ml := by
  constructor
  · rintro ⟨⟨x, _⟩, hx, rfl⟩; exact hx
  · intro hx; exact ⟨_, hx, rfl⟩

variable {Λ} {d : GL ι ℚ}

lemma Match.isBasis (h : (std ι).Match Λ d) :
    Λ.ml.IsBasis (lin ((std ι).trans Λ d)) := by
  intro x
  rw [mem_ml_proj, h.ml, mem_ml_std]

variable (Λ)

lemma denseRat {x : ι → ℚ_[p]} (hx : x ∈ lat (Λ.fin p)) :
    x ∈ closure (place ℚ_[p] '' (Λ.rat : Set (ι → ℚ))) := by
  obtain ⟨d, hd⟩ := Λ.exists_match
  rw [← hd p, fin_std, mem_lat_mul, mem_lat_one] at hx
  let g := castQ ℚ_[p] d
  let y : ι → ℤ_[p] := fun i ↦ ⟨lin g⁻¹ x i, hx i⟩
  let f (y : ι → ℤ_[p]) := lin g (fun i ↦ (y i : ℚ_[p]))
  have cf : Continuous f :=
    (lin g).toContinuousLinearEquiv.continuous.comp (continuous_pi (fun i ↦
      continuous_subtype_val.comp (continuous_apply _)))
  rw [show x = f y from (lin_apply_inv _ _).symm]
  refine (DenseRange.piMap (fun _ ↦ PadicInt.denseRange_intCast)).induction_on y
    (isClosed_closure.preimage cf) (fun z ↦ ?_)
  apply subset_closure
  refine ⟨lin d (fun i ↦ z i), hd.rat.mpr (mem_rat_std.mpr (fun _ ↦ ⟨_, rfl⟩)), ?_⟩
  rw [place_lin]
  unfold f g
  apply congrArg (lin (castQ ℚ_[p] d))
  ext; simp [place_apply]

lemma denseRange_projAt {g : GL ι ℚ_[p]} (h : Λ.fin p = g) : DenseRange (Λ.projAt h) := by
  subst g
  intro x
  apply mem_closure_iff.mpr
  rintro _ ⟨s, hs, rfl⟩ hx
  obtain ⟨_, hs, y, hy, rfl⟩ := mem_closure_iff.mp (Λ.denseRat x.property) s hs hx
  refine ⟨_, ?_, Λ.coords.symm ⟨y, hy⟩, rfl⟩
  simpa only [Set.mem_preimage, projAt_val, AddEquiv.apply_symm_apply] using hs

lemma denseRange_proj : DenseRange (Λ.proj p) := Λ.denseRange_projAt _

lemma denseRange_projP (g : GL ι ℚ_[p]) : DenseRange (Λ.projP g) :=
  (Λ.atP g).denseRange_projAt (fin_atP ..)

lemma mark_surjective (g b : GL ι ℚ_[p]) : Function.Surjective (Λ.mark g b).digit := by
  intro y
  obtain ⟨x, rfl⟩ := digit_surjective y
  have ho : IsOpen {z : lat g | z.val - x.val ∈ lat b} :=
    (isOpen_lat b).preimage (continuous_subtype_val.sub continuous_const)
  obtain ⟨z, hz⟩ := (Λ.denseRange_projP g).exists_mem_open ho ⟨x, by simp⟩
  refine ⟨z, ?_⟩
  rw [mark_digit, ← sub_eq_zero, ← map_sub, digit_eq_zero]
  exact hz

end OAI.NumberTheory.Langlands.LatticeModifications.Period

/-!
# Local determinants and volume
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Period

open Matrix

variable {p : ℕ} [Fact p.Prime]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Real

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

private theorem nat_prod (n : ℕ) (hn : n ≠ 0) :
    HasSum (fun p : Nat.Primes ↦ log ‖(n : ℚ_[p.val])‖) (-log n) := by
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => simp
  | prime p hp =>
    let v : Nat.Primes := ⟨p, hp⟩
    have h (q : Nat.Primes) (hq : q ≠ v) : log ‖(p : ℚ_[q.val])‖ = 0 := by
      rw [Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes q.property hp).mpr
        (fun he ↦ hq (Subtype.ext he))), log_one]
    let : Fact p.Prime := ⟨hp⟩
    rw [show -log p = log ‖(p : ℚ_[p])‖ by rw [Padic.norm_p, log_inv]]
    exact hasSum_single v h
  | mul a b ha hb =>
    obtain ⟨ha', hb'⟩ := mul_ne_zero_iff.mp hn
    rw [Nat.cast_mul, log_mul (by exact_mod_cast ha') (by exact_mod_cast hb'), neg_add]
    exact ((ha ha').add (hb hb')).congr_fun (fun p ↦ by
      rw [Nat.cast_mul, norm_mul, log_mul] <;> simpa)

private theorem int_prod (n : ℤ) (hn : n ≠ 0) :
    HasSum (fun p : Nat.Primes ↦ log ‖(n : ℚ_[p.val])‖) (-log n) := by
  rcases n with n|n
  · simpa using nat_prod n (by rintro rfl; exact hn rfl)
  · rw [show Int.negSucc n = -(n.succ : ℤ) from rfl]
    simpa only [Int.cast_neg, Int.cast_natCast, norm_neg, log_neg_eq_log] using
      nat_prod n.succ (Nat.succ_ne_zero n)

lemma rat_prod (x : ℚ) (hx : x ≠ 0) :
    HasSum (fun p : Nat.Primes ↦ log ‖(x : ℚ_[p.val])‖) (-log x) := by
  have hn : x.num ≠ 0 := by simpa
  have hd := x.den_ne_zero
  rw [← x.num_div_den]
  simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  rw [log_div (by exact_mod_cast hn) (by exact_mod_cast hd), neg_sub']
  exact ((int_prod _ hn).sub (nat_prod _ hd)).congr_fun (fun p ↦ by
    rw [norm_div, log_div] <;> simp [hx])

lemma whole_det_bound {K : Type} [NormedField K] [IsUltrametricDist K]
    {g : GL ι K} (h : Whole g) : ‖g.det.val‖ ≤ 1 := by
  change ‖g.val.det‖ ≤ 1
  rw [Matrix.det_apply']
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro σ _
  rw [norm_mul, norm_prod]
  exact (mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_intCast_le_one _ _)).trans (Finset.prod_le_one₀ (by intros; positivity) (fun _ _ ↦ h _ _))

lemma norm_det_mono {g b : GL ι ℚ_[p]} (h : lat b ≤ lat g) :
    ‖b.det.val‖ ≤ ‖g.det.val‖ := by
  have := whole_det_bound ((lat_le_iff_whole ..).mp h)
  rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv,
      inv_mul_le_iff₀ (norm_pos_iff.mpr g.det.ne_zero), mul_one] at this
  exact this

lemma norm_det_eq {g b : GL ι ℚ_[p]} (h : lat g = lat b) :
    ‖g.det.val‖ = ‖b.det.val‖ := le_antisymm (norm_det_mono h.le) (norm_det_mono h.ge)

section

variable {K : Type} [NormedField K]

/-- Log norm of the determinant. -/
def ld (g : GL ι K) : ℝ := log ‖g.det.val‖

@[simp] lemma ld_one : ld (1 : GL ι K) = 0 := by simp [ld]

lemma ld_mul (g h : GL ι K) : ld (g * h) = ld g + ld h := by
  unfold ld
  rw [map_mul, Units.val_mul, norm_mul, log_mul] <;> exact norm_ne_zero_iff.mpr (Units.ne_zero _)

lemma ld_inv (g : GL ι K) : ld g⁻¹ = -ld g := by simp [ld]

lemma ld_cast [CharZero K] (d : GL ι ℚ) :
    ld (castQ K d) = log ‖(d.det.val : K)‖ := by
  simp [ld, castQ, GeneralLinearGroup.map_det]

end

lemma ld_eq {g b : GL ι ℚ_[p]} (h : lat g = lat b) : ld g = ld b :=
  congrArg log (norm_det_eq h)

variable (Λ : Period ι)

def finLD (p : Nat.Primes) : ℝ := ld (Λ.fin p)

lemma finite_finLD : Function.HasFiniteSupport Λ.finLD := by
  change ∀ᶠ p in Filter.cofinite, Λ.finLD p = 0
  have inj : Function.Injective (fun p : Nat.Primes ↦ p.val) := Subtype.val_injective
  filter_upwards [inj.tendsto_cofinite.eventually Λ.restricted] with p hp
  rw [finLD, ld_eq hp, ld_one]

lemma hasSum_finLD : HasSum Λ.finLD (ld Λ.real - Λ.logVol) := by
  have e : Λ.logVol = ld Λ.real - ∑ᶠ p, Λ.finLD p := rfl
  rw [e, sub_sub_cancel, ← tsum_eq_finsum (L := .unconditional _) Λ.finite_finLD]
  exact (summable_of_hasFiniteSupport Λ.finite_finLD).hasSum

lemma logVol_atP (g : GL ι ℚ_[p]) :
    (Λ.atP g).logVol = Λ.logVol + ld (Λ.fin p) - ld g := by
  let v : Nat.Primes := ⟨p, Fact.out⟩
  have h := Λ.hasSum_finLD.sub (Λ.atP g).hasSum_finLD
  have hq (q : Nat.Primes) (hq : q ≠ v) : Λ.finLD q - (Λ.atP g).finLD q = 0 := by
    rw [finLD, finLD, fin_atP_of_ne, sub_self]
    exact fun e ↦ hq (Subtype.ext e)
  have e := h.unique (hasSum_single v hq)
  change _ = ld (Λ.fin p) - ld ((Λ.atP g).fin p) at e
  rw [real_atP, fin_atP] at e
  linarith

variable {Λ} {Λ' : Period ι} {d : GL ι ℚ}

lemma Match.logVol (h : Λ.Match Λ' d) :
    Λ'.logVol = Λ.logVol + ld (Λ.trans Λ' d) := by
  have eq := Λ'.hasSum_finLD.unique
    (((rat_prod d.det.val d.det.ne_zero).add Λ.hasSum_finLD).congr_fun (fun p ↦ by
      rw [finLD, ← ld_eq (h p.val), ld_mul, ld_cast, finLD]))
  rw [trans, ld_mul, ld_mul, ld_inv, ld_cast, Real.norm_eq_abs, log_abs]
  linarith

/-- Log volume omitting the donor contribution. -/
def offVol (Λ : Period ι) (p : ℕ) [Fact p.Prime] := Λ.logVol + ld (Λ.fin p)

@[simp] lemma offVol_atP (g : GL ι ℚ_[p]) : (Λ.atP g).offVol p = Λ.offVol p := by
  rw [offVol, fin_atP, logVol_atP, sub_add_cancel, offVol]

lemma Away.offVol (h : Λ.Away Λ' p d) :
    Λ'.offVol p = Λ.offVol p + ld (Λ.trans Λ' d) + ld (castQ ℚ_[p] d) := by
  have hm := (h.atP (g := Λ.fin p) rfl).logVol
  rw [trans_atP, atP_fin, logVol_atP, ld_mul] at hm
  unfold Period.offVol
  linarith

lemma Gauge.offVol (h : Λ.Gauge Λ' p d) :
    Λ'.offVol p = Λ.offVol p + ld (castQ ℚ_[p] d) := by
  rw [h.1.offVol, h.2, ld_one, add_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Period
