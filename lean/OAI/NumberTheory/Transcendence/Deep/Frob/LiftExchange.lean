module

public import OAI.NumberTheory.Transcendence.Deep.Frob.LiftChart
public import Mathlib.RingTheory.Multiplicity
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.Basic.Finite.Sum
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Logic.Equiv.Option

/-!
# Exchange of log lift coordinates

At a generator of a free chart, the multiplicity function on log elements gives
a log derivation over the vanishing locus. If the free chart is part of a system
of log lift coordinates, then any log element of multiplicity a unit may replace
the generator.

This is a local calculation for families with normal crossings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Prelog

variable {ι : Type*}

lemma FreeM.gen_pow_dvd (i : ι) (k : FreeM ι) :
    FreeM.gen i ^ (k.toAdd i) ∣ k := by
  induction k using FreeM.induction with
  | one => simp
  | gen j =>
    classical
    by_cases h : j = i
    · subst j
      simp [gen]
    · simp [gen, h]
  | mul a b ha hb =>
    rw [toAdd_mul, Finsupp.add_apply, pow_add]
    exact mul_dvd_mul ha hb

variable {A : Type*} [CommRing A] {P : Prelog A}

namespace IsFreeChart

variable {x : ι → P.M} {i : ι}
variable (h : P.IsFreeChart x) (hp : P.IsLog) (hn : ¬ IsUnit (P.α (x i)))

include h hp hn

lemma pow_dvd_iff (k : FreeM ι) (u : Aˣ) (n : ℕ) :
    x i ^ n ∣ FreeM.lift x k * hp.unit u ↔ n ≤ k.toAdd i := by
  constructor
  · rintro ⟨m, e⟩
    obtain ⟨l, v, rfl⟩ := h.surj hp m
    have he : FreeM.lift x k * hp.unit u =
        FreeM.lift x (FreeM.gen i ^ n * l) * hp.unit v := by
      rw [e, map_mul, map_pow, FreeM.lift_gen, mul_assoc]
    obtain ⟨a, b, ha, -, hab, -⟩ := (h.strict.eq _ hp _ _ _ _).mp he
    change FreeM ι at a b
    have haz : a.toAdd i = 0 := by
      by_contra hne
      have hd : FreeM.gen i ∣ a := (dvd_pow_self _ hne).trans (FreeM.gen_pow_dvd i a)
      have hd' := map_dvd (free (P.α ∘ x)).α hd
      rw [free_α_gen] at hd'
      exact hn (isUnit_of_dvd_unit hd' ha)
    have hh := congrArg (fun c : FreeM ι => c.toAdd i) hab
    simp [FreeM.gen] at hh
    rw [haz] at hh
    omega
  · intro hk
    have hd := map_dvd (FreeM.lift x)
      ((pow_dvd_pow (FreeM.gen i) hk).trans (FreeM.gen_pow_dvd i k))
    rw [map_pow, FreeM.lift_gen] at hd
    exact dvd_mul_of_dvd_left hd _

lemma multiplicity_eq (k : FreeM ι) (u : Aˣ) :
    multiplicity (x i) (FreeM.lift x k * hp.unit u) = k.toAdd i :=
  multiplicity_eq_of_dvd_of_not_dvd
    ((h.pow_dvd_iff hp hn k u _).mpr le_rfl)
    (by rw [h.pow_dvd_iff hp hn]; omega)

lemma finiteMultiplicity (m : P.M) : FiniteMultiplicity (x i) m := by
  obtain ⟨k, u, rfl⟩ := h.surj hp m
  exact ⟨k.toAdd i, by rw [h.pow_dvd_iff hp hn]; omega⟩

lemma multiplicity_mul (m n : P.M) :
    multiplicity (x i) (m * n) = multiplicity (x i) m + multiplicity (x i) n := by
  obtain ⟨k, u, rfl⟩ := h.surj hp m
  obtain ⟨l, v, rfl⟩ := h.surj hp n
  rw [mul_mul_mul_comm, ← map_mul, ← map_mul, h.multiplicity_eq hp hn,
    h.multiplicity_eq hp hn, h.multiplicity_eq hp hn]
  rfl

lemma multiplicity_gen [DecidableEq ι] (j : ι) :
    multiplicity (x i) (x j) = if j = i then 1 else 0 := by
  have e := h.multiplicity_eq hp hn (FreeM.gen j) 1
  rwa [map_one, mul_one, FreeM.lift_gen, FreeM.gen, toAdd_ofAdd, Finsupp.single_apply] at e

lemma multiplicity_pow (m : P.M) (n : ℕ) :
    multiplicity (x i) (m ^ n) = n * multiplicity (x i) m := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul]
    exact multiplicity_of_isUnit_right isUnit_one
  | succ n ih => rw [pow_succ, h.multiplicity_mul hp hn, ih, Nat.succ_mul]

lemma multiplicity_prod {κ : Type*} (s : Finset κ) (y : κ → P.M) :
    multiplicity (x i) (∏ j ∈ s, y j) = ∑ j ∈ s, multiplicity (x i) (y j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact multiplicity_of_isUnit_right isUnit_one
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, h.multiplicity_mul hp hn, ih]

/-- Residue as a derivation. -/
lemma multiplicity_isDeriv (D : Diff P)
    (hc : ∀ m, D.logConst m → multiplicity (x i) m = 0)
    {B : Type*} [CommRing B] (f : A →+* B) (hf : f (P.α (x i)) = 0) :
    D.IsDeriv f (fun _ => (0:B)) (fun m => multiplicity (x i) m) where
  add _ _ := by simp
  mul _ _ := by simp
  log_mul _ _ := by rw [h.multiplicity_mul hp hn, Nat.cast_add]
  const _ := rfl
  logConst a := by rw [hc _ a, Nat.cast_zero]
  chain _ := by simp
  α m := by
    by_cases hd : x i ∣ m
    · have h₀ := map_dvd f (map_dvd P.α hd)
      rw [hf, zero_dvd_iff] at h₀
      rw [h₀, zero_smul]
    · rw [multiplicity_eq_zero_of_not_dvd hd, Nat.cast_zero, smul_zero]

end IsFreeChart
end Prelog

open Module

lemma _root_.Module.Basis.exists_exchange {ι A M : Type*}
    [CommRing A] [AddCommGroup M] [Module A M]
    (b : Basis ι A M) (i : ι) (x : M) (hu : IsUnit (b.repr x i)) :
    ∃ b' : Basis ι A M, b' i = x ∧ ∀ j, j ≠ i → b' j = b j := by
  classical
  let c := b.coord i
  change IsUnit (c x) at hu
  have hci : c (b i) = 1 := by simp [c, Basis.coord_apply]
  let v := x - b i
  have hcv : c v = c x - 1 := by simp [v, hci]
  let f := LinearMap.id + c.smulRight v
  have hb : Function.Bijective f := by
    constructor
    · intro y z e
      change y + c y • v = z + c z • v at e
      have hc := congrArg c e
      rw [map_add, map_add, map_smul, map_smul, hcv, smul_eq_mul, smul_eq_mul,
        mul_sub, mul_sub, mul_one, mul_one, add_sub_cancel, add_sub_cancel] at hc
      rw [hu.mul_left_inj.mp hc] at e
      exact add_right_cancel e
    · intro y
      let t := c y * (hu.unit⁻¹ : Aˣ)
      have ht : t * c x = c y := by
        dsimp only [t]
        rw [mul_assoc, mul_comm _ (c x), hu.mul_val_inv, mul_one]
      refine ⟨y - t • v, ?_⟩
      change y - t • v + c (y - t • v) • v = y
      rw [map_sub, map_smul, hcv, smul_eq_mul, mul_sub, mul_one, ht, sub_sub_cancel, sub_add_cancel]
  refine ⟨b.map (LinearEquiv.ofBijective f hb), ?_, ?_⟩
  · rw [Basis.map_apply]
    change b i + c (b i) • (x - b i) = x
    rw [hci, one_smul, add_sub_cancel]
  · intro j hj
    rw [Basis.map_apply]
    change b j + c (b j) • v = b j
    simp [c, Basis.coord_apply, hj]

namespace PLRing.Hom.IsCoord

universe w
variable {P : PLRing} {Q : PLRing.{w, w}}
variable {ι κ : Type}
variable {f : P.Hom Q}

lemma exchange [Finite ι] [DecidableEq ι]
    {z : ι → Q.Term} (hz : IsCoord.{w} f z) (hq : IsCancelMul Q.M)
    (i : ι) (t : Q.Term)
    (hu : IsUnit ((hz.basis hq).repr (f.dTerm t) i)) :
    IsCoord.{w} f (Function.update z i t) := by
  obtain ⟨b, hb, hb'⟩ := (hz.basis hq).exists_exchange i (f.dTerm t) hu
  apply hz.hasCoord.of_basis b
  intro j
  by_cases h : j = i
  · subst j; simpa using hb
  · rw [hb' j h, basis_apply, Function.update_of_ne h]

variable {x : ι → Q.M} {y : κ → Q.A} {i : ι}

lemma repr_residue (h : IsCoord.{w} f (Q.logTerms x y))
    (hp : ∀ m, IsUnit (P.α m)) (hq : Q.log.IsLog)
    (hx : Q.log.IsFreeChart x) (hn : ¬ IsUnit (Q.α (x i)))
    {B : Type*} [CommRing B] (g : Q.A →+* B) (hg : g (Q.α (x i)) = 0) :
    let b := h.basis (hx.isCancel hq)
    (∀ a, g (b.repr ((Diff.rel f.log).dx a) (.inl i)) = 0) ∧
    (∀ m, g (b.repr ((Diff.rel f.log).dlog m) (.inl i)) = (multiplicity (x i) m : B)) := by
  classical
  intro b
  have hc : ∀ m, (Diff.rel f.log).logConst m → multiplicity (x i) m = 0 := by
    rintro _ ⟨m, rfl⟩
    apply multiplicity_of_isUnit_right
    rw [← hq.isUnit_iff, f.log.comm]
    exact (hp m).map _
  let d := hx.multiplicity_isDeriv hq hn _ hc g hg
  let c := b.coord (.inl i)
  let L : (Diff.rel f.log).Omega →ₛₗ[g] B := {
    toFun := g ∘ c
    map_add' := by simp
    map_smul' := by simp }
  have e : L = d.lift := by
    apply b.ext
    intro j
    change g (b.repr (b j) (.inl i)) = _
    rw [Basis.repr_self, Finsupp.single_apply]
    dsimp only [b]
    rw [basis_apply]
    cases j with
    | inl j =>
      change _ = d.lift ((Diff.rel f.log).dlog (x j))
      rw [d.lift_dlog, hx.multiplicity_gen hq hn]
      by_cases hj : j = i <;> simp [hj]
    | inr k =>
      change _ = d.lift ((Diff.rel f.log).dx (y k))
      rw [d.lift_dx]
      simp
  exact ⟨fun a => (LinearMap.congr_fun e _).trans (d.lift_dx a),
    fun m => (LinearMap.congr_fun e _).trans (d.lift_dlog m)⟩

variable [Finite ι] [Finite κ]

lemma split_log (h : IsCoord.{w} f (Q.logTerms x y)) (hq : IsCancelMul Q.M)
    (t : Q.Term)
    (hu : IsUnit ((h.basis hq).repr (f.dTerm t) (.inl i))) :
    IsCoord.{w} f (Sum.elim (fun _ : Unit => t)
      (Q.logTerms (fun j : {j // j ≠ i} => x j) y)) := by
  classical
  let e : Unit ⊕ ({j // j ≠ i} ⊕ κ) ≃ ι ⊕ κ :=
    (Equiv.sumAssoc ..).symm.trans (Equiv.sumCongr
      ((Equiv.sumComm ..).trans (Equiv.subtypeNeSumPUnit i)) (Equiv.refl _))
  convert (h.exchange hq (.inl i) t hu).reindex e using 1
  ext z
  rcases z with (_|j|k)
  · exact (Function.update_self (β := fun _ : ι ⊕ κ => Q.Term) (.inl i) t (Q.logTerms x y)).symm
  · exact (Function.update_of_ne (β := fun _ : ι ⊕ κ => Q.Term)
      (fun he => j.2 (Sum.inl.inj he)) t (Q.logTerms x y)).symm
  · rfl

open IsLocalRing
variable [IsLocalRing Q.A]

/-- Split off a log coordinate with unit multiplicity. -/
lemma exchange_log (h : IsCoord.{w} f (Q.logTerms x y))
    (hp : ∀ m, IsUnit (P.α m)) (hq : Q.log.IsLog)
    (hx : Q.log.IsFreeChart x) (hn : ¬ IsUnit (Q.α (x i)))
    (t : Q.M) (ht : IsUnit (multiplicity (x i) t : Q.A)) :
    IsCoord.{w} f (Sum.elim (fun _ : Unit => (.inr t : Q.Term))
      (Q.logTerms (fun j : {j // j ≠ i} => x j) y)) := by
  apply h.split_log (hx.isCancel hq)
  apply isUnit_of_map_unit (residue Q.A)
  rw [dTerm_inr, (h.repr_residue hp hq hx hn _ ((residue_eq_zero_iff _).mpr hn)).2 t,
    ← map_natCast (residue Q.A)]
  exact ht.map _

lemma relative_log {R : PLRing} {s : P.Hom R} {g : R.Hom Q}
    (h : IsCoord.{w} (g.comp s) (Q.logTerms x y))
    (hp : ∀ m, IsUnit (P.α m)) (hq : Q.log.IsLog)
    (hx : Q.log.IsFreeChart x) (hn : ¬ IsUnit (Q.α (x i)))
    {t : R.M} (hs : IsCoord.{w} s (fun _ : Unit => .inr t))
    (ht : IsUnit (multiplicity (x i) (g.map t) : Q.A)) :
    IsCoord.{w} g (Q.logTerms (fun j : {j // j ≠ i} => x j) y) :=
  of_comp (h.exchange_log hp hq hx hn _ ht) hs

end PLRing.Hom.IsCoord
end OAI.NumberTheory.Transcendence
