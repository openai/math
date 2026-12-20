module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.X
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Primary

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Nat (Primes)

namespace Radicals

/- The ambient additive group. -/
abbrev Ω := AlgebraicClosure X
abbrev liftX := algebraMap X Ω
def liftUnits := Units.map liftX.toMonoidHom
abbrev Bulk := Additive (Ωˣ ⧸ liftUnits.range)

def classOf (x : Ωˣ) : Bulk := Additive.ofMul (QuotientGroup.mk x)


lemma classOf_zero {x : Ωˣ} : classOf x = 0 ↔ ∃ f, liftX f = ↑x := by
  change (QuotientGroup.mk x : Ωˣ ⧸ liftUnits.range) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, rfl⟩
  · rintro ⟨f, hf⟩
    have hn : f ≠ 0 := by
      rintro rfl
      exact x.ne_zero (hf.symm.trans (map_zero _))
    exact ⟨Units.mk0 f hn, Units.ext hf⟩

lemma classOf_one : classOf 1 = 0 := rfl
lemma classOf_mul (x y) : classOf (x*y) = classOf x + classOf y := rfl
lemma classOf_inv (x) : classOf x⁻¹ = -classOf x := rfl
lemma classOf_pow (x) (n : ℕ) : classOf (x^n) = n • classOf x := rfl

def Has (n : ℕ) (w : Bulk) (f : X) : Prop :=
  ∃ x : Ωˣ, classOf x = w ∧ (x : Ω) ^ n = liftX f

namespace Has

variable {n : ℕ} {u v : Bulk} {f g : X}

lemma ne (h : Has n u f) : f ≠ 0 := by
  rintro rfl
  obtain ⟨x, _, e⟩ := h
  exact pow_ne_zero _ x.ne_zero (e.trans (map_zero _))

lemma kill (h : Has n u f) : n • u = 0 := by
  obtain ⟨x, rfl, e⟩ := h
  rw [← classOf_pow, classOf_zero]
  exact ⟨f, by rw [Units.val_pow_eq_pow_val, e]⟩

lemma add (h : Has n u f) (h' : Has n v g) : Has n (u+v) (f*g) := by
  obtain ⟨x, rfl, e⟩ := h
  obtain ⟨y, rfl, e'⟩ := h'
  exact ⟨x*y, classOf_mul .., by rw [Units.val_mul, mul_pow, e, e', map_mul]⟩

lemma neg (h : Has n u f) : Has n (-u) f⁻¹ := by
  obtain ⟨x, rfl, e⟩ := h
  exact ⟨x⁻¹, classOf_inv .., by rw [Units.val_inv_eq_inv_val, inv_pow, e, map_inv₀]⟩

lemma nth (n : ℕ) (hf : f ≠ 0) : Has n 0 (f^n) := by
  exact ⟨Units.mk0 (liftX f) ((map_ne_zero _).mpr hf), classOf_zero.mpr ⟨_, rfl⟩, (map_pow ..).symm⟩

lemma one : Has n 0 1 := by
  simpa only [one_pow] using nth n (one_ne_zero (α := X))

lemma of_zero (h : Has n 0 f) : ∃ g, g ^ n = f := by
  obtain ⟨x, hx, e⟩ := h
  obtain ⟨g, hg⟩ := classOf_zero.mp hx
  exact ⟨g, liftX.injective (by rw [map_pow, hg, e])⟩

lemma of_one (h : Has n u 1) (hn : n ≠ 0) : u = 0 := by
  obtain ⟨x, rfl, e⟩ := h
  have alg : (x : Ω) ∈ algebraicClosure ℂ Ω := by
    rw [mem_algebraicClosure_iff]
    exact IsAlgebraic.of_pow (Nat.pos_of_ne_zero hn) (by rw [e, map_one]; exact isAlgebraic_one)
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ℂ Ω)] at alg
  obtain ⟨c, hc⟩ := alg
  exact classOf_zero.mpr ⟨constX c, (IsScalarTower.algebraMap_apply ℂ X Ω c).symm.trans hc⟩

lemma raise (h : Has n u f) (r : ℕ) : Has (n*r) u (f^r) := by
  obtain ⟨x, rfl, e⟩ := h
  exact ⟨x, rfl, by rw [pow_mul, e, map_pow]⟩

lemma exists_has (hn : n ≠ 0) (hf : f ≠ 0) : ∃ w, Has n w f := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (liftX f) (Nat.pos_of_ne_zero hn)
  have hx₀ : x ≠ 0 := by
    rintro rfl
    exact (map_ne_zero _).mpr hf (hx.symm.trans (zero_pow hn))
  exact ⟨_, Units.mk0 x hx₀, rfl, hx⟩

end Has

/-- The subgroup represented at level N. -/
def onFull (p : Primes) (N : ℕ) : AddSubgroup Bulk where
  carrier := {w | ∃ (k : ℕ) (f : X),
    Has (p.val ^ k) w f ∧ Horiz (full N) (p.val ^ k) f}
  zero_mem' := ⟨0, 1, Has.one, Horiz.one⟩
  neg_mem' := by
    rintro x ⟨k, f, hx, hf⟩
    exact ⟨k, f⁻¹, hx.neg, hf.inv⟩
  add_mem' := by
    rintro x y ⟨k, f, hx, hf⟩ ⟨l, g, hy, hg⟩
    refine ⟨k+l, f ^ (p.val ^ l) * g ^ (p.val ^ k), ?_⟩
    rw [pow_add]
    refine ⟨(hx.raise _).add ?_, (hf.raise _).mul ?_⟩ <;> rw [Nat.mul_comm]
    · exact hy.raise _
    · exact hg.raise _

lemma onFull_mono {p : Primes} {N M : ℕ} (h : N ∣ M) : onFull p N ≤ onFull p M := by
  rintro x ⟨k, f, hx, hf⟩
  exact ⟨k, f, hx, hf.mono (full_mono h)⟩

def horizontal (p : Primes) : AddSubgroup Bulk where
  carrier := {w | ∃ (N : ℕ), 0 < N ∧ w ∈ onFull p N}
  zero_mem' := ⟨1, Nat.one_pos, zero_mem _⟩
  neg_mem' := by
    rintro x ⟨N, h, hx⟩
    exact ⟨N, h, neg_mem hx⟩
  add_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    exact ⟨m*n, Nat.mul_pos hm hn, add_mem (onFull_mono (dvd_mul_right ..) hx)
      (onFull_mono (dvd_mul_left ..) hy)⟩

/-- Seal data. -/
structure Model (p : Primes) where
  sort : Type
  [grp : AddCommGroup sort]
  into : sort →+ Bulk
  inj : Function.Injective into
  rng : ∀ x, x ∈ Set.range into ↔ x ∈ horizontal p

opaque model (p : Primes) : Model p :=
  { sort := ↥(horizontal p)
    into := (horizontal p).subtype
    inj := Subtype.val_injective
    rng := fun x => ⟨by rintro ⟨y, rfl⟩; exact y.prop, fun h => ⟨⟨x, h⟩, rfl⟩⟩ }

end Radicals
open Radicals

/-- Horizontal p-primary Kummer classes. -/
def V (p : Primes) := (model p).sort

instance (p : Primes) : AddCommGroup (V p) := (model p).grp

variable {p : Primes}

namespace Radicals

def forget : V p →+ Bulk := (model p).into

lemma forget_injective : Function.Injective (forget (p := p)) :=
  (model p).inj

lemma forget_range (x) : x ∈ Set.range (forget (p := p)) ↔ x ∈ horizontal p :=
  (model p).rng x

end Radicals

/-- Represented by f as nth Kummer class. -/
def Rep : ℕ → V p → X → Prop :=
  FieldChart.stopDelta (fun n w => Has n (forget w))

/-- Represented by some horizontal class at level N. -/
def At (N : ℕ) (w : V p) : Prop :=
  ∃ (k : ℕ) (f : X), Rep (p.val ^ k) w f ∧ Horiz (full N) (p.val ^ k) f

variable {n k N : ℕ} {u v : V p} {f g : X}

lemma Radicals.rep_iff : Rep n u f ↔ Has n (forget u) f := by
  rw [Rep, FieldChart.stopDelta_eq]

lemma Radicals.at_iff : At N u ↔ forget u ∈ onFull p N := by
  simp_rw [At, rep_iff]; rfl

namespace Rep

lemma ne (h : Rep n u f) : f ≠ 0 := (rep_iff.mp h).ne

lemma kill (h : Rep n u f) : n • u = 0 := by
  apply forget_injective
  rw [map_nsmul, map_zero]
  exact (rep_iff.mp h).kill

lemma nth (n : ℕ) (hf : f ≠ 0) : Rep n (0 : V p) (f ^ n) := by
  rw [rep_iff, map_zero]
  exact Has.nth _ hf

lemma one : Rep n (0 : V p) 1 := by
  rw [rep_iff, map_zero]
  exact Has.one

lemma add (h : Rep n u f) (h' : Rep n v g) : Rep n (u+v) (f*g) := by
  rw [rep_iff, map_add]
  exact (rep_iff.mp h).add (rep_iff.mp h')

lemma neg (h : Rep n u f) : Rep n (-u) f⁻¹ := by
  rw [rep_iff, map_neg]
  exact (rep_iff.mp h).neg

lemma sub (h : Rep n u f) (h' : Rep n v g) : Rep n (u-v) (f/g) := by
  rw [sub_eq_add_neg, div_eq_mul_inv]
  exact h.add h'.neg

lemma nsmul (h : Rep n u f) (r : ℕ) : Rep n (r • u) (f^r) := by
  induction r with
  | zero => rw [zero_smul, pow_zero]; exact one
  | succ r ih => rw [succ_nsmul, pow_succ]; exact ih.add h

lemma raise (h : Rep n u f) (r : ℕ) : Rep (n*r) u (f^r) :=
  rep_iff.mpr ((rep_iff.mp h).raise r)

lemma lower {r : ℕ} (h : Rep (n*r) u f) : Rep n (r • u) f := by
  obtain ⟨x, hx, e⟩ := rep_iff.mp h
  rw [rep_iff, map_nsmul, ← hx]
  refine ⟨x^r, classOf_pow .., ?_⟩
  rw [Units.val_pow_eq_pow_val, ← pow_mul, mul_comm r, e]

lemma of_zero (h : Rep n (0 : V p) f) : ∃ g, g ^ n = f := by
  rw [rep_iff, map_zero] at h
  exact h.of_zero

lemma of_one (h : Rep n u 1) (hn : n ≠ 0) : u = 0 := by
  apply forget_injective
  rw [map_zero]
  exact (rep_iff.mp h).of_one hn

lemma unique (h : Rep n u f) (h' : Rep n v f) (hn : n ≠ 0) : u = v := by
  have hh := h.sub h'
  rw [div_self h.ne] at hh
  exact sub_eq_zero.mp (hh.of_one hn)

lemma shift (h : Rep n u f) (hg : g ≠ 0) : Rep n u (f * g ^ n) := by
  simpa only [add_zero] using h.add (nth n hg)

lemma zero_iff (h : Rep n u f) (hn : n ≠ 0) : u = 0 ↔ ∃ g, g ^ n = f := by
  constructor
  · rintro rfl; exact h.of_zero
  · rintro ⟨g, rfl⟩
    exact h.unique (nth _ (by rintro rfl; exact h.ne (zero_pow hn))) hn

lemma eq_iff (h : Rep n u f) (h' : Rep n v g) (hn : n ≠ 0) :
    u = v ↔ ∃ z, z ^ n = f/g :=
  sub_eq_zero.symm.trans ((h.sub h').zero_iff hn)

lemma gives_at (h : Rep (p.val ^ k) u f)
    (hf : Horiz (full N) (p.val ^ k) f) : At N u := ⟨_, _, h, hf⟩

lemma at_prime (h : Rep p.val u f)
    (hf : Horiz (full N) p.val f) : At N u :=
  gives_at (k := 1) (by rw [pow_one]; exact h) (by rw [pow_one]; exact hf)

end Rep

lemma Horiz.exists_rep (p : Primes) (hf : Horiz (full N) (p.val ^ k) f) (hN : 0 < N) :
    ∃ u : V p, Rep (p.val ^ k) u f := by
  obtain ⟨x, hx⟩ := Has.exists_has (pow_ne_zero k p.property.ne_zero) hf.ne
  have hm : x ∈ horizontal p := ⟨N, hN, k, f, hx, hf⟩
  obtain ⟨u, rfl⟩ := (forget_range x).mpr hm
  exact ⟨u, rep_iff.mpr hx⟩

lemma Horiz.exists_prime (p : Primes) (hf : Horiz (full N) p.val f) (hN : 0 < N) :
    ∃ u : V p, Rep p.val u f := by
  simpa only [pow_one] using exists_rep (k := 1) (f := f) p (by rw [pow_one]; exact hf) hN

lemma at_cover (u : V p) : ∃ N, 0 < N ∧ At N u := by
  obtain ⟨N, hN, h⟩ := (forget_range (p := p) (forget u)).mp ⟨u, rfl⟩
  exact ⟨N, hN, at_iff.mpr h⟩

lemma V.torsion (u : V p) : ∃ k : ℕ, (p.val ^ k : ℕ) • u = 0 := by
  obtain ⟨N, _, k, f, h, _⟩ := at_cover u
  exact ⟨k, h.kill⟩

instance : Module ℤ_[p] (V p) := Primary.module p V.torsion

namespace At

lemma mono (hu : At N u) {M : ℕ} (d : N ∣ M) : At M u :=
  at_iff.mpr (onFull_mono d (at_iff.mp hu))

lemma zero : At N (0 : V p) := ⟨0, 1, Rep.one, Horiz.one⟩

lemma add (hu : At N u) (hv : At N v) : At N (u+v) := by
  rw [at_iff, map_add]
  exact add_mem (at_iff.mp hu) (at_iff.mp hv)

lemma neg (hu : At N u) : At N (-u) := by
  rw [at_iff, map_neg]
  exact neg_mem (at_iff.mp hu)

lemma sub (hu : At N u) (hv : At N v) : At N (u-v) :=
  (sub_eq_add_neg u v).symm ▸ hu.add hv.neg

lemma nsmul (hu : At N u) (r : ℕ) : At N (r • u) := by
  rw [at_iff, map_nsmul]
  exact nsmul_mem (at_iff.mp hu) _

lemma smul (hu : At N u) (a : ℤ_[p]) : At N (a • u) := by
  obtain ⟨k, h⟩ := V.torsion u
  rw [Primary.smul_eq_residue a h]
  exact hu.nsmul _

end At

def stage (p : Primes) (N : ℕ) : Submodule ℤ_[p] (V p) where
  carrier := {w | At N w}
  zero_mem' := At.zero
  add_mem' := At.add
  smul_mem' := fun a _ h => At.smul h a

lemma mem_stage : u ∈ stage p N ↔ At N u := Iff.rfl

end OAI.NumberTheory.RankCircuits.XL.Analytic
