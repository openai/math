module

public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Augment
public import OAI.NumberTheory.Transcendence.Deep.Integral.Roots

/-!
# Compatible root sequences

Basic API analogous to `Cyclo`, for roots of arbitrary elements.
Bundle the whole sequence including index zero; typically impose
the initial value as a separate hypothesis `x.z 0 = a`.

`x.teich L N`: Teichmüller value in PD.
`x.restrict V h`: valued in a valuation ring assuming `x.z 0 ∈ V`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

/-- Inverse-limit sequence under p-th power. -/
structure RootSeq (p : ℕ) (R : Type*) [CommRing R] where
  z : ℕ → R
  compat (n : ℕ) : z (n+1) ^ p = z n

variable {p : ℕ} {R S : Type*} [CommRing R] [CommRing S]

def Cyclo.seq (e : Cyclo p R) : RootSeq p R := ⟨e.z, e.compat⟩

@[simp] theorem Cyclo.seq_z (e : Cyclo p R) : e.seq.z = e.z := rfl

namespace RootSeq

variable (x y : RootSeq p R) (f : R →+* S)

theorem z_injective : Function.Injective (z (p := p) (R := R)) := by
  rintro ⟨x,_⟩ ⟨y,_⟩ rfl
  rfl

@[ext] theorem ext {x y : RootSeq p R} (h : ∀ n, x.z n = y.z n) : x = y :=
  z_injective (funext h)

theorem z_add_pow (i j : ℕ) : x.z (i+j) ^ (p^j) = x.z i := by
  induction j with
  | zero => simp
  | succ j ih => rw [← add_assoc, pow_succ', pow_mul, x.compat, ih]

theorem z_pow (i : ℕ) : x.z i ^ (p^i) = x.z 0 := by simpa using x.z_add_pow 0 i

theorem eq_of_le {x y : RootSeq p R} {i j : ℕ} (h : i ≤ j) (h' : x.z j = y.z j) :
    x.z i = y.z i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← x.z_add_pow i j, h', y.z_add_pow]

def map : RootSeq p S where
  z n := f (x.z n)
  compat n := by rw [← map_pow, x.compat]

@[simp] theorem map_z (n) : (x.map f).z n = f (x.z n) := rfl

theorem map_injective (h : Function.Injective f) :
    Function.Injective (fun x : RootSeq p R ↦ x.map f) :=
  fun _ _ hh ↦ ext fun _ ↦ h (congrFun (congrArg z hh) _)

instance : One (RootSeq p R) := ⟨⟨fun _ ↦ 1, fun _ ↦ one_pow _⟩⟩
instance : Mul (RootSeq p R) :=
  ⟨fun x y ↦ ⟨fun n ↦ x.z n * y.z n, fun n ↦ by rw [mul_pow, x.compat, y.compat]⟩⟩
instance : Pow (RootSeq p R) ℕ :=
  ⟨fun x i ↦ ⟨fun n ↦ x.z n ^ i, fun n ↦ by rw [pow_right_comm, x.compat]⟩⟩

instance : CommMonoid (RootSeq p R) :=
  Function.Injective.commMonoid z z_injective rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] theorem one_z (n) : (1 : RootSeq p R).z n = 1 := rfl
@[simp] theorem mul_z (n) : (x * y).z n = x.z n * y.z n := rfl
@[simp] theorem pow_z (i n : ℕ) : (x^i).z n = x.z n ^ i := rfl

theorem one_map : (1 : RootSeq p R).map f = 1 := ext fun _ ↦ map_one _
theorem mul_map : (x*y).map f = x.map f * y.map f := ext fun _ ↦ map_mul _ _ _
theorem pow_map (i : ℕ) : (x^i).map f = x.map f ^ i := ext fun _ ↦ map_pow _ _ _

def shift (k : ℕ) : RootSeq p R where
  z n := x.z (k+n)
  compat n := by rw [← add_assoc, x.compat]

@[simp] theorem shift_z (k n) : (x.shift k).z n = x.z (k+n) := rfl

theorem shift_pow (k : ℕ) : x.shift k ^ (p^k) = x :=
  ext fun n ↦ by rw [pow_z, shift_z, add_comm, x.z_add_pow]

theorem exists_of_surjective (h : Function.Surjective (· ^ p : R → R)) (a : R) :
    ∃ x : RootSeq p R, x.z 0 = a := by
  choose g hg using h
  exact ⟨⟨fun n ↦ g^[n] a, fun n ↦ by rw [Function.iterate_succ_apply']; apply hg⟩, rfl⟩

section Field

variable {K E : Type*} [Field K] [Field E]

instance : Inv (RootSeq p K) :=
  ⟨fun v ↦ ⟨fun n ↦ (v.z n)⁻¹, fun n ↦ by rw [inv_pow, v.compat]⟩⟩

instance : InvolutiveInv (RootSeq p K) :=
  Function.Injective.involutiveInv z z_injective (fun _ ↦ rfl)

variable (v : RootSeq p K)

@[simp] theorem inv_z (n) : v⁻¹.z n = (v.z n)⁻¹ := rfl

theorem inv_map (g : K →+* E) : v⁻¹.map g = (v.map g)⁻¹ :=
  ext fun _ ↦ map_inv₀ _ _

variable [NeZero p]

theorem z_ne (n : ℕ) : v.z n ≠ 0 ↔ v.z 0 ≠ 0 := by
  calc
    _ ↔ v.z n ^ (p^n) ≠ 0 := by simp [NeZero.ne p]
    _ ↔ _ := by rw [v.z_pow]

theorem mul_inv (h : v.z 0 ≠ 0) : v * v⁻¹ = 1 :=
  ext fun n ↦ mul_inv_cancel₀ ((v.z_ne n).mpr h)

theorem exists_field (p : ℕ) [NeZero p] [IsAlgClosed K] (a : K) :
    ∃ x : RootSeq p K, x.z 0 = a :=
  exists_of_surjective (fun b ↦ IsAlgClosed.exists_pow_nat_eq b (NeZero.pos p)) a

theorem z_mem (V : ValuationSubring K) (h : v.z 0 ∈ V) (n : ℕ) : v.z n ∈ V := by
  rw [← V.valuation_le_one_iff, ← pow_le_pow_iff_left₀ zero_le zero_le_one
    (NeZero.ne (p^n)), ← map_pow, v.z_pow, one_pow, V.valuation_le_one_iff]
  exact h

def restrict (V : ValuationSubring K) (h : v.z 0 ∈ V) : RootSeq p V where
  z n := ⟨_, v.z_mem V h n⟩
  compat n := Subtype.ext (v.compat n)

@[simp] theorem restrict_z (V : ValuationSubring K) (h : v.z 0 ∈ V) (n : ℕ) :
    ((v.restrict V h).z n : K) = v.z n := rfl

theorem descends [IsAlgClosed E] (g : E →+* K) {a : E} (h : v.z 0 = g a) :
    ∃ x : RootSeq p E, x.z 0 = a ∧ x.map g = v := by
  let := g.toAlgebra
  have ha : IsAIC E := (IsAIC.iff_isAlgClosed E).mpr inferInstance
  choose y hy using fun n ↦ ha.range_integral (x := v.z n)
    (IsIntegral.of_pow (NeZero.pos (p^n)) (by rw [v.z_pow, h]; exact isIntegral_algebraMap))
  change ∀ n, g (y n) = _ at hy
  exact ⟨⟨y, fun n ↦ g.injective (by rw [map_pow, hy, hy, v.compat])⟩,
    g.injective ((hy _).trans h), ext hy⟩

end Field

variable [Fact p.Prime]

def tilt : Tilt p R := Tilt.tilt x.z x.compat

theorem at_tilt (n) : Tilt.atN n x.tilt = Red.of p R (x.z n) :=
  Tilt.at_tilt ..

@[simp] theorem tilt_one : (1 : RootSeq p R).tilt = 1 :=
  Tilt.ext fun n ↦ by rw [at_tilt, one_z, map_one, map_one]

@[simp] theorem tilt_mul : (x*y).tilt = x.tilt * y.tilt :=
  Tilt.ext fun n ↦ by rw [at_tilt, mul_z, map_mul, map_mul, at_tilt, at_tilt]

theorem tilt_shift (k) : (x.shift k).tilt = Tilt.shift k x.tilt :=
  Tilt.ext fun n ↦ by rw [at_tilt, Tilt.at_shift, at_tilt, shift_z]

theorem map_tilt : Tilt.map p f x.tilt = (x.map f).tilt :=
  Tilt.ext fun n ↦ by rw [Tilt.at_map, at_tilt, Red.map_of, at_tilt, map_z]

theorem θ_tilt :
    Ainf.θ (Ainf.teich x.tilt) = PadicFinish.of p R (x.z 0) := by
  simpa [tilt, Tilt.shift_zero] using Ainf.θ_roots x.z x.compat 0

variable [FontaineBase p R] [FontaineBase p S] (L N : ℕ∞)

def teich : PD p R L N := PD.of L N (Ainf.teich x.tilt)

@[simp] theorem teich_one : (1 : RootSeq p R).teich L N = 1 := by simp [teich]

@[simp] theorem teich_mul : (x*y).teich L N = x.teich L N * y.teich L N := by
  simp [teich]

@[simp] theorem teich_pow (i : ℕ) : (x^i).teich L N = x.teich L N ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, teich_mul, ih, pow_succ]

theorem map_teich : PD.map p L N f (x.teich L N) = (x.map f).teich L N := by
  rw [teich, teich, PD.map_of, Ainf.map_teich, map_tilt]

variable {L N}

theorem lower_teich {L' N' : ℕ∞} (hl : L' ≤ L) (hn : N' ≤ N) :
    PD.lower hl hn (x.teich L N) = x.teich L' N' :=
  PD.lower_of ..

theorem proj_teich (n : ℕ) : PD.proj n (x.teich L ⊤) = x.teich L n :=
  lower_teich ..

theorem θ_teich (hl : 0 < L) :
    PD.θ hl (x.teich L ⊤) = PadicFinish.of p R (x.z 0) := by
  rw [teich, PD.θ_of, θ_tilt]

theorem θmod_teich (hl : 0 < L) (n : ℕ) :
    PD.θmod hl n (x.teich L n) = Red.of (p^n) R (x.z 0) := by
  rw [teich, PD.θmod_of, Ainf.θmod_eq, θ_tilt, PadicFinish.mod_of]

theorem θ₀_teich (hl : 0 < L) (hn : 0 < N) :
    PD.θ₀ hl hn (x.teich L N) = Red.of p R (x.z 0) := by
  rw [teich, PD.θ₀_of, Ainf.θ₀_eq, θ_tilt, PadicFinish.mod₀_of]

theorem teich_eq_tau {k : ℕ} (h : N ≤ k) :
    x.teich L N = PD.tau L h (Red.of p R (x.z k)) := by
  rw [teich, ← at_tilt, PD.tau_at]

theorem teich_eq_of_eq {x y : RootSeq p R} {n : ℕ} (h : x.z n = y.z n) :
    x.teich L n = y.teich L n := by
  rw [teich_eq_tau _ le_rfl, h, teich_eq_tau _ le_rfl]

theorem dvd_teich_sub {x y : RootSeq p R} {n : ℕ} (h : x.z n = y.z n) :
    (p : PD p R L ⊤)^n ∣ x.teich L ⊤ - y.teich L ⊤ := by
  rw [← PD.proj_eq, proj_teich, proj_teich]
  exact teich_eq_of_eq h

end RootSeq

/-- Valuation ring Fontaine base. -/
instance (priority := low) {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (V : ValuationSubring K) [Fact p.Prime] : FontaineBase p V :=
  fontaineBase_valuation V (NeZero.ne _)

end OAI.NumberTheory.Transcendence.Deep
