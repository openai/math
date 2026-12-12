module

public import OAI.NumberTheory.Transcendence.Deep.Gauss.AlgRel
public import OAI.NumberTheory.Transcendence.Deep.Gauss.Decay
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Cusp
import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-!
# Evaluation of a decaying cusp section

For a line over ℚ such that all regular functions have Laurent
expansions with coefficients tending p-adically to zero, and a
finite étale cover of it:

* Decaying subalgebra of sections on the formal punctured cusp,
  characterized coordinate-wise (in any frame/basis);
* Evaluation in the fiber over the completed Gauss field;
* Compatibility with multiplication matrices.

Also, for series with a bounded global denominator, decay after
rescaling.
-/

@[expose] public section
noncomputable section

open scoped LaurentSeries Polynomial
open TensorProduct Module

namespace LaurentSeries.HasDenom

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Deep Rat.AbsoluteValue

variable {k : Type} [Field k] [CharZero k] {s : k⸨X⸩}

theorem uniform_bound (hs : s.HasDenom) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v →
      ∀ i, v (s.coeff i) ≤ 1 / v d := by
  obtain ⟨d, hd, h⟩ := hs
  refine ⟨d, hd, fun v hv i ↦ ?_⟩
  rw [le_div_iff₀' (v.pos (by exact_mod_cast hd)), ← map_mul]
  exact Arith.abv_le_one_of_isIntegral hv (h i)

theorem bounded (hs : s.HasDenom) {v : AbsoluteValue k ℝ} (hv : IsNonarchimedean v) :
    LaurentBounded v s := by
  obtain ⟨d, _, h⟩ := hs.uniform_bound
  exact ⟨_, h v hv⟩

variable {s : ℚ⸨X⸩} (p : ℕ) [Fact p.Prime]

theorem bounded_padic (hs : s.HasDenom) : LaurentBounded (padic p) s :=
  hs.bounded (PX.padic_nonarch p)

theorem decays_rescale (hs : s.HasDenom) (u : ℚˣ) (hu : padic p u < 1) :
    PX.Decays p (rescale u s) :=
  (hs.bounded_padic p).rescale_decay u hu

end LaurentSeries.HasDenom

namespace OAI.NumberTheory.Transcendence.Deep.PX

open Curves

variable (p : ℕ) [Fact p.Prime] (L : Line ℚ)

/-- Condition that all regular functions have Laurent expansions with
coefficients tending p-adically to zero. -/
def DecaysLine : Prop :=
  ∀ r, Decays p (algebraMap L.R ℚ⸨X⸩ r)

theorem decaysLine_iff :
    DecaysLine p L ↔ Decays p (algebraMap ℚ[X] ℚ⸨X⸩ L.d)⁻¹ := by
  let e : L.R := IsLocalization.Away.invSelf L.d
  have he : algebraMap ℚ[X] L.R L.d * e = 1 := IsLocalization.Away.mul_invSelf L.d
  have he' := congrArg (algebraMap L.R ℚ⸨X⸩) he
  rw [map_mul, L.cusp_poly, map_one] at he'
  rw [inv_eq_of_mul_eq_one_right he']
  refine ⟨fun h ↦ h e, fun h r ↦ ?_⟩
  obtain ⟨n, f, hf⟩ := IsLocalization.Away.surj L.d r
  have : r = algebraMap ℚ[X] L.R f * e ^ n := by rw [← hf, mul_assoc, ← mul_pow, he, one_pow, mul_one]
  rw [this, map_mul, L.cusp_poly, map_pow]
  exact (decaying p).mul_mem (LaurentDecay.polynomial _ _) ((decaying p).pow_mem h _)

variable {p L}

theorem eval_line (h : DecaysLine p L) (r : L.R) :
    eval p (algebraMap L.R ℚ⸨X⸩ r) = algebraMap L.R (K p) r := by
  let i := (algebraMap L.R ℚ⸨X⸩).codRestrict (decaying p) h
  suffices (evalHom p).comp i = algebraMap L.R (K p) from DFunLike.congr_fun this r
  apply line_ext L
  change eval p (algebraMap L.R ℚ⸨X⸩ L.t) = _
  rw [L.cusp_t, eval_single, map_tk, zpow_one, Rat.cast_one, one_mul]

def evalRel (h : DecaysLine p L) : AlgRel L.R ℚ⸨X⸩ (K p) where
  rel s x := Decays p s ∧ eval p s = x
  add f g := ⟨f.1.add g.1, by rw [eval_add f.1 g.1, f.2, g.2]⟩
  mul f g := ⟨f.1.mul g.1, by rw [eval_mul f.1 g.1, f.2, g.2]⟩
  algebraMap r := ⟨h r, eval_line h r⟩

variable (p) {A : Cover L}

/-- Condition that a cusp section has decaying coefficients in
the default basis (independent of basis under DecaysLine). -/
def DecaysCusp (s : A.Cusp) : Prop :=
  ∀ i, Decays p (s.coord A.basis i)

/-- Evaluation of a cusp section; used on decaying sections. -/
def evalCusp (s : A.Cusp) : K p ⊗[L.R] A :=
  ∑ i, eval p (s.coord A.basis i) ⊗ₜ A.basis i

variable {p} (h : DecaysLine p L) {s t : A.Cusp} {x : K p ⊗[L.R] A}

theorem DecaysCusp.rel (hs : DecaysCusp p s) :
    ((evalRel h).tensor A).rel s (evalCusp p s) :=
  (evalRel h).tensor_of_repr A.basis _ (fun i ↦ ⟨hs i, rfl⟩)

theorem rel_evalCusp :
    ((evalRel h).tensor A).rel s x ↔ DecaysCusp p s ∧ evalCusp p s = x := by
  constructor
  · intro hx
    have hs : DecaysCusp p s := fun i ↦ ((evalRel h).repr A.basis hx i).1
    exact ⟨hs, (evalRel h).tensor_unique A.basis (fun _ _ _ f g ↦ f.2.symm.trans g.2) (hs.rel h) hx⟩
  · rintro ⟨hs, rfl⟩; exact hs.rel h

include h

section

variable {ι : Type*}

theorem DecaysCusp.coord (hs : DecaysCusp p s) (b : Basis ι L.R A) (i : ι) :
    Decays p (s.coord b i) :=
  ((evalRel h).repr b (hs.rel h) i).1

theorem eval_coord (hs : DecaysCusp p s) (b : Basis ι L.R A) (i : ι) :
    eval p (s.coord b i) = (b.baseChange (K p)).repr (evalCusp p s) i :=
  ((evalRel h).repr b (hs.rel h) i).2

variable [Fintype ι]

theorem decaysCusp_iff (b : Basis ι L.R A) :
    DecaysCusp p s ↔ ∀ i, Decays p (s.coord b i) :=
  ⟨fun hs ↦ hs.coord h b, fun hs ↦
    ((rel_evalCusp h).mp ((evalRel h).tensor_of_repr b _ (fun i ↦ ⟨hs i, rfl⟩))).1⟩

theorem evalCusp_eq (hs : DecaysCusp p s) (b : Basis ι L.R A) :
    evalCusp p s = ∑ i, eval p (s.coord b i) ⊗ₜ b i := by
  simp_rw [eval_coord h hs]
  exact (AlgRel.sum_tmul_repr _ _).symm

variable [DecidableEq ι]

open Cover.Cusp (mulMat)

theorem DecaysCusp.mulMat (hs : DecaysCusp p s) (b : Basis ι L.R A) (i j : ι) :
    Decays p (mulMat b s i j) :=
  ((evalRel h).leftMulMatrix b (hs.rel h) i j).1

theorem eval_mulMat (hs : DecaysCusp p s) (b : Basis ι L.R A) (i j : ι) :
    eval p (mulMat b s i j) =
      Algebra.leftMulMatrix (b.baseChange (K p)) (evalCusp p s) i j :=
  ((evalRel h).leftMulMatrix b (hs.rel h) i j).2

end

theorem DecaysCusp.tmul {f : ℚ⸨X⸩} (hf : Decays p f) (a : A) :
    DecaysCusp p (f ⊗ₜ[L.R] a) :=
  ((rel_evalCusp h).mp ((evalRel h).tensor_tmul ⟨hf, rfl⟩ a)).1

theorem evalCusp_tmul {f : ℚ⸨X⸩} (hf : Decays p f) (a : A) :
    evalCusp p (f ⊗ₜ[L.R] a) = eval p f ⊗ₜ a :=
  ((rel_evalCusp h).mp ((evalRel h).tensor_tmul ⟨hf, rfl⟩ a)).2

theorem DecaysCusp.cusp (a : A) : DecaysCusp p (A.cusp a) :=
  tmul h (LaurentDecay.one _) a

theorem evalCusp_cusp (a : A) : evalCusp p (A.cusp a) = 1 ⊗ₜ a := by
  exact (evalCusp_tmul h (LaurentDecay.one _) a).trans (by rw [eval_one])

theorem DecaysCusp.zero : DecaysCusp p (0 : A.Cusp) :=
  ((rel_evalCusp h).mp (((evalRel h).tensor A).zero)).1

theorem evalCusp_zero :
    evalCusp p (0 : A.Cusp) = 0 :=
  ((rel_evalCusp h).mp (((evalRel h).tensor A).zero)).2

theorem DecaysCusp.one : DecaysCusp p (1 : A.Cusp) :=
  ((rel_evalCusp h).mp (((evalRel h).tensor A).one)).1

theorem evalCusp_one :
    evalCusp p (1 : A.Cusp) = 1 :=
  ((rel_evalCusp h).mp (((evalRel h).tensor A).one)).2

theorem DecaysCusp.add (hs : DecaysCusp p s) (ht : DecaysCusp p t) : DecaysCusp p (s + t) :=
  ((rel_evalCusp h).mp (((evalRel h).tensor A).add (hs.rel h) (ht.rel h))).1

theorem evalCusp_add (hs : DecaysCusp p s) (ht : DecaysCusp p t) :
    evalCusp p (s + t) = evalCusp p s + evalCusp p t :=
  ((rel_evalCusp h).mp (((evalRel h).tensor A).add (hs.rel h) (ht.rel h))).2

theorem DecaysCusp.mul (hs : DecaysCusp p s) (ht : DecaysCusp p t) : DecaysCusp p (s * t) :=
  ((rel_evalCusp h).mp (((evalRel h).tensor A).mul (hs.rel h) (ht.rel h))).1

theorem evalCusp_mul (hs : DecaysCusp p s) (ht : DecaysCusp p t) :
    evalCusp p (s * t) = evalCusp p s * evalCusp p t :=
  ((rel_evalCusp h).mp (((evalRel h).tensor A).mul (hs.rel h) (ht.rel h))).2

variable (A) in
/-- Decaying sections as a subalgebra. -/
def decayingCusp : Subalgebra L.R A.Cusp where
  carrier := {s | DecaysCusp p s}
  add_mem' := DecaysCusp.add h
  mul_mem' := DecaysCusp.mul h
  algebraMap_mem' r := ((rel_evalCusp h).mp (((evalRel h).tensor A).algebraMap r)).1

theorem mem_decayingCusp : s ∈ decayingCusp A h ↔ DecaysCusp p s := Iff.rfl

variable (A) in
/-- Evaluation as an algebra homomorphism. -/
def evalCuspHom : decayingCusp A h →ₐ[L.R] K p ⊗[L.R] A where
  toFun s := evalCusp p s
  map_add' s t := evalCusp_add h s.prop t.prop
  map_mul' s t := evalCusp_mul h s.prop t.prop
  map_zero' := evalCusp_zero h
  map_one' := evalCusp_one h
  commutes' r := ((rel_evalCusp h).mp (((evalRel h).tensor A).algebraMap r)).2

@[simp] theorem evalCuspHom_apply (s : decayingCusp A h) :
    evalCuspHom A h s = evalCusp p s := rfl

theorem evalCusp_inj (hs : DecaysCusp p s) (ht : DecaysCusp p t) :
    evalCusp p s = evalCusp p t ↔ s = t := by
  refine ⟨fun e ↦ (A.basis.baseChange ℚ⸨X⸩).repr.injective (Finsupp.ext fun i ↦ ?_), congrArg _⟩
  apply (eval_inj (hs i) (ht i)).mp
  rw [eval_coord h hs, eval_coord h ht, e]

end OAI.NumberTheory.Transcendence.Deep.PX
