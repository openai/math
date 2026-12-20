module

public import OAI.NumberTheory.ShaFiniteness.Jets.Pullback
public import OAI.NumberTheory.ShaFiniteness.Jets.Jet

/-! # Maps from the local ring -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC FF Polynomial

variable {E : Geo} {P Q : Pt} {f g : FF E} {n : ℕ}
variable {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

lemma FF.algebraMap_eq : algebraMap ℂ (FF E) = constant := rfl

lemma FF.poly_local (hf : f.Reg P) (p : ℂ[X]) :
    (aeval (⟨f,hf⟩ : localRing E P) p).val = aeval f p :=
  (aeval_algHom_apply (localRing E P).val ..).symm

lemma FF.Van.poly (hf : f.Reg P) (p : ℂ[X]) : (aeval f p).Reg P :=
  (poly_local hf p) ▸ (aeval (⟨f,hf⟩ : localRing E P) p).property

/-- `ℂ`-algebra hom on the local ring, extended by zero at poles. -/
structure Read (E : Geo) (P : Pt) (R : Type*) [CommRing R] [Algebra ℂ R] where
  get : FF E → R
  pole {f : FF E} : ¬ f.Reg P → get f = 0
  const (c) : get (constant c) = algebraMap ℂ R c
  add {f g : FF E} : f.Reg P → g.Reg P → get (f + g) = get f + get g
  mul {f g : FF E} : f.Reg P → g.Reg P → get (f * g) = get f * get g

namespace Read

variable (A : Read E P R)

@[ext]
lemma ext {A B : Read E P R} (h : ∀ f : FF E, f.Reg P → A.get f = B.get f) : A = B := by
  classical
  have e : A.get = B.get := funext fun f =>
    if hf : f.Reg P then h f hf else (A.pole hf).trans (B.pole hf).symm
  cases A; cases B; congr

lemma get_eq {A B : Read E P R} (h : A = B) (f) : A.get f = B.get f :=
  congrArg (·.get f) h

@[simp] lemma zero : A.get 0 = 0 := by simpa using A.const 0
@[simp] lemma one : A.get 1 = 1 := by simpa using A.const 1

def hom : localRing E P →ₐ[ℂ] R where
  toFun f := A.get f.val
  map_mul' f g := A.mul f.property g.property
  map_one' := A.one
  map_add' f g := A.add f.property g.property
  map_zero' := A.zero
  commutes' := A.const

lemma sub (hf : f.Reg P) (hg : g.Reg P) :
    A.get (f - g) = A.get f - A.get g :=
  map_sub A.hom ⟨_,hf⟩ ⟨_,hg⟩

lemma smul (hf : f.Reg P) (c : ℂ) :
    A.get (c • f) = c • A.get f :=
  map_smul A.hom c ⟨_,hf⟩

lemma pow (hf : f.Reg P) (n : ℕ) :
    A.get (f ^ n) = A.get f ^ n := map_pow A.hom ⟨_,hf⟩ n

lemma unit (hf : f.Jump P 0) : IsUnit (A.get f) :=
  IsUnit.of_mul_eq_one (A.get f⁻¹) (by
    rw [← A.mul hf.reg (hf.inv.congr (by decide)).reg, mul_inv_cancel₀ hf.ne, A.one])

lemma poly (hf : f.Reg P) (p : ℂ[X]) :
    A.get (aeval f p) = aeval (A.get f) p := by
  rw [← poly_local hf]
  exact (aeval_algHom_apply A.hom ..).symm

lemma sum {ι : Type*} {s : Finset ι} {f : ι → FF E}
    (hf : ∀ i ∈ s, (f i).Reg P) :
    A.get (∑ i ∈ s, f i) = ∑ i ∈ s, A.get (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert h, Finset.sum_insert h, A.add hf.1 (van_sum hf.2), ih hf.2]

def post (φ : R →ₐ[ℂ] S) : Read E P S where
  get f := φ (A.get f)
  pole hf := by rw [A.pole hf, map_zero]
  const c := by rw [A.const, φ.commutes]
  add hf hg := by rw [A.add hf hg, map_add]
  mul hf hg := by rw [A.mul hf hg, map_mul]

@[simp] lemma post_get (φ : R →ₐ[ℂ] S) (f) :
    (A.post φ).get f = φ (A.get f) := rfl

def here (E : Geo) (P) : Read E P ℂ where
  get f := f.eval P
  pole := eval_pole
  const c := eval_constant P c
  add := eval_add
  mul := eval_mul

@[simp] lemma here_get (f : FF E) (P) : (here E P).get f = f.eval P := rfl

def constantAt (E : Geo) (P) (R : Type*) [CommRing R] [Algebra ℂ R] :
    Read E P R := (here E P).post (Algebra.ofId _ _)

@[simp] lemma constantAt_get (f : FF E) :
    (constantAt E P R).get f = algebraMap ℂ R (f.eval P) := rfl

lemma to_eval (A : Read E P ℂ) (f : FF E) : A.get f = f.eval P := by
  by_cases hf : f.Reg P
  · by_contra e
    have hu : (constant (A.get f) - f).Jump P 0 := by
      rwa [jump_zero_iff, eval_sub (reg_constant ..) hf, eval_constant, sub_ne_zero]
    exact (A.unit hu).ne_zero (by rw [A.sub (reg_constant ..) hf, A.const]; simp)
  rw [A.pole hf, eval_pole hf]

@[simp] lemma cf_zero [NeZero n] (A : Read E P (Jet n ℂ)) (f : FF E) :
    Jet.cf 0 (A.get f) = f.eval P := by
  rw [← Jet.augmentation_eq]
  exact (A.post { __ := Jet.augmentation n
                  commutes' := Jet.augmentation_con n }).to_eval _

lemma nil (A : Read E P (Jet n ℂ)) (hf : f.Van P 1) :
    (A.get f) ^ n = 0 := by
  rcases eq_zero_or_neZero n with rfl | h
  · exact Jet.ext (fun i => Fin.elim0 i)
  apply Jet.pow_nil
  rw [Jet.ind_dvd, cf_zero, hf.eval_eq]

/-- View as based at another point, by translation. -/
def atPoint (Q : Pt) : Read E Q R where
  get f := A.get (shift (Q-P) f)
  pole hf := A.pole (by simpa)
  const c := by rw [map_constant, A.const]
  add hf hg := by rw [map_add]; exact A.add (by simpa) (by simpa)
  mul hf hg := by rw [map_mul]; exact A.mul (by simpa) (by simpa)

lemma atPoint_get (Q) (f) : (A.atPoint Q).get f = A.get (shift (Q-P) f) := rfl

@[simp] lemma atPoint_self : A.atPoint P = A := by ext; simp [atPoint_get]

@[simp] lemma atPoint_atPoint (Q T) : (A.atPoint Q).atPoint T = A.atPoint T := by
  ext; simp [atPoint_get, shift_shift]

@[simp] lemma constantAt_atPoint (Q) :
    (constantAt E P R).atPoint Q = constantAt E Q R := by
  ext; simp [atPoint_get]

end Read

lemma FF.eval_poly (hf : f.Reg P) (p : ℂ[X]) :
    (aeval f p).eval P = p.eval (f.eval P) :=
  (Read.here E P).poly hf p

end OAI.NumberTheory.ShaFiniteness.Jets
