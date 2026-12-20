module

public import OAI.NumberTheory.RankCircuits.XL.EC.Rig

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open North Gal
open Nat (Primes)

scoped instance : Fact (Nat.Prime 5) := ⟨by decide⟩

namespace Squid

variable {p : Primes} {r : GRes p} {g h : GQ}

/-- A dinky Clifford theory argument. If tr(g) ≠ 0, the matrix for h is in
the span of gh and g⁻¹h. Thus we may be able to move out of the determinant-1
subgroup span (i.e. show it contains more group elements than expected). -/
lemma swim {S : Submodule (ZMod p) (Mat (ZMod p))} (tg : r.tr g ≠ 0)
    (a : r.rho (g*h) ∈ S) (b : r.rho (g⁻¹*h) ∈ S) : r.rho h ∈ S := by
  rw [show g*h = g^2*(g⁻¹*h) by group, map_mul, map_pow, Lode.Two.sq,
      sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, ← map_mul,
      mul_inv_cancel_left] at a
  apply (S.smul_mem_iff tg).mp
  simpa only [Resid.tr, sub_add_cancel] using S.add_mem a (S.smul_mem (r.rho g).det b)

def sump (r : GRes p) := Submodule.span (ZMod p) (r.rho '' {g | cycl₁ p g = 1})

lemma fills (i : r.Irred) (f : ∀ h, r.rho h ∈ sump r) : r.Adequate := by
  refine top_unique (i.ge.trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨h,rfl⟩
  exact f h

lemma into (r : GRes p) (e : cycl₁ p h = 1) : r.rho h ∈ sump r :=
  Submodule.subset_span ⟨h,e,rfl⟩

lemma unit_cases {x : (ZMod p)ˣ} (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have : (x : ZMod p) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val,h]; rfl
  exact (sq_eq_one_iff.mp this).imp Units.ext Units.ext

lemma cross_half (tg : r.tr g ≠ 0) (ng : cycl₁ p g = -1)
    (s : (cycl₁ p h)^2 = 1) : r.rho h ∈ sump r := by
  rcases unit_cases s with e|e
  · exact into r e
  exact swim tg (into r (by simp [ng,e])) (into r (by simp [ng,e]))

/-- A global fixed coordinate axis. -/
def Axial (r : GRes p) :=
  (∀ g, r.rho g 0 1 = 0) ∨ (∀ g, r.rho g 1 0 = 0)

lemma axial (hp : 3 ≤ p.val) (fr : Framed r) (i : ¬ r.Irred) : Axial r := by
  unfold Axial; by_contra! h
  exact i (fr.irred hp h.1 h.2)

lemma reflect (fr : Framed r) (g : GQ) :
    r.tr (conjInf * g) = r.rho g 0 0 - r.rho g 1 1 := by
  rw [Resid.tr, Matrix.trace_fin_two, map_mul, fr.eqn, Matrix.diagonal_mul, Matrix.diagonal_mul]
  simp [tone, sub_eq_add_neg]

def Diag {R : Type*} [Zero R] (M : Mat R) := M 0 1 = 0 ∧ M 1 0 = 0
def Anti {R : Type*} [Zero R] (M : Mat R) := M 0 0 = 0 ∧ M 1 1 = 0

lemma z3sq (x : ZMod p3) : x ≠ 0 → x ^ 2 = 1 := by
  revert x; change ∀ x : ZMod 3, _; decide

lemma z3unit (x : (ZMod p3)ˣ) : x ^ 2 = 1 := Units.ext (z3sq _ x.ne_zero)

section Three
variable {r : GRes p3} (fr : Framed r) (bad : ¬r.Adequate) (i : r.Irred)
include fr bad i

lemma diag_rel (g : GQ) : r.rho g 0 0 = (cycl₁ p3 g : ZMod p3) * r.rho g 1 1 := by
  have tr (h) (n : cycl₁ p3 h = -1) : r.tr h = 0 := by
    by_contra e
    exact bad (fills i (fun k => cross_half e n (z3unit _)))
  rcases unit_cases (z3unit (cycl₁ p3 g)) with e|e
  · rw [e,Units.val_one,one_mul, ← sub_eq_zero, ← reflect fr]
    exact tr _ (by rw [map_mul,e,mul_one,cycl₁_conjInf])
  · rw [e,Units.val_neg,Units.val_one,neg_one_mul, ← add_eq_zero_iff_eq_neg]
    rw [← Matrix.trace_fin_two]
    exact tr _ e

lemma side_rel (g : GQ) : r.rho g 0 1 = 0 ↔ r.rho g 1 0 = 0 := by
  obtain ⟨h,b,c⟩ := Frames.both i
  have a := diag_rel fr bad i (g*h)
  rw [map_mul, map_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two, diag_rel fr bad i, diag_rel fr bad i] at a
  have e : r.rho g 0 1 * r.rho h 1 0 =
      (cycl₁ p3 g : ZMod p3) * (cycl₁ p3 h : ZMod p3) * (r.rho g 1 0 * r.rho h 0 1) := by
    linear_combination a
  simpa [b,c] using (congrArg (· = 0) e).to_iff

theorem three (g : GQ) : Diag (r.rho g) ∨ Anti (r.rho g) := by
  by_cases h : r.rho g 1 1 = 0
  · exact .inr ⟨by rw [diag_rel fr bad i,h,mul_zero],h⟩
  have d := r.det_rho g
  rw [Matrix.det_fin_two,diag_rel fr bad i,mul_assoc,← pow_two,z3sq _ h] at d
  simp [side_rel fr bad i] at d
  exact .inl ⟨(side_rel fr bad i g).mpr d,d⟩

end Three

lemma nd (r : GRes p) (g) : (r.rho g).det ≠ 0 := by
  rw [r.det_rho]; exact Units.ne_zero _

/-- Quadratic character mod five. -/
def amber : GQ →* (ZMod p5)ˣ := cycl₁ p5 ^ 2

lemma amber_cases (g) : amber g = 1 ∨ amber g = -1 := by
  have h : ∀ x : ZMod 5, x ≠ 0 → (x^2)^2 = 1 := by decide
  exact unit_cases (Units.ext (h _ (cycl₁ p5 g).ne_zero))

lemma amber_conj : amber conjInf = 1 := by
  change (cycl₁ p5 conjInf)^2 = 1
  rw [cycl₁_conjInf]; simp

section Five
variable {r : GRes p5}

/-- Given an element of nonsquare determinant, some element
of determinant -1 has nonzero trace. -/
lemma jumpHalf (fr : Framed r) (i : r.Irred) (hg : amber g = -1) :
    ∃ h, cycl₁ p5 h = -1 ∧ r.tr h ≠ 0 := by
  by_contra! lost
  have tr (x : GQ) (hx : amber x = -1) :
      r.tr x ^ 2 - 2*(r.rho x).det = 0 := by
    have e := lost (x^2) (by rw [map_pow]; exact hx)
    rwa [Resid.tr,map_pow,Lode.Two.tr_sq] at e
  have tri (x : GQ) (hx : amber x = -1) :
      r.rho x 0 1 * r.rho x 1 0 = 0 := by
    have u := tr x hx
    have v := tr (conjInf*x) (by rw [map_mul,amber_conj,one_mul,hx])
    rw [Resid.tr,Matrix.trace_fin_two,Matrix.det_fin_two] at u
    rw [reflect fr,map_mul,Matrix.det_mul,fr, Frames.det_sign, Matrix.det_fin_two] at v
    refine (mul_eq_zero.mp (show (4:ZMod p5) * _ = 0 from ?_)).resolve_left (by decide)
    linear_combination u-v
  obtain ⟨f,b,c⟩ := Frames.both i
  have sides := mul_ne_zero b c
  have hf := (amber_cases f).resolve_right (fun n => sides (tri f n))
  have u := tri (g*f) (by rw [map_mul,hg,hf,mul_one])
  have v := tri (g*(conjInf*f)) (by rw [map_mul,map_mul,amber_conj,hg,hf,one_mul,mul_one])
  rw [map_mul, Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_two] at u v
  rw [map_mul,fr.eqn] at v
  simp [Matrix.diagonal_mul,tone,-mul_eq_zero] at v
  apply mul_ne_zero (mul_ne_zero (show (2:ZMod p5) ≠ 0 from by decide) (nd r g)) sides
  rw [Matrix.det_fin_two,tri g hg]
  linear_combination u - v - 2 * (r.rho f 0 0) * (r.rho f 1 1) * tri g hg

variable (fr : Framed r) (bad : ¬r.Adequate) (i : r.Irred)
include fr bad i

lemma pale (hg : amber g = -1) : r.tr g = 0 := by
  by_contra ne
  obtain ⟨f,n,t⟩ := jumpHalf fr i hg
  have s (h : GQ) (hh : amber h = 1) : r.rho h ∈ sump r := cross_half t n hh
  refine bad (fills i (fun h => ?_))
  rcases amber_cases h with e|e
  · exact s h e
  exact swim ne (s _ (by simp [hg,e])) (s _ (by simp [hg,e]))

theorem fiveNeg (hg : amber g = -1) : Anti (r.rho g) := by
  have t := pale fr bad i hg
  have v := pale fr bad i (g := conjInf*g) (by rw [map_mul,amber_conj,one_mul,hg])
  rw [Resid.tr,Matrix.trace_fin_two] at t
  rw [reflect fr] at v
  have e : r.rho g 0 0 = r.rho g 1 1 := sub_eq_zero.mp v
  rw [e,← two_mul] at t
  have z := (mul_eq_zero.mp t).resolve_left (by decide)
  exact ⟨e.trans z,z⟩

theorem fivePos (hg : amber g = -1) (hh : amber h = 1) : Diag (r.rho h) := by
  obtain ⟨a,d⟩ := fiveNeg fr bad i hg
  have e := fiveNeg fr bad i (g := g*h) (by rw [map_mul, hg, hh, mul_one])
  have n := nd r g
  simp [Matrix.det_fin_two,a] at n
  simpa [map_mul,Diag,Matrix.mul_apply,Fin.sum_univ_two,a,d,n] using e.symm

end Five
end Squid
