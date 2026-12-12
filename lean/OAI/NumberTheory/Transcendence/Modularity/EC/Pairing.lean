module

public import OAI.NumberTheory.Transcendence.Modularity.EC.Chord
public import OAI.NumberTheory.Transcendence.Modularity.EC.Torsion
import OAI.NumberTheory.Transcendence.Modularity.EC.KernelCalc

/-!
# Pairing identities from divisors

Over algebraically closed fields, including compatibility between
levels. The arguments up to here don't require the level invertible.
-/

@[expose] public section
noncomputable section

open Finset Filter

namespace OAI.NumberTheory.Transcendence.Modularity.EC.Pairing

variable {k : Type} [Field k] {E F : EC k}
section
variable (P Q : E.Pt)

def shift : (E.Pt → ℤ) →+ E.Pt → ℤ where
  toFun s R := s (R+P)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma shift_atom (Q) : shift P (atom Q) = atom (Q-P) := by
  funext R
  change atom Q (R+P) = _
  classical
  unfold atom
  exact if_congr eq_sub_iff_add_eq.symm rfl rfl

def D := shift P (atom 0) - atom 0

lemma D_eq : D P = atom (-P) - atom 0 := by rw [D, shift_atom, zero_sub]

lemma D_zero : D (0 : E.Pt) = 0 := by simp [D_eq]

lemma D_add : D (P+Q) = D P + shift P (D Q) := by
  have e : shift (P+Q) (atom 0) = shift P (shift Q (atom 0)) :=
    funext fun _ => congrArg (atom 0) (add_assoc ..).symm
  unfold D
  rw [e,map_sub]
  abel

lemma D_symm : shift P (D Q) - D Q = shift Q (D P) - D P := by
  have e : D P + shift P (D Q) = D Q + shift Q (D P) := by rw [← D_add, ← D_add, add_comm]
  rw [sub_eq_sub_iff_add_eq_add, add_comm]
  exact e.trans (add_comm ..)


def B := (exists_chord (-P) (-Q)).choose

lemma B_div : divisor (B P Q) = D P + D Q - D (P+Q) := by
  rw [B,(exists_chord ..).choose_spec.2,D_eq,D_eq,D_eq,neg_add]
  abel

lemma B_div' : divisor (B P Q) = D Q - shift P (D Q) := by
  rw [B_div,D_add]; abel

def chordFn (n : ℕ) : E.FK := ∑ i ∈ range n, B P (i • P)

lemma chordFn_val (n) : Values (chordFn P n) (E.weilFn n P) := by
  unfold chordFn weilFn
  induction n with
  | zero => simp; exact Values.zero
  | succ n ih =>
    simp only [sum_range_succ, prod_range_succ]
    refine ih.add ?_
    simp only [smul_neg]
    exact (exists_chord ..).choose_spec.1

lemma chordFn_div (n) : divisor (chordFn P n) = n • D P - D (n • P) := by
  unfold chordFn
  induction n with
  | zero => simp [D_zero]
  | succ n ih =>
    rw [sum_range_succ,map_add,ih,B_div,succ_nsmul,succ_nsmul,add_comm P]
    abel


variable [IsAlgClosed k]

lemma shift_div (g : E.FK) : divisor (τ P g) = shift P (divisor g) :=
  funext fun _ => divisor_τ ..

def diff : E.FK →+ E.FK := τ P - AddMonoidHom.id _

lemma diff_eq (g : E.FK) : diff P g = τ P g - g := rfl

lemma diff_zero (g : E.FK) : diff 0 g = 0 := by simp [diff_eq]

lemma diff_div (g : E.FK) :
    divisor (diff P g) = shift P (divisor g) - divisor g := by rw [diff_eq,map_sub,shift_div]

lemma diff_add (g : E.FK) :
    diff (P+Q) g = diff P g + τ P (diff Q g) := by
  rw [diff_eq,diff_eq,diff_eq,τ_add,map_sub]
  abel

lemma diff_τ (g : E.FK) : diff P (τ Q g) = τ Q (diff P g) := by
  rw [diff_eq,diff_eq,map_sub,← τ_add,← τ_add,add_comm]

lemma diff_comm (g : E.FK) : diff P (diff Q g) = diff Q (diff P g) := by
  rw [diff_eq P, diff_eq P, map_sub, diff_τ]


lemma τ_fixed {g : E.FK} (h : divisor g = 0) : τ P g = g := by
  obtain ⟨a,rfl⟩ := constant_of_divisor h.ge
  simp

lemma diff_congr {g g' : E.FK} (h : divisor g = divisor g') : diff P g = diff P g' := by
  rw [← sub_eq_zero, ← map_sub, diff_eq, sub_eq_zero]
  exact τ_fixed P (by rw [map_sub,h,sub_self])

end


variable {n : ℕ}

def fn (P : E.torsion n) : E.FK := chordFn P n

lemma killed (P : E.torsion n) : n • P.val = 0 := P.2

lemma fn_div (P : E.torsion n) : divisor (fn P) = n • D P.val := by
  rw [fn,chordFn_div,killed,D_zero,sub_zero]

variable [IsAlgClosed k]

lemma fn_add (P Q : E.torsion n) : divisor (fn (P+Q)) = divisor (fn P + τ P.val (fn Q)) := by
  rw [fn_div,map_add,shift_div,fn_div,fn_div,AddSubgroup.coe_add,D_add,smul_add,map_nsmul]


section

variable (P Q : E.torsion n)

def comm : E.FK := diff P.val (fn Q) - diff Q.val (fn P)

lemma comm_div : divisor (comm P Q) = 0 := by
  rw [comm,map_sub,diff_div,diff_div,fn_div,fn_div,map_nsmul,map_nsmul,← smul_sub,← smul_sub,
    D_symm,sub_self]


/-- The constant pairing value (in additive notation). -/
def pair : Additive kˣ := (constant_of_divisor (comm_div P Q).ge).choose

lemma pair_spec : E.constant (pair P Q) = comm P Q :=
  (constant_of_divisor (comm_div P Q).ge).choose_spec.symm

lemma pair_value :
    ∀ᶠ z in cofinite, E.commutator n P Q z = (pair P Q).toMul.val := by
  refine Values.unique ?_ (Values.const (pair P Q))
  rw [pair_spec,comm,diff_eq,diff_eq,
    show ∀ a b c d : E.FK, a - b - (c - d) = d + a - (b + c) from by intros; abel]
  have hp := chordFn_val P.val n
  have hq := chordFn_val Q.val n
  exact (hp.add (hq.translate P.val)).sub (hq.add (hp.translate Q.val))

lemma pair_add (R : E.torsion n) : pair (P+Q) R = pair P R + pair Q R := by
  apply constant_injective (E := E)
  rw [map_add,pair_spec,pair_spec,pair_spec,← τ_fixed P.val (comm_div Q R)]
  rw [comm,comm,comm,diff_congr R.val (fn_add P Q),AddSubgroup.coe_add,diff_add,map_add,diff_τ,
    map_sub]
  abel

lemma pair_self : pair P P = 0 := by
  apply constant_injective (E := E)
  rw [map_zero,pair_spec,comm,sub_self]

lemma pair_swap : pair P Q = -pair Q P := by
  apply constant_injective (E := E)
  rw [map_neg,pair_spec,pair_spec,comm,comm,neg_sub]

end


def left (R : E.torsion n) : E.torsion n →+ Additive kˣ :=
  AddMonoidHom.mk' (pair · R) (fun _ _ => pair_add ..)

lemma pair_nsmul (m : ℕ) (P Q : E.torsion n) : pair (m • P) Q = m • pair P Q :=
  map_nsmul (left Q) m P

lemma pair_pow (P Q : E.torsion n) : n • pair P Q = 0 := by
  rw [← pair_nsmul, show n • P = 0 from Subtype.ext P.2]
  exact map_zero (left Q)


/-! ### Compatibility with isogenies -/

section

variable {f : E.Hom F} (hf : f ≠ 0) [Fintype f.pt.ker]

open Classical in
omit [IsAlgClosed k] in
private lemma atom_sum (P R : E.Pt) :
    ∑ T : f.pt.ker, atom P (R + T.val) = atom (f.pt P) (f.pt R) := by
  unfold atom
  split
  next h =>
    let U : f.pt.ker := ⟨P-R,by simp [h]⟩
    have e (T : f.pt.ker) : R + T.val = P ↔ T = U :=
      by rw [Subtype.ext_iff]; exact eq_sub_iff_add_eq'.symm
    simp [e]
  next h =>
    refine sum_eq_zero fun T _ => ite_eq_right (fun eq => h ?_)
    rw [← eq, map_add, (show f.pt T.val = 0 from T.2), add_zero]


local notation "φ" => TateModule.torMap n f.pt

private lemma pull_fn (P : E.torsion n) :
    divisor (Hom.pull hf (fn (φ P))) =
      divisor (f.ram • ∑ T : f.pt.ker, τ T.val (fn P)) := by
  funext R
  rw [Hom.divisor_pull,map_nsmul,map_sum,Pi.smul_apply,Finset.sum_apply]
  simp only [divisor_τ,fn_div,D_eq,Pi.smul_apply,Pi.sub_apply,← smul_sum,sum_sub_distrib,atom_sum,
    map_neg,map_zero]
  exact (mul_comm _ (f.ram : ℤ)).trans (nsmul_eq_mul ..).symm

private lemma pull_half (P Q : E.torsion n) :
    Hom.pull hf (diff (φ P).val (fn (φ Q))) =
      f.ram • ∑ T : f.pt.ker, τ T.val (diff P.val (fn Q)) := by
  rw [diff_eq,map_sub, show (φ P).val = f.pt P.val from rfl,
    ← τ_pull P.val hf, ← diff_eq, diff_congr _ (pull_fn hf Q), map_nsmul, map_sum]
  simp_rw [diff_τ]

end


lemma pair_hom (f : E.Hom F) (P Q : E.torsion n) :
    pair (TateModule.torMap n f.pt P) (TateModule.torMap n f.pt Q) = f.degree • pair P Q := by
  obtain rfl|hf := eq_or_ne f 0
  · have e (R : E.torsion n) : TateModule.torMap n (0 : E.Hom F).pt R = 0 :=
      Subtype.ext (show (0 : E.Hom F).pt R = 0 by simp)
    rw [e,e,pair_self,Hom.degree_eq_zero.mpr rfl,zero_smul]
  have := Hom.finite_ker hf
  let := Fintype.ofFinite f.pt.ker
  apply constant_injective (E := E)
  rw [← Hom.pull_const hf, pair_spec, comm, map_sub, pull_half, pull_half,
    ← smul_sub (A := E.FK) f.ram, ← sum_sub_distrib]
  have eq := pair_spec P Q
  rw [comm] at eq
  simp only [← map_sub, ← eq, τ_const]
  rw [sum_const,card_univ,Hom.degree_eq_card_mul hf,Nat.card_eq_fintype_card,mul_comm _ f.ram,
    map_nsmul,mul_smul]



/-! ### Compatibility between levels

We will need a finite-difference identity, up to constants by
divisors; to kill the constant note that the discrepancy is
biadditive on a divisible group, while one input is torsion.
-/

section

variable (R : E.torsion n) (P Q : E.Pt)

omit [IsAlgClosed k] in
lemma shift_add (s : E.Pt → ℤ) : shift (P+Q) s = shift P (shift Q s) :=
  funext fun _ => congrArg s (add_assoc ..).symm

omit [IsAlgClosed k] in
lemma shift_comm (s : E.Pt → ℤ) : shift P (shift Q s) = shift Q (shift P s) := by
  rw [← shift_add, ← shift_add, add_comm]

/-- Discrepancy. Both terms have divisors given by mixed third differences at 0. -/
def error : E.FK :=
  diff P (diff Q (fn R)) + n • diff R.val (B P Q)

lemma error_div : divisor (error R P Q) = 0 := by
  rw [error,map_add,diff_div,diff_div,fn_div,map_nsmul,← smul_sub,D_symm Q,
    map_nsmul,← smul_sub,map_nsmul,diff_div,B_div',← smul_add,map_sub,map_sub,
    shift_comm P R.val]
  convert smul_zero n using 2
  abel

lemma error_symm : error R P Q = error R Q P := by
  rw [error,error,diff_comm]
  rw [diff_congr R.val (g := B P Q) (g' := B Q P)
    (by rw [B_div,B_div,add_comm P,add_comm (D P)])]


lemma error_add (P' : E.Pt) :
    error R (P+P') Q = error R P Q + error R P' Q := by
  have h : divisor (B (P+P') Q) = divisor (B P Q + τ P (B P' Q)) := by
    rw [map_add,shift_div,B_div',B_div',B_div',shift_add,map_sub]
    abel
  rw [← τ_fixed P (error_div R P' Q),error,error,error,diff_congr _ h,map_add,diff_τ,
    nsmul_add,map_add,map_nsmul,diff_add]
  abel

def errorLeft : E.Pt →+ E.FK :=
  AddMonoidHom.mk' (error R · Q) (fun _ _ => error_add ..)

lemma error_vanish (a : ℕ) (ha : a ≠ 0) (hP : a • P = 0) : error R P Q = 0 := by
  obtain ⟨Q,rfl⟩ := E.nsmul_surjective ha Q
  calc
    _ = errorLeft R P (a • Q) := error_symm ..
    _ = a • error R Q P := map_nsmul (errorLeft R P) a Q
    _ = a • errorLeft R Q P := congrArg _ (error_symm ..)
    _ = 0 := by rw [← map_nsmul,hP,map_zero]


lemma diff_multiple (a : ℕ) (ha : a ≠ 0) (hP : a • P = 0) (m : ℕ) :
    diff (m • P) (fn R) = m • diff P (fn R) - n • diff R.val (chordFn P m) := by
  induction m with
  | zero => simp [diff_zero,chordFn]
  | succ m ih =>
    have e := error_vanish R P (m • P) a ha hP
    rw [error,diff_eq,← sub_neg_eq_add,sub_eq_zero,sub_eq_iff_eq_add] at e

    rw [succ_nsmul',diff_add,e,ih,succ_nsmul,chordFn,chordFn,sum_range_succ,
      map_add,nsmul_add]
    abel

end

variable {m : ℕ}

def lower (P : E.torsion (m*n)) : E.torsion n :=
  ⟨m • P.val, (TateModule.mem_torsion ..).mpr (by rw [← mul_smul, mul_comm]; exact P.2)⟩

lemma pair_lower (h : m*n ≠ 0) (P Q : E.torsion (m*n)) :
    pair (lower P) (lower Q) = m • pair P Q := by
  let R := lower Q
  change pair (lower P) R = _
  have h₁ : divisor (fn (m • Q)) = divisor (m • fn R) := by
    rw [fn_div,map_nsmul,fn_div,mul_smul]
    rfl
  have h₂ : divisor (fn P) = divisor (fn (lower P) + n • chordFn P.val m) := by
    rw [fn_div,map_add,map_nsmul,fn_div,chordFn_div,mul_smul,smul_comm m n,← smul_add]
    congr 1
    rw [show (lower P).val = m • P.val from rfl]; abel
  rw [pair_swap P, smul_neg m (pair Q P), ← pair_nsmul, ← pair_swap]
  apply constant_injective (E := E)
  rw [pair_spec,pair_spec,comm,comm,diff_congr _ h₁,diff_congr _ h₂,
    show (lower P).val = m • P.val from rfl, show (m • Q).val = R.val from rfl,
    map_nsmul,map_add,map_nsmul,diff_multiple R P.val (m*n) h P.2]
  abel

end OAI.NumberTheory.Transcendence.Modularity.EC.Pairing
