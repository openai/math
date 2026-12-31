module

public import OAI.NumberTheory.Langlands.OC.Clearing
public import OAI.NumberTheory.Langlands.TensorScalar
import OAI.NumberTheory.Langlands.OC.MatBasic

/-!
# Localizing the generic action

Define the action on an admissible matrix via any clearing scalar. Generic
scalars act centrally by compatibility with tensor products.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


namespace Mat

variable {s : Scale} {F : Type} [CommSemiring F] {X Y Z W : Space s}
  (M : Mat X Y F) (x y : s.ι → F)

lemma scalar_one : scalar (1 : s.ι → F) = id (.unit s) :=
  Mat.ext fun i a b ↦ (unit_entry i a b).symm

lemma smul_seq (N : Mat Y Z F) : Mat.seq (x • M) N = x • M.seq N :=
  funext fun i ↦ Matrix.mul_smul (N i) (x i) (M i)

lemma seq_smul (N : Mat Y Z F) : M.seq (x • N) = x • M.seq N :=
  funext fun i ↦ Matrix.smul_mul (x i) (N i) (M i)

lemma tensor_smul_pair (N : Mat Z W F) :
    Mat.tensor (x • M) (y • N) = (x * y) • M.tensor N :=
  Mat.ext fun i b a ↦ mul_mul_mul_comm (x i) (M i b.1 a.1) (y i) (N i b.2 a.2)

lemma lUnit_smul :
    (lUnit _).seq (x • M) = ((scalar x).tensor M).seq (lUnit _) := by
  rw [seq_smul, ← lUnit_nat, ← smul_seq, ← scalar_one]
  congr 1
  exact Mat.ext fun i b a ↦ congrArg (x i * ·) (one_mul (M i b.2 a.2))

end Mat

lemma scalar_relation {C : Ac} [Tensor C] {A B : C} (x : Mor (tUnit C) (tUnit C)) (f : Mor A B) :
    (x ⊗ₐ f) ≫ₐ (tLUnit B).hom = (tLUnit A).hom ≫ₐ tScalar x A ≫ₐ f := by
  rw [← wr_seq_wl, Mor.seq_assoc, tLUnit_nat, ← tScalar_slide, Mor.seq_assoc, tScalar_nat x f]

namespace Input

variable {s : Scale} {F : LField} {R : Arith} (d : Input s F R)
variable {A B C A' B' : Syntax} {M N : Mat (A.space s) (B.space s) F} {x y : s.ι → F}

abbrev val (x : s.ι → F) : Mor (tUnit R.G) (tUnit R.G) :=
  d.map .unit .unit (.scalar x)

private lemma raw (h : M.Integral) :
    Mat.Integral (X:=A.spaceRaw s) (Y:=B.spaceRaw s) M := by
  obtain ⟨b,g,n,f,i⟩ := h
  exact ⟨b, by simpa only [Syntax.spaceRaw_grade] using g, n,f,i⟩

lemma tensor {N : Mat (A'.space s) (B'.space s) F}
    (h : M.Integral) (k : N.Integral) :
    d.map (A.tensor A') (B.tensor B') (M.tensor N) = d.map A B M ⊗ₐ d.map A' B' N :=
  d.law.tensor (raw h) (raw k)

lemma smul (h : (Mat.scalar x).Integral) (k : M.Integral) :
    d.map A B (x • M) = tScalar (d.val x) (d.obj A).gen ≫ₐ d.map A B M := by
  apply (tLUnit _).hom_isIso.cancel_left.mp
  rw [← scalar_relation, ← d.tensor (A:=.unit) (B:=.unit) h k, ← d.law.lUnit A,
    ← d.law.lUnit B, ← d.law.seq (Mat.under_lUnit F _).integral (h.smul k),
    ← d.law.seq (h.tensor k) (Mat.under_lUnit F _).integral, Mat.lUnit_smul]
  rfl

lemma val_one : d.val 1 = aid _ := by rw [val, Mat.scalar_one]; exact d.law.id _

lemma val_mul (h : (Mat.scalar x).Integral) (k : (Mat.scalar y).Integral) :
    d.val (x * y) = d.val x ≫ₐ d.val y :=
  (d.smul (A:=.unit) (B:=.unit) h k).trans (congrArg (· ≫ₐ d.val y) (tScalar_unit _))

/-- Integral, generically nonzero scalar. -/
structure Den (x : s.ι → F) : Prop where
  int : (Mat.scalar x).Integral
  ne : ∀ᶠ i in s.U, x i ≠ 0

lemma Den.mul (h : Den x) (k : Den y) : Den (x * y) :=
  ⟨h.int.scalar_mul k.int, (h.ne.and k.ne).mono fun _ h ↦ mul_ne_zero h.1 h.2⟩

lemma den_one : Den (1 : s.ι → F) :=
  ⟨(Mat.under_scalar_one F).integral, .of_forall fun _ ↦ one_ne_zero⟩

lemma val_iso (h : Den x) (A : R.G) : (tScalar (d.val x) A).IsIso := by
  obtain ⟨f,p,q⟩ := show (d.val x).IsIso from d.nonzero x h.int h.ne
  change d.val x ≫ₐ f = aid _ at p
  change f ≫ₐ d.val x = aid _ at q
  exact ⟨tScalar f A, by rw [← tScalar_seq, p, tScalar_aid],
    by rw [← tScalar_seq, q, tScalar_aid]⟩

def frac (A B : Syntax) (M : Mat (A.space s) (B.space s) F) : Mor (d.obj A).gen (d.obj B).gen :=
  Classical.epsilon fun f ↦ ∃ x : s.ι → F, Den x ∧ Mat.Integral (x • M) ∧
    tScalar (d.val x) _ ≫ₐ f = d.map A B (x • M)

lemma solve (hx : Den x) (h : Mat.Integral (x • M)) :
    tScalar (d.val x) _ ≫ₐ d.frac A B M = d.map A B (x • M) := by
  have spec : ∃ y : s.ι → F, Den y ∧ Mat.Integral (y • M) ∧
      tScalar (d.val y) _ ≫ₐ d.frac A B M = d.map A B (y • M) := by
    obtain ⟨f,p,-⟩ := d.val_iso hx (d.obj A).gen
    exact Classical.epsilon_spec (p := fun f ↦ ∃ y, Den y ∧ Mat.Integral (y • M) ∧
      tScalar (d.val y) _ ≫ₐ f = d.map A B (y • M))
      ⟨f ≫ₐ _, x, hx, h, by rw [← Mor.seq_assoc, p, Mor.aid_seq]⟩
  obtain ⟨y,hy,k,e⟩ := spec
  apply (d.val_iso hy _).cancel_left.mp
  rw [← Mor.seq_assoc, tScalar_nat, Mor.seq_assoc, e, ← d.smul hx.int k,
    ← d.smul hy.int h, ← mul_smul, ← mul_smul, mul_comm x y]

lemma agree (h : M.Integral) : d.frac A B M = d.map A B M := by
  simpa only [val_one, tScalar_aid, Mor.aid_seq, one_smul] using
    d.solve (M:=M) den_one (by simpa)

lemma frac_id (A) : d.frac A A (.id _) = aid _ :=
  (d.agree (Mat.under_id F _).integral).trans (d.law.id A)

lemma frac_lUnit (A) : d.frac (.tensor .unit A) A (.lUnit _) = (tLUnit (d.obj A).gen).hom :=
  (d.agree (Mat.under_lUnit F _).integral).trans (d.law.lUnit A)

variable [AdeleBoxBound]

include d in
private lemma den (h : M.Admissible) :
    ∃ x : s.ι → F, Den x ∧ Mat.Integral (x • M) := by
  obtain ⟨x,h,n,j⟩ := h.clear d.v
  exact ⟨x, ⟨h,n⟩, j⟩

include d in
private lemma two (h : M.Admissible) (k : N.Admissible) :
    ∃ x : s.ι → F, Den x ∧ Mat.Integral (x • M) ∧ Mat.Integral (x • N) := by
  obtain ⟨x,hx,p⟩ := d.den h
  obtain ⟨y,hy,q⟩ := d.den k
  exact ⟨x*y, hx.mul hy, by rw [mul_comm, mul_smul]; exact hy.int.smul p,
    by rw [mul_smul]; exact hx.int.smul q⟩

lemma frac_congr (h : M.Admissible) (e : ∀ᶠ i in s.U, M i = N i) :
    d.frac A B M = d.frac A B N := by
  obtain ⟨x,hx,p,q⟩ := d.two h (h.congr e)
  apply (d.val_iso hx _).cancel_left.mp
  rw [d.solve hx p, d.solve hx q]
  exact d.law.congr p q (e.mono fun i hi ↦ congrArg (x i • ·) hi)

lemma frac_add (h : M.Admissible) (k : N.Admissible) :
    d.frac A B (M+N) = d.frac A B M + d.frac A B N := by
  obtain ⟨x,hx,p,q⟩ := d.two h k
  apply (d.val_iso hx _).cancel_left.mp
  rw [d.solve hx (by rw [smul_add]; exact p.add q), Mor.seq_add,
    d.solve hx p, d.solve hx q, smul_add, d.law.add p q]

lemma frac_seq {N : Mat (B.space s) (C.space s) F}
    (h : M.Admissible) (k : N.Admissible) :
    d.frac A C (M.seq N) = d.frac A B M ≫ₐ d.frac B C N := by
  obtain ⟨x,hx,p⟩ := d.den h
  obtain ⟨y,hy,q⟩ := d.den k
  have e : (x*y) • M.seq N = Mat.seq (x • M) (y • N) := by
    rw [Mat.smul_seq, Mat.seq_smul, mul_smul]
  apply (d.val_iso (hx.mul hy) _).cancel_left.mp
  rw [d.solve (hx.mul hy) (by rw [e]; exact p.seq q), e, d.law.seq p q,
    d.val_mul hx.int hy.int, tScalar_seq, Mor.seq_assoc,
    ← Mor.seq_assoc (tScalar (d.val y) _), tScalar_nat (d.val y), Mor.seq_assoc, d.solve hy q, ← Mor.seq_assoc, d.solve hx p]

lemma frac_tensor {N : Mat (A'.space s) (B'.space s) F}
    (h : M.Admissible) (k : N.Admissible) :
    d.frac (A.tensor A') (B.tensor B') (M.tensor N) = d.frac A B M ⊗ₐ d.frac A' B' N := by
  obtain ⟨x,hx,p⟩ := d.den h
  obtain ⟨y,hy,q⟩ := d.den k
  have e := (Mat.tensor_smul_pair M x y N).symm
  have pq : Mat.Integral ((x*y) • M.tensor N) := e.symm ▸ p.tensor q
  apply (d.val_iso (hx.mul hy) _).cancel_left.mp
  refine (d.solve (A:=A.tensor A') (B:=B.tensor B') (hx.mul hy) pq).trans ?_
  refine (congrArg (d.map _ _) e).trans ((d.tensor p q).trans ?_)
  change _ = tScalar (d.val (x*y)) ((d.obj A).gen ⊗ₒ (d.obj A').gen) ≫ₐ
    d.frac A B M ⊗ₐ d.frac A' B' N
  rw [d.val_mul hx.int hy.int]
  rw [tScalar_seq, tScalar_tensor_left (d.val x), tScalar_tensor_right (d.val y),
    wr_seq_wl, ← tMap_seq, d.solve hx p, d.solve hy q]

abbrev stamp (x : s.ι → F) : Mor (tUnit R.G) (tUnit R.G) :=
  d.frac .unit .unit (.scalar x)

lemma frac_smul (h : (Mat.scalar x).Admissible) (k : M.Admissible) :
    d.frac A B (x • M) = tScalar (d.stamp x) _ ≫ₐ d.frac A B M := by
  apply (tLUnit _).hom_isIso.cancel_left.mp
  rw [← scalar_relation, ← d.frac_tensor (A:=.unit) (B:=.unit) h k,
    ← d.frac_lUnit A, ← d.frac_lUnit B,
    ← d.frac_seq (Mat.budget_lUnit F _).admissible (h.smul k),
    ← d.frac_seq (h.tensor k) (Mat.budget_lUnit F _).admissible, Mat.lUnit_smul]
  rfl

lemma stamp_mul (h : (Mat.scalar x).Admissible) (k : (Mat.scalar y).Admissible) :
    d.stamp (x*y) = d.stamp x ≫ₐ d.stamp y :=
  (d.frac_smul (A:=.unit) (B:=.unit) h k).trans (congrArg (· ≫ₐ d.stamp y) (tScalar_unit _))

lemma stamp_add (h : (Mat.scalar x).Admissible) (k : (Mat.scalar y).Admissible) :
    d.stamp (x+y) = d.stamp x + d.stamp y :=
  d.frac_add (A:=.unit) (B:=.unit) h k

omit [AdeleBoxBound] in
lemma stamp_one : d.stamp 1 = aid _ := by rw [stamp, Mat.scalar_one, frac_id]; rfl

lemma frac_zero (g : A.grade = B.grade) : d.frac A B 0 = 0 := by
  have h : (0 : Mat (A.space s) (B.space s) F).Admissible := Mat.admission.zero g
  exact add_left_cancel ((d.frac_add h h).symm.trans (by rw [zero_add, add_zero]))

lemma stamp_congr (h : (Mat.scalar x).Admissible) (e : ∀ᶠ i in s.U, x i = y i) :
    d.stamp x = d.stamp y := by
  apply d.frac_congr (A:=.unit) (B:=.unit) h
  filter_upwards [e] with i hi using Matrix.ext (fun _ _ ↦ hi)

end Input
end OAI.NumberTheory.Langlands.OC
