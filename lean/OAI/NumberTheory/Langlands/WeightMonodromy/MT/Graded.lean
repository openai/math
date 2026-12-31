module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Stack
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.WittVector.InitTail
import Mathlib.Tactic.Ring

/-!
# Graded cost principle for stacks

Rather than developing the weighted homogeneous coordinate-polynomial
formulas, we use a group algebra trick and naturality. Given cost
subgroups `P i` on a ring R, with P i * P j ⊆ P (i+j), we prove that
the induced costs on the stack (with coordinate n charged at
`p^n • i`) have the same compatibility properties.

Form the graded subring S of `R[G]` with coefficients in P. To a stack x
over R assign the stack over `R[G]` obtained by multiplying by `[X^i]`.
To say x has the required cost is exactly to say this new stack belongs
to the stacks over S (using the explicit formula for Teichmüller
multiplication). The desired laws follow immediately.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.Stack

variable {p : ℕ} [Fact p.Prime] {l : ℕ} {R : Type} [CommRing R]

private lemma wtInv [Invertible (p : R)] (a : R) (x : WittVector p R) (i : ℕ) :
    (WittVector.teichmuller p a * x).coeff i = a ^ p ^ i * x.coeff i := by
  let y := WittVector.mk p fun j => a ^ p ^ j * x.coeff j
  have e : WittVector.teichmuller p a * x = y := by
    refine (WittVector.ghostMap.bijective_of_invertible p R).1 ?_
    funext j
    rw [WittVector.ghostMap_apply,WittVector.ghostMap_apply,map_mul,
      WittVector.ghostComponent_teichmuller,WittVector.ghostComponent_apply,
      WittVector.ghostComponent_apply,aeval_wittPolynomial,aeval_wittPolynomial,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h : y.coeff k = _ := show y.coeff k = a ^ p ^ k * x.coeff k from rfl
    rw [h,mul_pow,← pow_mul,← pow_add,Nat.add_sub_of_le
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    ring
  rw [e]
  rfl

private lemma wtZ {T : Type} (a : MvPolynomial T ℤ) (x : WittVector p (MvPolynomial T ℤ))
    (i : ℕ) : (WittVector.teichmuller p a * x).coeff i = a ^ p ^ i * x.coeff i := by
  let f : MvPolynomial T ℤ →+* MvPolynomial T ℚ := MvPolynomial.map (Int.castRingHom ℚ)
  have hf : Function.Injective f := MvPolynomial.map_injective _ Int.cast_injective
  apply hf
  rw [map_mul,map_pow,← WittVector.map_coeff,← WittVector.map_coeff,map_mul,
    WittVector.map_teichmuller,wtInv]

public lemma witt_teich_coeff (a : R) (x : WittVector p R) (i : ℕ) :
    (WittVector.teichmuller p a * x).coeff i = a ^ p ^ i * x.coeff i := by
  obtain ⟨a,rfl⟩ := MvPolynomial.counit_surjective R a
  obtain ⟨x,rfl⟩ := WittVector.map_surjective _ (MvPolynomial.counit_surjective R) x
  rw [← WittVector.map_teichmuller, ← map_mul, WittVector.map_coeff,wtZ,
    map_mul,map_pow,WittVector.map_coeff]

public lemma coeff_teich_mul (a : R) (x : Stack p l R) (i : Fin l) :
    (teich p l a * x).coeff i = a ^ p ^ i.val * x.coeff i := by
  obtain ⟨x,rfl⟩ := surj p l x
  rw [← of_teichmuller,← map_mul,coeff_of,coeff_of,witt_teich_coeff]

/-- Functorial membership in a stack image is coefficientwise. -/
public lemma range_map_iff {S : Type} [CommRing S] (f : S →+* R) (x : Stack p l R) :
    x ∈ (map p l f).range ↔ ∀ i, x.coeff i ∈ f.range := by
  constructor
  · rintro ⟨y,rfl⟩ i
    exact ⟨_,(coeff_map ..).symm⟩
  · intro h
    choose y hy using h
    exact ⟨mk p y,ext fun i => by rw [coeff_map,coeff_mk,hy]⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.Stack

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

variable {G R : Type} [AddCommMonoid G] [CommRing R]

public structure GradedCost (P : G → R → Prop) : Prop where
  zero (g : G) : P g 0
  one : P 0 1
  add {g x y} : P g x → P g y → P g (x + y)
  neg {g x} : P g x → P g (-x)
  mul {g h x y} : P g x → P h y → P (g+h) (x*y)

@[expose] public def stackCost (p : ℕ) [Fact p.Prime] (l : ℕ) (P : G → R → Prop)
    (g : G) (x : Stack p l R) : Prop :=
  ∀ i, P (p^i.val • g) (x.coeff i)

namespace GradedCost

open AddMonoidAlgebra

variable {P : G → R → Prop}

public lemma sum (h : GradedCost P) {g} {ι : Type*} (s : Finset ι) {f : ι → R}
    (hf : ∀ i ∈ s, P g (f i)) : P g (∑ i ∈ s, f i) :=
  Finset.sum_induction f (P g) (fun _ _ => h.add) (h.zero g) hf

private def sub (h : GradedCost P) : Subring (AddMonoidAlgebra R G) where
  carrier := {x | ∀ i, P i (x.coeff i)}
  zero_mem' i := by simpa using h.zero i
  add_mem' hx hy i := by simpa using h.add (hx i) (hy i)
  neg_mem' hx i := by simpa using h.neg (hx i)
  one_mem' i := by
    classical
    by_cases hi : 0 = i
    · subst i; simpa using h.one
    · change P i ((single 0 1).coeff i)
      simpa [hi] using h.zero i
  mul_mem' hx hy i := by
    classical
    rw [coeff_mul]
    refine h.sum _ fun g _ => h.sum _ fun k _ => ?_
    dsimp only
    split
    · subst i; exact h.mul (hx g) (hy k)
    · exact h.zero i

private lemma single_mem (h : GradedCost P) (g) (x) :
    single g x ∈ h.sub ↔ P g x := by
  classical
  change (∀ i, P i ((single g x).coeff i)) ↔ _
  refine ⟨fun t => by simpa using t g, fun t i => ?_⟩
  by_cases e : g = i
  · subst i; simpa using t
  · simpa [e] using h.zero i

variable {p : ℕ} [Fact p.Prime] {l : ℕ}

private def send (g : G) (x : Stack p l R) : Stack p l (AddMonoidAlgebra R G) :=
  Stack.teich p l (single g 1) * Stack.map p l singleZeroRingHom x

private lemma send_coeff (g : G) (x : Stack p l R) (i) :
    (send g x).coeff i = single (p^i.val • g) (x.coeff i) := by
  rw [send,Stack.coeff_teich_mul,single_pow,one_pow,Stack.coeff_map]
  change _ * single _ _ = _
  rw [single_mul_single,add_zero,one_mul]

private lemma send_mem (h : GradedCost P) (g : G) (x : Stack p l R) :
    send g x ∈ (Stack.map p l h.sub.subtype).range ↔ stackCost p l P g x := by
  rw [Stack.range_map_iff,stackCost]
  simp [send_coeff,single_mem]

public theorem stack (h : GradedCost P) (p : ℕ) [Fact p.Prime] (l : ℕ) :
    GradedCost (stackCost p l P) where
  zero g i := by rw [Stack.coeff_zero]; exact h.zero _
  one := by
    rw [← h.send_mem,send,map_one,show single (0:G) (1:R) = 1 from rfl,map_one,mul_one]
    exact one_mem _
  add {g x y} := by
    rw [← h.send_mem, ← h.send_mem, ← h.send_mem,
      show send g (x+y) = send g x + send g y by simp [send,mul_add]]
    exact add_mem
  neg {g x} := by
    rw [← h.send_mem, ← h.send_mem, show send g (-x) = -send g x by simp [send]]
    exact neg_mem
  mul {g k x y} := by
    rw [← h.send_mem, ← h.send_mem, ← h.send_mem,
      show send (g+k) (x*y) = send g x * send k y from by
        unfold send
        rw [mul_mul_mul_comm _ _ (Stack.teich p l _),← map_mul,single_mul_single,
            mul_one,map_mul]]
    exact mul_mem


end GradedCost

namespace Stack

variable (p : ℕ) [Fact p.Prime] (l : ℕ) {ι : Type}

private def unpack : Stack p l (ι → R) →+* (ι → Stack p l R) :=
  RingHom.pi fun i => map p l (Pi.evalRingHom _ i)

private lemma coeff_unpack (x : Stack p l (ι → R)) (i : ι) (j) :
    (unpack p l x i).coeff j = x.coeff j i := coeff_map ..

public def pack : (ι → Stack p l R) ≃+* Stack p l (ι → R) :=
  (RingEquiv.ofBijective (unpack p l) ⟨by
    intro x y h
    ext j i
    rw [← coeff_unpack,← coeff_unpack,h], by
    intro x
    refine ⟨mk p (fun j i => (x i).coeff j), ?_⟩
    ext i j
    rw [coeff_unpack,coeff_mk]⟩).symm

public lemma coeff_pack (x : ι → Stack p l R) (j) :
    (pack p l x).coeff j = fun i => (x i).coeff j := by
  funext i
  rw [← coeff_unpack]
  change ((pack p l).symm (pack p l x) i).coeff j = _
  rw [RingEquiv.symm_apply_apply]

end Stack

public lemma GradedCost.comap {S : Type} [CommRing S] {P : G → R → Prop}
    (h : GradedCost P) (f : S →+* R) : GradedCost (fun g x => P g (f x)) where
  zero g := by rw [map_zero]; exact h.zero _
  one := by rw [map_one]; exact h.one
  add hx hy := by rw [map_add]; exact h.add hx hy
  neg hx := by rw [map_neg]; exact h.neg hx
  mul hx hy := by rw [map_mul]; exact h.mul hx hy

public theorem GradedCost.pi_stack {ι : Type} {P : G → (ι → R) → Prop}
    (h : GradedCost P) (p : ℕ) [Fact p.Prime] (l : ℕ) :
    GradedCost (fun g (x : ι → Stack p l R) =>
      ∀ j, P (p^j.val • g) (fun i => (x i).coeff j)) := by
  simpa [stackCost,Stack.coeff_pack] using
    (h.stack p l).comap (Stack.pack p l).toRingHom

end OAI.NumberTheory.Langlands.WeightMonodromy.MT

/-!
## Splitting off the last grade
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.Stack

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {l : ℕ}

private lemma lift_coeff (x : Stack p l R) :
    ∃ y : WittVector p R, of p l y = x ∧ ∀ i, l ≤ i → y.coeff i = 0 :=
  ⟨WittVector.mk p fun i => if h : i < l then x.coeff ⟨i,h⟩ else 0,
    ext (by intro i; simp),by intro i hi; simp [not_lt.mpr hi]⟩

@[expose] public section

lemma coeff_add_disjoint (x y : Stack p l R) (h : ∀ i, x.coeff i = 0 ∨ y.coeff i = 0) (i) :
    (x + y).coeff i = x.coeff i + y.coeff i := by
  obtain ⟨x,rfl,hx⟩ := lift_coeff x
  obtain ⟨y,rfl,-⟩ := lift_coeff y
  simp only [← map_add, coeff_of] at *
  refine WittVector.coeff_add_of_disjoint _ _ _ (fun j => ?_)
  rcases lt_or_ge j l with hj|hj
  · exact h ⟨_,hj⟩
  · exact Or.inl (hx j hj)

/-- Peel-off projection. -/
abbrev init : Stack p (l+1) R →+* Stack p l R :=
  trunc (Nat.le_succ _)

def last (x : Stack p (l+1) R) := x.coeff (Fin.last _)

@[simp] lemma last_zero : last (0 : Stack p (l+1) R) = 0 := coeff_zero ..

def snoc (x : Stack p l R) (c : R) : Stack p (l+1) R :=
  mk p (Fin.snoc x.coeff c)

@[simp]
lemma coeff_snoc_castSucc (x : Stack p l R) (c : R) (i : Fin l) :
    (snoc x c).coeff i.castSucc = x.coeff i := by simp [snoc]

@[simp]
lemma init_snoc (x : Stack p l R) (c : R) : init (snoc x c) = x := by
  ext i
  rw [coeff_trunc]
  exact coeff_snoc_castSucc _ _ _

@[simp]
lemma last_snoc (x : Stack p l R) (c : R) : last (snoc x c) = c := by simp [last,snoc]

lemma ext_last {x y : Stack p (l+1) R} (h : init x = init y) (e : last x = last y) : x = y := by
  ext i
  induction i using Fin.lastCases with
  | last => exact e
  | cast i =>
    have t := congrArg (·.coeff i) h
    rw [coeff_trunc,coeff_trunc] at t
    exact t

@[simp]
lemma snoc_init_last (x : Stack p (l+1) R) : snoc (init x) (last x) = x :=
  ext_last (init_snoc ..) (last_snoc ..)

/-- Equivalence with grade coordinates. -/
def splitLast : Stack p (l+1) R ≃ (Stack p l R × R) where
  toFun x := (init x,last x)
  invFun x := snoc x.1 x.2
  left_inv := snoc_init_last
  right_inv _ := Prod.ext (init_snoc ..) (last_snoc ..)

/-- Length-one stack. -/
def start : Stack p 1 R ≃+* R :=
  RingEquiv.ofBijective (head Nat.zero_lt_one) ⟨fun _ _ h =>
    ext fun i => by rw [head_eq,head_eq] at h; fin_cases i; exact h,
    head_surj _⟩

lemma start_apply (x : Stack p 1 R) : start x = x.coeff 0 := head_eq Nat.zero_lt_one x

@[simp] lemma start_teich (p : ℕ) [Fact p.Prime] (x : R) :
    start (teich p 1 x) = x := head_teich p Nat.zero_lt_one x

@[simp] lemma start_symm (p : ℕ) [Fact p.Prime] (x : R) :
    start.symm x = teich p 1 x := start.injective (by simp)

/-- Last kernel inclusion. -/
def tail (p : ℕ) [Fact p.Prime] (l : ℕ) : R →+ Stack p (l+1) R :=
  (shift (Nat.succ_le_succ (Nat.zero_le l))).comp start.symm.toRingHom.toAddMonoidHom

@[simp] lemma init_tail (p : ℕ) [Fact p.Prime] (l : ℕ) (x : R) :
    init (tail p l x) = 0 :=
  (mem_range_shift (Nat.succ_le_succ (Nat.zero_le l)) _).mp ⟨_,rfl⟩

@[simp] lemma last_tail (p : ℕ) [Fact p.Prime] (l : ℕ) (x : R) :
    last (tail p l x) = x := by
  change (shift (Nat.succ_le_succ (Nat.zero_le l)) (start.symm x)).coeff (Fin.last _) = x
  rw [coeff_shift,dite_eq_left (by simp)]
  simp [coeff_teich]

lemma tail_eq_snoc (p : ℕ) [Fact p.Prime] (l : ℕ) (x : R) :
    tail p l x = snoc 0 x := ext_last (by simp) (by simp)

lemma snoc_zero_add_tail (x : Stack p l R) (c : R) :
    snoc x 0 + tail p l c = snoc x c := by
  refine ext_last (by simp) ?_
  rw [last_snoc,last,coeff_add_disjoint]
  · change last _ + last _ = _
    simp
  · intro i
    induction i using Fin.lastCases with
    | last => exact Or.inl (last_snoc ..)
    | cast => exact Or.inr (by simp [tail_eq_snoc])

lemma add_tail (x : Stack p (l+1) R) (c : R) :
    x + tail p l c = snoc (init x) (last x + c) := by
  rw [← snoc_zero_add_tail,map_add, ← add_assoc,snoc_zero_add_tail,snoc_init_last]

lemma snoc_add (x : Stack p l R) (c : R) (y : Stack p (l+1) R) :
    snoc x c + y = snoc (x + init y) (c + last (snoc x 0 + y)) := by
  nth_rw 1 [← snoc_zero_add_tail]
  rw [add_right_comm,add_tail,map_add,init_snoc,add_comm c]

end
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.Stack
