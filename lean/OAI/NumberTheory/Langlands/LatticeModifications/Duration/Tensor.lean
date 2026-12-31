module

public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Rise
import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.Geometry.Langlands.DisplacementConv

/-!
# Tensor-prefix rise for duration criterion

Propagate event-count lower bounds through rectangle tensor trees.
Cf. `Duration.Receipt` for propagation of the two-sided bills.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

open Geometry.Langlands
open EN ArithmeticIntersections Arith _root_.MeasureTheory

private lemma d_act {C : Ac} [Tensor C] [Rows C] {S : LMS C}
    {A B : Row C} (g : A.Iso B) (x : S A) :
    displacement 0 (S.act g x) = displacement 0 x := by
  rw [← S.act_zero g]
  refine displacement_of_gap fun _ => ?_
  rw [← LMS.act_shift, LMS.gap_act]

variable [HaveSys] [GenericKit.{0}]
  {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G] [SlopeTensor B.R] {p : Nat.Primes} [(B.prime p).Central]
  (f : Festival B T R) (e : EncoreSeat (B.prime p))
  {A A' : Lab K}

/-- A rise bill for a local state read at the seat. -/
def Rises (w : ℝ) (x : Room f p A) (m a : ℝ) : Prop :=
  (B.prime p).sections.Good x ∧ Rise (displacement 0 (read f e x)) w m a

variable {f e} {w m a : ℝ}

lemma Rises.zero (hw : 0 < w) : Rises f e w (0 : Room f p A) 1 0 := by
  refine ⟨(B.prime p).sections.good_zero _, ?_⟩
  rw [read, LMS.Sections.rep_zero_exact, LMS.Embedding.map_zero]
  rw [displacement_self, LMS.mass, ENNReal.ofReal_one, one_smul]
  exact Rise.dirac hw

lemma Rises.act {x : Room f p A} (h : Rises f e w x m a) (g : Lab.Gate A A') :
    Rises f e w ((B.prime p).system.act ((reg f).iso g) x) m a := by
  refine ⟨h.1.act _, ?_⟩
  rw [read, h.1.rep_act, e.s.emb.map_act]
  change Rise (displacement 0 ((FB.system e.C).act (e.s.rows.rowIso ((reg f).iso g))
    (read f e x))) ..
  rw [d_act]
  exact h.2

lemma Rises.mul (conv : (FB.system e.C).Convolution) (hw : 0 < w)
    {x : Room f p A} (h : Rises f e w x m a)
    {y : Room f p A'} {n b} (k : Rises f e w y n b) :
    Rises f e w ((B.prime p).system.act ((reg f).mulIso A A')
      ((B.prime p).system.mul x y)) (m*n) (a+b) := by
  refine ⟨(h.1.mul k.1).act _, ?_⟩
  rw [read, (h.1.mul k.1).rep_act, h.1.rep_mul k.1, e.s.emb.map_act, e.s.emb.map_mul]
  let i := e.s.rows.mulIso (f.lift.row 1 A) (f.lift.row 1 A')
  let j := e.s.rows.rowIso ((reg f).mulIso A A')
  let s := FB.system e.C
  change Rise (displacement 0 (s.act j (s.act i (s.mul (read f e x) (read f e y))))) ..
  rw [d_act, d_act, ← s.mul_zero_zero, conv]
  exact h.2.conv hw k.2

variable {ι : Type} [DecidableEq ι] {κ : ι → Lab K}

lemma rises_fold (conv : (FB.system e.C).Convolution) (hw : 0 < w)
    (x : ∀ i, Room f p (κ i)) (m d : ι → ℝ) {c} (t : Tree c)
    (h : ∀ i ∈ c, Rises f e w (x i) (m i) (d i)) :
    Rises f e w (fold (reg f) x t) (c.prod m) (c.sum d) := by
  induction t with
  | nil =>
    rw [fold, Finset.prod_empty, Finset.sum_empty]
    exact .zero hw
  | single i =>
    rw [fold, Finset.prod_singleton, Finset.sum_singleton]
    exact (h i (Finset.mem_singleton_self i)).act _
  | @cat a b c hab _ _ ih jh =>
    have prod : c.prod m = a.prod m * b.prod m := hab.eq ▸ Finset.prod_union hab.disj
    have sum : c.sum d = a.sum d + b.sum d := hab.eq ▸ Finset.sum_union hab.disj
    rw [fold, prod, sum]
    exact ((ih fun i hi => h i (hab.left hi)).mul conv hw
      (jh fun i hi => h i (hab.right hi))).act _

lemma rises_batch (conv : (FB.system e.C).Convolution) (hw : 0 < w)
    (x : ∀ i, Room f p (κ i)) (m d : ι → ℝ) (c : Finset ι)
    (h : ∀ i ∈ c, Rises f e w (x i) (m i) (d i)) :
    Rises f e w (batch (reg f) x c) (c.prod m) (c.sum d) :=
  rises_fold conv hw x m d _ h

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
