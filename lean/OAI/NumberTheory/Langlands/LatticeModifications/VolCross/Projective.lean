module

public import OAI.NumberTheory.Langlands.LatticeModifications.Euler.Projection
public import OAI.NumberTheory.Langlands.AG.CutExact
public import OAI.NumberTheory.Langlands.LatticeModifications.Euler.NumericProof
import Mathlib.RingTheory.ReesAlgebra
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.PushScheme
import OAI.NumberTheory.Langlands.AG.QC.Line.Eval

/-!
# Numerical divisor calculus

Polynomials in Picard classes, modulo those numerically zero even
universally: vanishing in degree on every proper test after multiplication
by arbitrary such polynomials.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.VolCross
open AG Space Euler

variable {k : Type} [Field k] {X Y Z : Space k} {d : ℕ}

abbrev Paper (X : Space k) := MvPolynomial (Pic X) ℝ

def turn (f : Y ⟶ X) : Paper X →ₐ[ℝ] Paper Y :=
  MvPolynomial.rename (Pic.pull f)

def read : Paper X →ₐ[ℝ] Polynomial (R X) :=
  MvPolynomial.aeval (fun x => Polynomial.monomial 1 (c x))

lemma turn_X (f : Y ⟶ X) (x : Pic X) :
    turn f (.X x) = .X (Pic.pull f x) :=
  MvPolynomial.rename_X ..

lemma read_X (x : Pic X) : read (.X x) = Polynomial.monomial 1 (c x) :=
  MvPolynomial.aeval_X ..

lemma turn_id (p : Paper X) : turn (𝟙 X) p = p := by
  have : turn (𝟙 X) = AlgHom.id _ _ :=
    MvPolynomial.algHom_ext fun _ => by rw [turn_X, Pic.pull_id]; rfl
  rw [this]
  rfl

lemma turn_comp (f : Y ⟶ X) (g : Z ⟶ Y) (p : Paper X) :
    turn g (turn f p) = turn (g ≫ f) p := by
  have : turn (g ≫ f) = (turn g).comp (turn f) :=
    MvPolynomial.algHom_ext fun _ => by
      rw [turn_X, Pic.pull_comp, AlgHom.comp_apply, turn_X, turn_X]
  rw [this]; rfl

lemma read_turn (f : Y ⟶ X) (p : Paper X) :
    read (turn f p) = (read p).map (bc f).toRingHom := by
  have : read.comp (turn f) = (Polynomial.mapAlgHom (bc f)).comp read :=
    MvPolynomial.algHom_ext fun _ => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, turn_X, read_X, read_X, ← bc_c]
      exact (Polynomial.map_monomial (bc f).toRingHom).symm
  exact DFunLike.congr_fun this p

lemma coeff_mem (p : Paper X) (d : ℕ) : (read p).coeff d ∈ I X ^ d := by
  suffices read p ∈ reesAlgebra (I X) from this d
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
    exact ((reesAlgebra (I X)).restrictScalars ℝ).algebraMap_mem _
  | add _ _ h g => rw [map_add]; exact add_mem h g
  | mul_X _ _ h =>
    rw [map_mul, read_X]
    exact mul_mem h (reesAlgebra.monomial_mem.mpr (c_same _).left)

def score (d : ℕ) : Paper X →ₗ[ℝ] ℝ where
  toFun p := deg X ((read p).coeff d)
  map_add' := by simp
  map_smul' := by simp

def numb (X : Space k) : Ideal (Paper X) where
  carrier := {p | ∀ {T : Space k} (f : T ⟶ X) {d} (_ : ProperDim T d) (q : Paper T),
    score d (q * turn f p) = 0}
  zero_mem' := by intro T f d _ q; rw [map_zero, mul_zero, map_zero]
  add_mem' h g := by intro T f d ht q; rw [map_add, mul_add, map_add, h f ht, g f ht, add_zero]
  smul_mem' _ _ h := by
    intro T f d ht q
    rw [smul_eq_mul, map_mul (turn f), ← mul_assoc, h f ht]

def N (X : Space k) := Paper X ⧸ numb X

instance : CommRing (N X) := inferInstanceAs <| CommRing (Paper X ⧸ numb X)
instance : Algebra ℝ (N X) := inferInstanceAs <| Algebra ℝ (Paper X ⧸ numb X)

def ink : Paper X →ₐ[ℝ] N X := Ideal.Quotient.mkₐ _ _

lemma ink_onto : Function.Surjective (ink (X := X)) :=
  Ideal.Quotient.mkₐ_surjective ℝ (numb X)

lemma erased (p : Paper X) : ink p = 0 ↔ p ∈ numb X := Ideal.Quotient.eq_zero_iff_mem

def see (f : Y ⟶ X) : N X →ₐ[ℝ] N Y :=
  Ideal.Quotient.liftₐ _ (ink.comp (turn f)) (fun x h =>
    (erased (turn f x)).mpr fun {_} _ _ ht q => by rw [turn_comp]; exact h _ ht q)

def mark (x : Pic X) : N X := ink (.X x)

lemma see_ink (f : Y ⟶ X) (p : Paper X) : see f (ink p) = ink (turn f p) := rfl

lemma see_mark (f : Y ⟶ X) (x : Pic X) : see f (mark x) = mark (Pic.pull f x) := by
  rw [mark, see_ink, turn_X]; rfl

lemma see_id (x : N X) : see (𝟙 X) x = x := by
  obtain ⟨_, rfl⟩ := ink_onto x
  rw [see_ink, turn_id]

lemma see_comp (f : Z ⟶ Y) (g : Y ⟶ X) (x : N X) :
    see (f ≫ g) x = see f (see g x) := by
  obtain ⟨_, rfl⟩ := ink_onto x
  rw [see_ink, see_ink, see_ink, turn_comp]

def sage (h : ProperDim X d) : N X →ₗ[ℝ] ℝ :=
  ((numb X).restrictScalars ℝ).liftQ (score d) (fun _ hp => by
    have := hp (𝟙 X) h 1
    rw [one_mul, turn_id] at this
    exact this)

lemma sage_ink (h : ProperDim X d) (p : Paper X) :
    sage h (ink p) = deg X ((read p).coeff d) := rfl

lemma detected {x : N X}
    (h : ∀ {T : Space k} (f : T ⟶ X) {d} (ht : ProperDim T d) (b : N T),
      sage ht (b * see f x) = 0) : x = 0 := by
  obtain ⟨_, rfl⟩ := ink_onto x
  refine (erased _).mpr fun {_} f _ ht q => ?_
  have := h f ht (ink q)
  rw [see_ink, ← map_mul] at this
  exact this

/-- A monomial in the degree variable representing a numerical class. -/
def Says (n : ℕ) (a : R X) (x : N X) : Prop :=
  ∃ p : Paper X, ink p = x ∧ read p = Polynomial.monomial n a

namespace Says

variable {a b : R X} {x y : N X} {m n : ℕ}

lemma mem (h : Says n a x) : a ∈ I X ^ n := by
  obtain ⟨p, _, e⟩ := h
  simpa only [e, Polynomial.coeff_monomial_same] using coeff_mem p n

lemma mark (z : Pic X) : Says 1 (c z) (VolCross.mark z) := ⟨_, rfl, read_X z⟩

lemma pull (h : Says n a x) (f : Y ⟶ X) : Says n (bc f a) (see f x) := by
  obtain ⟨_, rfl, e⟩ := h
  exact ⟨_, (see_ink ..).symm, by rw [read_turn, e, Polynomial.map_monomial]; rfl⟩

lemma mul (h : Says m a x) (g : Says n b y) : Says (m+n) (a*b) (x*y) := by
  obtain ⟨_, rfl, e⟩ := h
  obtain ⟨_, rfl, i⟩ := g
  exact ⟨_, map_mul ink .., by rw [map_mul, e, i, Polynomial.monomial_mul_monomial]⟩

lemma pow (h : Says 1 a x) (n : ℕ) : Says n (a^n) (x^n) := by
  obtain ⟨_, rfl, e⟩ := h
  exact ⟨_, map_pow ink .., by rw [map_pow, e, Polynomial.monomial_pow, one_mul]⟩

lemma add (h : Says n a x) (g : Says n b y) : Says n (a+b) (x+y) := by
  obtain ⟨_, rfl, e⟩ := h
  obtain ⟨_, rfl, i⟩ := g
  exact ⟨_, map_add ink .., by rw [map_add, e, i, map_add]⟩

lemma sub (h : Says n a x) (g : Says n b y) : Says n (a-b) (x-y) := by
  obtain ⟨_, rfl, e⟩ := h
  obtain ⟨_, rfl, i⟩ := g
  exact ⟨_, map_sub ink .., by rw [map_sub, e, i, map_sub]⟩

lemma smul (h : Says n a x) (r : ℝ) : Says n (r • a) (r • x) := by
  obtain ⟨_, rfl, e⟩ := h
  exact ⟨_, map_smul ink .., by rw [map_smul, e, Polynomial.smul_monomial]⟩

lemma dp (h : Says 1 a x) (n : ℕ) : Says n (Vol.dp n a) (Vol.dp n x) := (h.pow n).smul _

lemma top (hx : Says d a x) (h : ProperDim X d) : sage h x = deg X a := by
  obtain ⟨_, rfl, e⟩ := hx
  rw [sage_ink, e, Polynomial.coeff_monomial_same]

lemma pair (hx : Says n a x) (p : Paper X) (h : ProperDim X d) (e : d = m+n) :
    sage h (ink p * x) = deg X ((read p).coeff m * a) := by
  subst d
  obtain ⟨_, rfl, i⟩ := hx
  rw [← map_mul, sage_ink, map_mul read, i, Polynomial.coeff_mul_monomial]

lemma pair_zero (hx : Says 1 a x) (p : Paper X) (h : ProperDim X 0) :
    sage h (ink p * x) = 0 := by
  obtain ⟨_, rfl, i⟩ := hx
  rw [← map_mul, sage_ink, map_mul read, i]
  simp [Polynomial.coeff_monomial]

end Says

lemma mark_zero : mark (0 : Pic X) = 0 := by
  apply detected
  intro T f d h b
  obtain ⟨_, rfl⟩ := ink_onto b
  cases d with
  | zero => exact ((Says.mark _).pull _).pair_zero _ _
  | succ d =>
    rw [((Says.mark _).pull _).pair _ _ (show d+1 = d+1 from rfl), c_zero, map_zero,
      mul_zero, map_zero]

def tally (C : Cycle X d) : N X →ₗ[ℝ] ℝ :=
  (C.map (fun p => p.mult • (sage p.good).comp (see p.f).toLinearMap)).sum

lemma tally_cons (p : Piece X d) (C : Cycle X d) (x : N X) :
    tally (p::C) x = p.mult * sage p.good (see p.f x) + tally C x := by simp [tally]

lemma tally_nil (x : N X) : tally ([] : Cycle X d) x = 0 := by simp [tally]

lemma Says.tally_eq {a : R X} {x : N X} (h : Says d a x) (C : Cycle X d) :
    tally C x = integral C a := by
  induction C with
  | nil => simp [tally, integral]
  | cons _ _ ih =>
    rw [tally_cons, ih, (h.pull _).top]
    simp [integral]

def fund (h : ProperDim X d) : Cycle X d := [⟨X, h, 𝟙 X, 1⟩]

lemma tally_fund (h : ProperDim X d) : tally (fund h) = sage h := by
  apply LinearMap.ext
  intro x
  simp [fund, tally_cons, tally_nil, see_id]

end OAI.NumberTheory.Langlands.LatticeModifications.VolCross

end
end

/-!
# Cutting, projection and splitting
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.VolCross
open AG Space Euler

variable {k : Type} [Field k] {X Y Z : Space k} {d : ℕ}

open QC
variable {f : Y ⟶ X}
variable [HigherAPI] [ProperAPI]

private lemma deg_cut (h : Proper (toPt X)) (hf : ClosedImm f)
    {L : Line X} {s : L.sheaf.Sec} (r : L.Regular s)
    (zero : ∀ ⦃A⦄ (x : X A), x ∈ Set.range f.app ↔ s.eval x = 0) (a : R X) :
    deg X (a * c L.cls) = deg Y (bc f a) := by
  have := h.ftSep
  have := hf.finiteMap.proper.ftSep
  let U := L.dual.mul L
  let V := U.pull f
  have fin : ((push f).obj V.sheaf).IsFinite :=
    hf.finiteMap.proper.coherence (finite_line V) 0
  have seq := r.cut hf zero L.dual.isLine.isBundle.isFlat
  have e : integrate U.sheaf a = integrate L.dual.sheaf a + integrate V.sheaf (bc f a) := by
    rw [← push_integrate (HigherAPI.acyclicOver_affine hf.affine _)]
    exact integrate_rel h seq (finite_line _) (finite_line U) fin a
  rw [integrate_iso L.evalIso, integrate_iso (M := V.sheaf) ((pull f).mapIso L.evalIso)] at e
  rw [mul_comm, c, sub_mul, one_mul, map_sub, deg, ← Line.cls_dual,
    integrate_e_mul, integrate_iso (tensorLid _), e, add_sub_cancel_left]
  rfl

lemma sage_cut {D : ℕ} (h : ProperDim X D) (g : ProperDim Y d) (e : D = d+1)
    (hf : ClosedImm f) {L : Line X} {s : L.sheaf.Sec} (r : L.Regular s)
    (zero : ∀ ⦃A⦄ (x : X A), x ∈ Set.range f.app ↔ s.eval x = 0) (a : N X) :
    sage h (a * mark L.cls) = sage g (see f a) := by
  obtain ⟨_, rfl⟩ := ink_onto a
  rw [(Says.mark _).pair _ h e, deg_cut h.proper hf r zero, see_ink, sage_ink,
    read_turn, Polynomial.coeff_map]
  rfl

variable [GLengthExact k]

lemma sage_iso_on [SerreAPI] (h : ProperDim X d) (g : ProperDim Y d)
    (hf : ProjMap f) {s : Set X.Pt} (hs : IsOpen s)
    (top : ∀ p, iDim p = d → p ∈ s)
    (lift : ∀ {A : CommAlgCat.{0} k} (x : X A), (∀ q, point x q ∈ s) → ∃! y, f.app y = x)
    (a : N X) :
    sage g (see f a) = sage h a := by
  obtain ⟨_, rfl⟩ := ink_onto a
  rw [see_ink, sage_ink, sage_ink, read_turn, Polynomial.coeff_map]
  exact deg_iso_on h g hf hs top lift (coeff_mem ..)

def Side (f : Y ⟶ X) (p : X.Pt) : Prop :=
  ∃ s : Set X.Pt, IsOpen s ∧ p ∈ s ∧
    ∀ {A : CommAlgCat.{0} k} (x : X A), (∀ q, point x q ∈ s) → ∃! y, f.app y = x

lemma sage_split {v : Z ⟶ X}
    (h : ProperDim X d) (hy : ProperDim Y d) (hz : ProperDim Z d)
    (hf : ClosedImm f) (hv : ClosedImm v)
    (sides : ∀ p, iDim p = d → Side f p ∧ p ∉ Set.range (ptMap v) ∨
      Side v p ∧ p ∉ Set.range (ptMap f))
    (a : N X) :
    sage h a = sage hy (see f a) + sage hz (see v a) := by
  obtain ⟨q, rfl⟩ := ink_onto a
  have := h.proper.ftSep
  have := hy.proper.ftSep
  have := hz.proper.ftSep
  let M : Bool → QC X := Bool.rec ((push v).obj (unit Z)) ((push f).obj (unit Y))
  have fin : ∀ i, (M i).IsFinite := by
    rintro (_|_)
    · exact hv.finiteMap.proper.coherence (finite_line (Line.one _)) 0
    · exact hf.finiteMap.proper.coherence (finite_line (Line.one _)) 0
  have rank (p) (hp : iDim p = d) :
      ∃ r : Bool → ℕ, ∑ i, r i = 1 ∧ ∀ i, StRank p (M i) (r i) := by
    rcases sides p hp with ⟨⟨_, hs, pm, l⟩, pn⟩|⟨⟨_, hs, pm, l⟩, pn⟩
    · refine ⟨Bool.rec 0 1, (Fintype.sum_bool _).trans rfl, ?_⟩
      rintro (_|_)
      · exact stRank_away hv pn
      · exact stRank_here (Line.one _).isLine hs l pm
    · refine ⟨Bool.rec 1 0, (Fintype.sum_bool _).trans rfl, ?_⟩
      rintro (_|_)
      · exact stRank_here (Line.one _).isLine hs l pm
      · exact stRank_away hf pn
  have t := integrate_sum h fin (coeff_mem q d) rank
  rw [Fintype.sum_bool, Nat.cast_one, one_mul] at t
  rw [see_ink, see_ink, sage_ink, sage_ink, sage_ink, read_turn, read_turn,
      Polynomial.coeff_map, Polynomial.coeff_map, ← t]
  exact congrArg₂ (· + ·) (deg_closed h.proper hf _).symm (deg_closed h.proper hv _).symm

end OAI.NumberTheory.Langlands.LatticeModifications.VolCross

end
end

/-! # Projective bundle pull/integration for numerical classes -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.VolCross
open AG Space Euler

variable {k : Type} [Field k] {X Y Z : Space k} {d : ℕ}

variable [HigherAPI] [ProperAPI] [GLengthExact k]

lemma mark_add (x y : Pic X) : mark (x+y) = mark x + mark y := by
  apply sub_eq_zero.mp
  have hs := (Says.mark (x+y)).sub ((Says.mark x).add (Says.mark y))
  apply detected
  intro T f d h b
  obtain ⟨p, rfl⟩ := ink_onto b
  cases d with
  | zero => exact (hs.pull f).pair_zero _ _
  | succ d =>
    rw [(hs.pull f).pair p h (show d+1 = d+1 from rfl)]
    apply deg_vanish h
    rw [add_assoc, pow_add]
    exact Ideal.mul_mem_mul (coeff_mem p d) (bc_mem_pow f (c_same_add x y).diff)

lemma mark_neg (x : Pic X) : mark (-x) = -mark x := by
  rw [eq_neg_iff_add_eq_zero, ← mark_add, neg_add_cancel, mark_zero]

lemma mark_sub (x y : Pic X) : mark (x-y) = mark x - mark y := by
  rw [sub_eq_add_neg, mark_add, mark_neg, sub_eq_add_neg]

variable [Grass.API] [PBPushAPI]

variable {E : QC X} {r D : ℕ}

lemma sage_proj {f : Y ⟶ X} {i : Z ⟶ ProjB E} {q : Z ⟶ Y}
    (hy : ProperDim Y d) (hz : ProperDim Z D) (hr : E.HasRank r) (e : D = d+(r-1))
    (sq : IsPullback i q (Grass.π E 1) f) (x : N Y) {j : ℕ} (hj : j < r) :
    sage hz (see q x * see i (mark (ProjB.O1 E).cls) ^ j) =
      if j = r-1 then sage hy x else 0 := by
  obtain ⟨p, rfl⟩ := ink_onto x
  rw [see_ink, see_mark, Pic.pull_cls,
    ((Says.mark _).pow _).pair _ _ (show D = D-j+j by omega),
    read_turn, Polynomial.coeff_map]
  change deg Z (bc q _ * _) = _
  rw [deg_hyper_bc hy.proper hr sq _ hj]
  split
  · rw [show D-j = d by omega, sage_ink]
  · apply deg_vanish hy
    exact (Ideal.pow_le_pow_right (show d+1 ≤ D-j by omega)) (coeff_mem p _)

lemma inj_proj (hr : E.HasRank r) (pos : 0 < r) :
    Function.Injective (see (Grass.π E 1)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply detected
  intro T f d ht b
  let sq := Grass.isPullback f E 1
  have u := sage_proj ht (ht.proj (hr.pull f)) hr rfl sq (b * see f x)
    (show r-1 < r by omega)
  rw [ite_eq_left rfl] at u
  rw [← u, map_mul (see _), ← see_comp _ f, ← sq.w, see_comp,
    hx, map_zero, mul_zero, zero_mul, map_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.VolCross
