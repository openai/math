module

public import OAI.NumberTheory.Transcendence.Geo.SA.Basic
public import OAI.NumberTheory.Transcendence.Geo.SA.ComplexDefs
public import Mathlib.Analysis.Complex.Basic

/-! # Real and complex arithmetic for `sadef`

Also closure under big operators, etc., more generally on semialgebraic
rings/groups/etc.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Geo

section
variable (k : Set ℝ) (Y : Type*) [SACoord Y]

class SAAdd [Zero Y] [Add Y] : Prop where
  zero : SA.Const k (0:Y)
  add : SA k (fun p : Y × Y => p.1 + p.2)

class SAMul [One Y] [Mul Y] : Prop where
  one : SA.Const k (1:Y)
  mul : SA k (fun p : Y × Y => p.1 * p.2)

class SANeg [Neg Y] : Prop where
  neg : SA k (fun y : Y => -y)

class SAInv [Inv Y] : Prop where
  inv : SA k (fun y : Y => y⁻¹)

end

class SASMul (k : Set ℝ) (R Y : Type*) [SACoord R] [SACoord Y] [SMul R Y] : Prop where
  smul : SA k (fun p : R × Y => p.1 • p.2)

namespace SA

variable {k : Set ℝ} {X Y R : Type*} [SACoord X] [SACoord Y] [SACoord R]
variable {f g : X → Y}

@[sadef] lemma zero [Zero Y] [Add Y] [SAAdd k Y] :
    SA k (fun _ : X => (0:Y)) :=
  const SAAdd.zero

@[sadef] lemma one [One Y] [Mul Y] [SAMul k Y] :
    SA k (fun _ : X => (1:Y)) :=
  const SAMul.one

@[sadef] lemma add [Zero Y] [Add Y] [SAAdd k Y] (hf : SA k f) (hg : SA k g) :
    SA k (fun x => f x + g x) :=
  SAAdd.add.comp (hf.prod_mk hg)

@[sadef] lemma mul [One Y] [Mul Y] [SAMul k Y] (hf : SA k f) (hg : SA k g) :
    SA k (fun x => f x * g x) :=
  SAMul.mul.comp (hf.prod_mk hg)

@[sadef] lemma neg [Neg Y] [SANeg k Y] (hf : SA k f) :
    SA k (fun x => -f x) :=
  SANeg.neg.comp hf

@[sadef] lemma inv [Inv Y] [SAInv k Y] (hf : SA k f) :
    SA k (fun x => (f x)⁻¹) :=
  SAInv.inv.comp hf

@[sadef] lemma sub [SubNegMonoid Y] [SAAdd k Y] [SANeg k Y] (hf : SA k f) (hg : SA k g) :
    SA k (fun x => f x - g x) :=
  (hf.add hg.neg).congr fun _ => (sub_eq_add_neg ..).symm

@[sadef] lemma div [DivInvMonoid Y] [SAMul k Y] [SAInv k Y] (hf : SA k f) (hg : SA k g) :
    SA k (fun x => f x / g x) :=
  (hf.mul hg.inv).congr fun _ => (div_eq_mul_inv ..).symm

@[sadef] lemma smul [SMul R Y] [SASMul k R Y] {c : X → R} (hc : SA k c) (hf : SA k f) :
    SA k (fun x => c x • f x) :=
  SASMul.smul.comp (hc.prod_mk hf)

instance (priority := 100) [One Y] [Mul Y] [SAMul k Y] : SASMul k Y Y := ⟨SAMul.mul⟩

lemma hasNeg [SAObject k Y] [AddGroup Y] [SAAdd k Y] : SANeg k Y :=
  ⟨of_iff (fun y z => y + z = 0) (by sadef) fun _ _ => neg_eq_iff_add_eq_zero⟩

lemma hasInv [SAObject k Y] [DivisionRing Y] [SAAdd k Y] [SAMul k Y] : SAInv k Y := by
  refine ⟨of_unique (p := fun y z => (y = 0 ∧ z = 0) ∨ y * z = 1) (by sadef) ?_ ?_⟩
  · intro y
    by_cases h : y = 0
    · exact .inl ⟨h, by simp [h]⟩
    · exact .inr (mul_inv_cancel₀ h)
  · rintro y z (⟨rfl,rfl⟩|h)
    · exact inv_zero
    · exact inv_eq_of_mul_eq_one_right h

@[sadef] lemma pow [Monoid Y] [SAMul k Y] (hf : SA k f) (n : ℕ) :
    SA k (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using one
  | succ n ih => simpa only [pow_succ] using ih.mul hf

@[sadef] lemma zpow [DivInvMonoid Y] [SAMul k Y] [SAInv k Y] (hf : SA k f) (n : ℤ) :
    SA k (fun x => f x ^ n) := by
  cases n with
  | ofNat n => simpa using hf.pow n
  | negSucc n => simpa only [zpow_negSucc] using (hf.pow (n+1)).inv

@[sadef] lemma natCast [Semiring Y] [SAAdd k Y] [SAMul k Y] (n : ℕ) :
    SA k (fun _ : X => (n : Y)) := by
  induction n with
  | zero => simpa only [Nat.cast_zero] using zero
  | succ n ih => simpa only [Nat.cast_succ] using ih.add one

@[sadef 900] lemma ofNat [Semiring Y] [SAAdd k Y] [SAMul k Y] (n : ℕ) [n.AtLeastTwo] :
    SA k (fun _ : X => (OfNat.ofNat n : Y)) :=
  natCast n

@[sadef] lemma intCast [Ring Y] [SAAdd k Y] [SAMul k Y] [SANeg k Y] (n : ℤ) :
    SA k (fun _ : X => (n : Y)) := by
  cases n with
  | ofNat n => simpa using natCast n
  | negSucc n => simpa only [Int.cast_negSucc] using (natCast (n+1)).neg

@[sadef] lemma ratCast [DivisionRing Y] [SAAdd k Y] [SAMul k Y] [SANeg k Y] [SAInv k Y]
    (q : ℚ) : SA k (fun _ : X => (q : Y)) :=
  ((intCast q.num).div (natCast q.den)).congr fun _ => (Rat.cast_def _).symm

variable {ι : Type*}

@[sadef] lemma sum [AddCommMonoid Y] [SAAdd k Y] {f : X → ι → Y} {s : Finset ι}
    (hf : ∀ i ∈ s, SA k (fun x => f x i)) :
    SA k (fun x => ∑ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | @insert i s h ih =>
    simp only [Finset.sum_insert h]
    exact (hf i (Finset.mem_insert_self ..)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

@[sadef] lemma prod [CommMonoid Y] [SAMul k Y] {f : X → ι → Y} {s : Finset ι}
    (hf : ∀ i ∈ s, SA k (fun x => f x i)) :
    SA k (fun x => ∏ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using one
  | @insert i s h ih =>
    simp only [Finset.prod_insert h]
    exact (hf i (Finset.mem_insert_self ..)).mul (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

instance : SAAdd k ℝ :=
  ⟨real_zero, real_iff.2 (Atomic.add.raw (by sadef) (by sadef) (by sadef))⟩

instance : SAMul k ℝ :=
  ⟨real_one, real_iff.2 (Atomic.mul.raw (by sadef) (by sadef) (by sadef))⟩

instance : SANeg k ℝ := hasNeg
instance : SAInv k ℝ := hasInv

section Real

variable {f g : X → ℝ}

@[sadef] lemma lt (hf : SA k f) (hg : SA k g) : SA k (fun x => f x < g x) :=
  (Atomic.lt.raw hf hg hg).sa

@[sadef] lemma le (hf : SA k f) (hg : SA k g) : SA k (fun x => f x ≤ g x) :=
  (hg.lt hf).not.congr' fun _ => not_lt

@[sadef] protected lemma min (hf : SA k f) (hg : SA k g) : SA k (fun x => min (f x) (g x)) :=
  ((hf.le hg).ite hf hg).congr fun _ => (min_def ..).symm

@[sadef] protected lemma max (hf : SA k f) (hg : SA k g) : SA k (fun x => max (f x) (g x)) :=
  ((hf.le hg).ite hg hf).congr fun _ => (max_def ..).symm

@[sadef] protected lemma abs (hf : SA k f) : SA k (fun x => |f x|) :=
  hf.max hf.neg

@[sadef] lemma sqrt (hf : SA k f) : SA k (fun x => √(f x)) := by
  refine of_unique (p := fun x y => (0 ≤ y ∧ f x = y^2) ∨ (f x ≤ 0 ∧ y = 0)) (by sadef) ?_ ?_
  · intro x
    rcases le_total 0 (f x) with h|h
    · exact .inl ⟨Real.sqrt_nonneg _, (Real.sq_sqrt h).symm⟩
    · exact .inr ⟨h, Real.sqrt_eq_zero_of_nonpos h⟩
  · rintro x y (⟨h,e⟩|⟨h,rfl⟩)
    · rw [e, Real.sqrt_sq h]
    · exact Real.sqrt_eq_zero_of_nonpos h

end Real

section Complex

open scoped ComplexConjugate

variable {f : X → ℂ} {a b : X → ℝ}

@[sadef] lemma re (hf : SA k f) : SA k (fun x => (f x).re) :=
  by_coord.1 hf (Or.inl rfl)

@[sadef] lemma im (hf : SA k f) : SA k (fun x => (f x).im) :=
  by_coord.1 hf (Or.inr rfl)

lemma complex_iff :
    SA k f ↔ SA k (fun x => (f x).re) ∧ SA k (fun x => (f x).im) := by
  refine ⟨fun hf => ⟨hf.re,hf.im⟩, fun h => by_coord.mpr ?_⟩
  rintro _ (rfl|rfl)
  · exact h.1
  · exact h.2

@[sadef] lemma complex_mk (ha : SA k a) (hb : SA k b) :
    SA k (fun x => (⟨a x, b x⟩ : ℂ)) :=
  complex_iff.mpr ⟨ha,hb⟩

@[sadef] lemma ofReal (ha : SA k a) : SA k (fun x => (a x : ℂ)) :=
  ha.complex_mk zero

@[sadef] lemma complex_I : SA k (fun _ : X => Complex.I) :=
  zero.complex_mk one

@[sadef] lemma «conj» (hf : SA k f) : SA k (fun x => conj (f x)) :=
  hf.re.complex_mk hf.im.neg

@[sadef] lemma normSq (hf : SA k f) : SA k (fun x => Complex.normSq (f x)) :=
  (hf.re.mul hf.re).add (hf.im.mul hf.im)

instance : SASpace k ℂ :=
  SASpace.of_homeomorph Complex.equivRealProdCLM.toHomeomorph
    (self.re.prod_mk self.im) (self.fst.complex_mk self.snd)

instance : SAAdd k ℂ where
  zero := zero.ofReal
  add := by
    rw [complex_iff]
    simp only [Complex.add_re, Complex.add_im]
    constructor <;> sadef

instance : SAMul k ℂ where
  one := one.ofReal
  mul := by
    rw [complex_iff]
    simp only [Complex.mul_re, Complex.mul_im]
    constructor <;> sadef

instance : SANeg k ℂ := hasNeg

instance : SAInv k ℂ := hasInv

instance : SASMul k ℝ ℂ := by
  constructor
  simp only [Complex.real_smul]
  sadef

end Complex

end SA

class SADist (k : Set ℝ) (X : Type*) [SACoord X] [Dist X] : Prop where
  dist : SA k (fun p : X × X => dist p.1 p.2)

namespace SA

variable {k : Set ℝ} {X Y R : Type*} [SACoord X] [SACoord Y] [SACoord R]

@[sadef] protected lemma dist [Dist Y] [SADist k Y] {f g : X → Y}
    (hf : SA k f) (hg : SA k g) : SA k (fun x => dist (f x) (g x)) :=
  SADist.dist.comp (hf.prod_mk hg)

@[sadef] protected lemma norm [SeminormedAddGroup Y] [SADist k Y] [SAAdd k Y]
    {f : X → Y} (hf : SA k f) : SA k (fun x => ‖f x‖) :=
  (hf.dist zero).congr fun _ => dist_zero_right _

instance : SADist k ℝ := ⟨(self.fst.sub self.snd).abs⟩

instance : SADist k ℂ := by
  constructor
  simp only [dist_eq_norm, Complex.norm_def]
  sadef

instance [PseudoMetricSpace X] [SADist k X] {p : X → Prop} : SADist k (Subtype p) :=
  ⟨self.fst.val.dist self.snd.val⟩

lemma of_sublevel {f : X → ℝ} (p : X → ℝ → Prop)
    (hp : SA k (fun t : X × ℝ => p t.1 t.2))
    (h : ∀ x y, f x ≤ y ↔ p x y) : SA k f := by
  refine of_iff (fun x y => ∀ z, y ≤ z ↔ p x z) (by sadef) ?_
  simp only [← h]
  exact fun _ _ => ⟨fun e => by rw [e]; simp, fun h => le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)⟩

instance [Zero X] [Zero Y] [Add X] [Add Y] [SAAdd k X] [SAAdd k Y] : SAAdd k (X × Y) :=
  ⟨zero.prod_mk zero, (self.fst.fst.add self.snd.fst).prod_mk (self.fst.snd.add self.snd.snd)⟩

instance [One X] [One Y] [Mul X] [Mul Y] [SAMul k X] [SAMul k Y] : SAMul k (X × Y) :=
  ⟨one.prod_mk one, (self.fst.fst.mul self.snd.fst).prod_mk (self.fst.snd.mul self.snd.snd)⟩

instance [Neg X] [Neg Y] [SANeg k X] [SANeg k Y] : SANeg k (X × Y) :=
  ⟨self.fst.neg.prod_mk self.snd.neg⟩

instance [Inv X] [Inv Y] [SAInv k X] [SAInv k Y] : SAInv k (X × Y) :=
  ⟨self.fst.inv.prod_mk self.snd.inv⟩

instance [SMul R X] [SMul R Y] [SASMul k R X] [SASMul k R Y] : SASMul k R (X × Y) :=
  ⟨(self.fst.smul self.snd.fst).prod_mk (self.fst.smul self.snd.snd)⟩

instance [PseudoMetricSpace X] [PseudoMetricSpace Y] [SADist k X] [SADist k Y] :
    SADist k (X × Y) :=
  ⟨(self.fst.fst.dist self.snd.fst).max (self.fst.snd.dist self.snd.snd)⟩

variable {ι : Type*} {Z : ι → Type*} [∀ i, SACoord (Z i)]

instance [∀ i, Zero (Z i)] [∀ i, Add (Z i)] [∀ i, SAAdd k (Z i)] : SAAdd k (∀ i, Z i) :=
  ⟨pi (fun _ => zero), pi fun i => (self.fst.app i).add (self.snd.app i)⟩

instance [∀ i, One (Z i)] [∀ i, Mul (Z i)] [∀ i, SAMul k (Z i)] : SAMul k (∀ i, Z i) :=
  ⟨pi (fun _ => one), pi fun i => (self.fst.app i).mul (self.snd.app i)⟩

instance [∀ i, Neg (Z i)] [∀ i, SANeg k (Z i)] : SANeg k (∀ i, Z i) :=
  ⟨pi fun i => (self.app i).neg⟩

instance [∀ i, Inv (Z i)] [∀ i, SAInv k (Z i)] : SAInv k (∀ i, Z i) :=
  ⟨pi fun i => (self.app i).inv⟩

instance [∀ i, SMul R (Z i)] [∀ i, SASMul k R (Z i)] : SASMul k R (∀ i, Z i) :=
  ⟨pi fun i => self.fst.smul (self.snd.app i)⟩

instance [Fintype ι] [∀ i, PseudoMetricSpace (Z i)] [∀ i, SADist k (Z i)] :
    SADist k (∀ i, Z i) := by
  refine ⟨of_sublevel (fun p r => 0 ≤ r ∧ ∀ i, dist (p.1 i) (p.2 i) ≤ r) (by sadef) ?_⟩
  exact fun _ _ => ⟨fun h =>
    ⟨dist_nonneg.trans h, (dist_pi_le_iff (dist_nonneg.trans h)).mp h⟩,
    fun h => (dist_pi_le_iff h.1).mpr h.2⟩

/-- Fallback rule: the general rule may prefer synthesizing the decidability
instance instead of unifying it. This variant treats classical if/then
expressions specifically (e.g., on unfolding `Set.indicator`). -/
@[sadef 800] lemma ite_classical {p : X → Prop} {f g : X → Y}
    (hp : SA k p) (hf : SA k f) (hg : SA k g) :
    SA k (fun x => @_root_.ite Y (p x) (Classical.propDecidable _) (f x) (g x)) :=
  @ite k X Y _ _ p f g (fun _ => Classical.propDecidable _) hp hf hg

@[sadef 800] lemma dite_classical {p : X → Prop} {f : ∀ x, p x → Y} {g : ∀ x, ¬ p x → Y}
    (hp : SA k p) (hf : SA k (fun x : Subtype p => f x.1 x.2))
    (hg : SA k (fun x : {x // ¬ p x} => g x.1 x.2)) :
    SA k (fun x => @_root_.dite Y (p x) (Classical.propDecidable _) (f x) (g x)) :=
  @dite k X Y _ _ p f g (fun _ => Classical.propDecidable _) hp hf hg

end SA

end OAI.NumberTheory.Transcendence.Geo
