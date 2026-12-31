module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.FrameBasic
import OAI.NumberTheory.Langlands.TapePrimes
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Band and frame geometry for the age argument
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections

@[ext]
structure AgeCanvas (t : Terrain) (L : ℝ) where
  band : FBand L
  short : band.len < 2 * t.L

variable {t : Terrain} {L : ℝ} {x y z : ℝ} {A B C : t.Frame L}
variable {p : Nat.Primes}

def canvas (A : t.Frame L) : AgeCanvas t L := ⟨A.val.band, A.property⟩

lemma frame_ext (band : A.val.band = B.val.band) (age : A.val.age = B.val.age) : A = B :=
  Subtype.ext (Box.ext band age)

lemma frame_le : A ≤ B ↔ A.val.band ≤ B.val.band ∧ A.val.age ≤ B.val.age := Box.le_iff ..

namespace AgeCanvas

variable (I : AgeCanvas t L)

def frame (x : ℝ) : t.Frame L :=
  ⟨⟨I.band, if 0 < x then x else 1, by split <;> positivity⟩, I.short⟩

lemma frame_band (x) : (I.frame x).val.band = I.band := rfl

lemma age (hx : 0 < x) : (I.frame x).val.age = x := ite_eq_left hx

lemma mass (hx : 0 < x) : (I.frame x).val.mass = x * I.band.len := by
  rw [Box.mass, I.age hx, frame_band]

lemma mono (hx : 0 < x) (le : x ≤ y) : I.frame x ≤ I.frame y := by
  rw [frame_le, frame_band, frame_band, I.age hx, I.age (hx.trans_le le)]
  exact ⟨le_rfl,le⟩

lemma recover (A : t.Frame L) : (canvas A).frame A.val.age = A :=
  frame_ext rfl ((canvas A).age A.val.pos)

lemma recover' (x) : canvas (I.frame x) = I := rfl

def shift (s : ℝ) : AgeCanvas t L :=
  ⟨I.band.shift s, by rw [FBand.shift_len]; exact I.short⟩

lemma shift_band (s) : (I.shift s).band = I.band.shift s := rfl

lemma shift_len (s) : (I.shift s).band.len = I.band.len := I.band.shift_len s

lemma shift_zero : I.shift 0 = I := AgeCanvas.ext I.band.shift_zero

lemma shift_add (s u) : I.shift (s + u) = (I.shift s).shift u := AgeCanvas.ext (I.band.shift_add ..)

/-- Orbit indexed by pitch number. -/
def pitch (p : Nat.Primes) (i : ℤ) : AgeCanvas t L :=
  I.shift (i * logPrime p)

lemma pitch_zero : I.pitch p 0 = I := by simp [pitch,shift_zero]

lemma pitch_add (i j) : I.pitch p (i + j) = (I.pitch p i).pitch p j := by
  simp only [pitch, Int.cast_add, add_mul, shift_add]

lemma pitch_len (i) : (I.pitch p i).band.len = I.band.len := I.shift_len _

def margin (p : Nat.Primes) : ℝ := (logPrime p * I.band.lower)⁻¹

lemma margin_pos (p) : 0 < I.margin p :=
  inv_pos.mpr (mul_pos (logPrime_pos p) I.band.lower_pos)

lemma margin_le {z} (p) : z * I.margin p ≤ x ↔ z ≤ x * logPrime p * I.band.lower := by
  rw [margin, ←div_eq_mul_inv, mul_assoc]
  exact div_le_iff₀ (mul_pos (logPrime_pos p) I.band.lower_pos)

open Filter

lemma tendsto_margin (p) :
    Tendsto (fun i => (I.pitch p i).margin p) atTop (nhds 0) := by
  apply tendsto_inv_atTop_zero.comp
  apply Tendsto.const_mul_atTop (logPrime_pos p)
  change Tendsto (fun i : ℤ => Real.exp (I.band.lo + (i:ℝ)* logPrime p)) _ _
  exact Real.tendsto_exp_atTop.comp <| tendsto_atTop_add_const_left _ _ <|
    tendsto_intCast_atTop_atTop.atTop_mul_const (logPrime_pos p)

lemma tendsto_margin_prime :
    Tendsto (fun p => I.margin p) cofinite (nhds 0) := by
  apply tendsto_inv_atTop_zero.comp
  apply Tendsto.atTop_mul_const I.band.lower_pos
  exact tendsto_logPrime

lemma crossing (p) (i j : ℤ) {a b}
    (hy : 0 < y) (lt : y < x) (ab : a ≤ b)
    (h₁ : (b-a) * (I.pitch p i).margin p ≤ x-y)
    (h₂ : (b-a) * (I.pitch p j).margin p ≤ x-y) :
    Cross p (j-i) ((I.pitch p i).frame x).val ((I.pitch p j).frame y).val a b := by
  have hx := hy.trans lt
  refine ⟨?_, ?_, ab, ?_⟩
  · rw [frame_band,frame_band]
    change _ = ((I.pitch p i).pitch p (j-i)).band
    rw [←pitch_add, add_sub_cancel]
  · rw [age _ hy, age _ hx]; exact lt
  · rw [crossDepth,age _ hx, age _ hy, frame_band,frame_band]
    rw [margin_le] at h₁ h₂
    cases min_choice ((I.pitch p i).band.lower) ((I.pitch p j).band.lower) with
    | inl h => rw [h]; exact h₁
    | inr h => rw [h]; exact h₂

lemma cross_eventually (p) (j : ℤ) {a b} (ab : a ≤ b) (hy : 0 < y) :
    ∀ᶠ x in atTop, Cross p (-j) ((I.pitch p j).frame x).val (I.frame y).val a b := by
  filter_upwards [eventually_gt_atTop y,
    eventually_ge_atTop ((b-a) * (I.pitch p j).margin p + y),
    eventually_ge_atTop ((b-a) * (I.pitch p 0).margin p + y)] with x lt h k
  have := I.crossing p j 0 hy lt ab (le_sub_iff_add_le.mpr h) (le_sub_iff_add_le.mpr k)
  rwa [zero_sub, pitch_zero] at this

end AgeCanvas

namespace SplitFrame

lemma pitch (h : SplitFrame A B C) (p : Nat.Primes) (i : ℤ) (x) :
    SplitFrame (((canvas A).pitch p i).frame x)
      (((canvas B).pitch p i).frame x) (((canvas C).pitch p i).frame x) := by
  refine ⟨frame_le.mpr ⟨?_,le_refl _⟩, frame_le.mpr ⟨?_,le_refl _⟩, rfl,rfl,
    congrArg (· + _) h.lo, congrArg (· + _) h.mid, congrArg (· + _) h.hi⟩
  · exact (FBand.shift_le_shift_iff ..).mpr (frame_le.mp h.cle).1
  · exact (FBand.shift_le_shift_iff ..).mpr (frame_le.mp h.dle).1

open Filter

lemma crosses (h : SplitFrame A B C) (p : Nat.Primes) (j : ℤ) {a b} (ab : a ≤ b) :
    ∃ A' B' C' : t.Frame L, SplitFrame A' B' C' ∧
      Cross p (-j) A'.val A.val a b ∧ Cross p (-j) B'.val B.val a b ∧ Cross p (-j) C'.val C.val a b := by
  obtain ⟨x,h₁,h₂,h₃⟩ := (((canvas A).cross_eventually p j ab A.val.pos).and <|
    ((canvas B).cross_eventually p j ab B.val.pos).and <|
    (canvas C).cross_eventually p j ab C.val.pos).exists
  rw [AgeCanvas.recover] at h₁ h₂ h₃
  exact ⟨_,_,_,h.pitch p j x,h₁,h₂,h₃⟩

end SplitFrame

/-- Reduction to a single band, for properties propagating by band splits. -/
lemma frame_induction (r : t.Frame L → t.Frame L → Prop)
    (trans : ∀ {A B C}, A ≤ B → B ≤ C → r A B → r B C → r A C)
    (split : ∀ {A B C}, SplitFrame A B C → r B A ∧ r C A)
    (band : ∀ I : AgeCanvas t L, ∀ {x y}, 0 < x → x ≤ y → r (I.frame x) (I.frame y))
    (le : A ≤ B) : r A B := by
  have base {U : t.Frame L} (age : A.val.age ≤ U.val.age)
      (lo : A.val.band.lo = U.val.band.lo) (hi : A.val.band.hi = U.val.band.hi) : r A U := by
    have eq : (canvas A).frame U.val.age = U :=
      frame_ext (FBand.ext lo hi) ((canvas A).age U.val.pos)
    simpa only [AgeCanvas.recover, eq] using band (canvas A) A.val.pos age
  have aux {U : t.Frame L} (age : A.val.age ≤ U.val.age)
      (lo : A.val.band.lo = U.val.band.lo) (hi : A.val.band.hi ≤ U.val.band.hi) : r A U := by
    rcases hi.eq_or_lt with eq|lt
    · exact base age lo eq
    obtain ⟨V,W,h,e⟩ := frame_split U (lo ▸ A.val.band.lt) lt
    have age' := age.trans h.cage.ge
    have lo' := lo.trans h.lo.symm
    have av : A ≤ V :=
      frame_le.mpr ⟨(FBand.le_iff ..).mpr ⟨lo'.ge,e.ge⟩,age'⟩
    exact trans av h.cle (base age' lo' e.symm) (split h).1
  obtain ⟨bands,age⟩ := frame_le.mp le
  obtain ⟨lo,hi⟩ := (FBand.le_iff ..).mp bands
  rcases lo.eq_or_lt with eq|lt
  · exact aux age eq.symm hi
  obtain ⟨V,W,h,e⟩ := frame_split B lt (A.val.band.lt.trans_le hi)
  have lo' := e.symm.trans h.mid
  have age' := age.trans h.dage.ge
  have hi' := hi.trans h.hi.ge
  have aw : A ≤ W := frame_le.mpr ⟨(FBand.le_iff ..).mpr ⟨lo'.ge,hi'⟩,age'⟩
  exact trans aw h.dle (aux age' lo' hi') (split h).2

end OAI.NumberTheory.Langlands.GaloisReciprocity
