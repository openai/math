module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.GraphQuad
public import OAI.NumberTheory.Langlands.ScorePiece
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.LossSlots
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.LegPair

/-!
# Graph cost for scalar slot loss on a short band

At evaluations the kernel is the (unshifted) contact coefficient.
At the aggregate it is the mean contact coefficient.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Price _root_.MeasureTheory

variable {K : GField} {b : ℝ}

section

/-- One sector kernel. -/
def bandKernel (v : FinPlace K) (g : K.G) := coeff v 0 1 g

lemma bandKernel_coeff (v : FinPlace K) (g h : K.G) :
    bandKernel v (g⁻¹ * h) = coeff v 0 g h := by
  unfold bandKernel coeff
  have he : Matched v 0 1 (g⁻¹ * h) = Matched v 0 g h := by simp [Matched]
  split_ifs with h1 h2 <;> simp_all

lemma graph_bandKernel (v : FinPlace K) : GraphKernel (bandKernel v) where
  nonneg _ := coeff_nonneg ..
  inv g := by
    rw [← mul_one g⁻¹,bandKernel_coeff]
    simpa [bandKernel] using coeff_swap v 0 g 1
  one := coeff_self ..

lemma leg_stamp (I : FBand b) (g : K.G) (x : ℝ) :
    leg I.lo I.len g x = stamp I g x := by
  simp [leg,stamp,FBand.len]

variable {v : FinPlace K} {I : FBand b}

lemma overlap_stamp (hs : I.len ≤ logPrime v.p) (g h : K.G) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    overlap v (stamp I g x) (stamp I h y) =
      I.moment / Nat.card K.G * (x * y * bandKernel v (g⁻¹ * h)) := by
  have ho := overlap_leg (x := I.lo) (a := x) hs 0 g h hy
  simp only [Int.cast_zero, zero_mul, add_zero, leg_stamp, stamp_moment, max_eq_left hx] at ho
  rw [ho, bandKernel_coeff]
  ring

lemma crossSum_stamps (hv : OverlapRules v) (hs : I.len ≤ logPrime v.p)
    {a : K.G → ℝ} (ha : 0 ≤ a) :
    crossSum v (stamps I a) = I.moment / Nat.card K.G * graphQuad (bandKernel v) a := by
  have he g h : overlap v (stamps I a g) (stamps I a h) =
      I.moment / Nat.card K.G * (a g * a h * bandKernel v (g⁻¹ * h)) :=
    overlap_stamp hs g h (ha _) (ha _)
  have hz g : overlap v (stamps I a g) (stamps I a g) = 0 := by
    simp [he,(graph_bandKernel v).one]
  rw [hv.crossSum_of_diag_zero _ hz]
  simp only [he, ← Finset.mul_sum, graphQuad, mul_div_assoc]

end

variable {R : Arith} {u : R.Place}

/-- Sector law at a prime. -/
structure Sectors (σ : u.Eval → FinPlace K) (p : Nat.Primes) : Prop where
  loc : IsLocallyConstant σ
  prime (e : u.Eval) : (σ e).p = p

def meanKernel (σ : u.Eval → FinPlace K) (g : K.G) : ℝ :=
  ∫ e, bandKernel (σ e) g ∂u.law

lemma graph_meanKernel (σ : u.Eval → FinPlace K) : GraphKernel (meanKernel σ) :=
  graphKernel_integral fun _ => graph_bandKernel _

variable {σ : u.Eval → FinPlace K} {p : Nat.Primes}

lemma Sectors.integrable (h : Sectors σ p) (f : FinPlace K → ℝ) :
    Integrable (fun e => f (σ e)) u.law :=
  (h.loc.comp f).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma Sectors.graphQuad_mean (h : Sectors σ p) (a : K.G → ℝ) :
    graphQuad (meanKernel σ) a = ∫ e, graphQuad (bandKernel (σ e)) a ∂u.law :=
  graphQuad_integral (fun g => h.integrable fun v => bandKernel v g) a

variable [R.Coherent]

/-- Stamp loss formula with a kernel `k` and a rank multiplier `r`. -/
structure StampLoss (s : Arith.Specialization u) (len : R.C → ℝ)
    (X : R.Bundle) (r w : ℝ) (P : Profile K.G → X.Cut)
    (I : FBand b) (k : K.G → ℝ) : Prop extends GraphKernel k where
  formula {a : K.G → ℝ} (ha : 0 ≤ a) (hw : (coat I a).mass ≤ w) :
    s.lossAt len X (fun g => P (stamps I a g)) =
      r * (I.moment / Nat.card K.G) * graphQuad k a

namespace StampLoss

variable {s : Arith.Specialization u} {X : R.Bundle} {r w : ℝ}
    {P : Profile K.G → X.Cut} {I : FBand b}

lemma eval (h : LossSlots s X r w P σ) (e : u.Eval) (hs : I.len ≤ logPrime (σ e).p) :
    StampLoss s e.len X r w P I (bandKernel (σ e)) where
  toGraphKernel := graph_bandKernel _
  formula ha hw := by
    rw [s.lossAt_eval, h.eval_loss (stamps_fits hw),
      crossSum_stamps (h.rules e) hs ha, mul_assoc]

lemma total (h : LossSlots s X r w P σ) (hp : Sectors σ p) (hs : I.len ≤ logPrime p) :
    StampLoss s u.len X r w P I (meanKernel σ) where
  toGraphKernel := graph_meanKernel _
  formula ha hw := by
    rw [s.lossAt_len, h.loss (stamps_fits hw), hp.graphQuad_mean, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun e => ?_)
    have hs' : I.len ≤ logPrime (σ e).p := by rwa [hp.prime]
    dsimp only
    rw [crossSum_stamps (h.rules e) hs' ha, mul_assoc]

variable {len : R.C → ℝ} {k : K.G → ℝ}

omit [R.Coherent] in
lemma matrix (h : StampLoss s len X r w P I k)
    {c : K.G → ℝ} (hw : (coat I c).mass ≤ w) :
    MatrixCost (fun a => s.lossAt len X (fun g => P (stamps I a g))) c 0 :=
  graphQuad_matrix fun _ ha => h.formula ha.1
    ((Profile.mass_le_mass (coat_le_coat le_rfl ha.2)).trans hw)

end StampLoss

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
