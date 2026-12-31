module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Dawn
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.ArcOps
import OAI.NumberTheory.Langlands.TapePrimes

/-!
# The scale and address substitutions at a diagonal spot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open ArithmeticIntersections

variable {R : Arith} {K : Sky} (S : Seat R K)

open TimeGroup Filter _root_.MeasureTheory Seat

def drift {Z : Type} [Group Z] (b : Bool) (z a : Z) : Z :=
  if b then 1 else z * a⁻¹

def jump (b : Bool) : ℤ := if b then -1 else 1

variable (b : Bool) (l : Nat.Primes) (e : S.P.Eval l) (z : K.Z)

abbrev slideBy := drift b z (S.m.alpha l e)

def flash := address b z 1 * slideBy S b l e z

theorem right_flash (p : Profile K.G) (u : K.Z) :
    p.right (slideBy S b l e z) (u * flash S b l e z) = p (address b z u) := by
  rw [Profile.right_apply, flash, ← mul_assoc, mul_inv_cancel_right]
  cases b <;> simp [address]

theorem hop_flash (u : K.Z) :
    S.hop l (jump b) e (u * flash S b l e z) = u * flash S (!b) l e z := by
  cases b <;> simp [hop, jump, flash, address, slideBy, drift, mul_assoc]

theorem factor_pos {G : Type} (z : TimeGroup G) : 0 < deltaPrime l * scale z := by
  apply mul_pos _ (scale_pos _)
  rw [deltaPrime, ← exp_logPrime]
  exact div_pos (by linarith [tapeBandwidth_lt_logPrime l]) (Real.exp_pos _)

theorem rate_flash (u : K.Z) :
    rate l (jump b) (u * flash S b l e z).1.toAdd =
      deltaPrime l * scale z * scale u := by
  have h := tapeBandwidth_lt_logPrime l
  rw [rate, deltaPrime, ← exp_logPrime]
  cases b
  · rw [min_eq_left (by simp [jump]; linarith)]
    simp [flash, address, slideBy, drift, PrimeMotion.alpha, scale, Real.exp_add, Real.exp_neg]
    ring
  · rw [min_eq_right (by simp [jump]; linarith)]
    simp [jump, flash, address, slideBy, drift, scale, Real.exp_add, Real.exp_neg]
    ring

abbrev liftAt (p : Profile K.G) := p.right (slideBy S b l e z)

theorem contact_flash (p f : Profile K.G) :
    S.contact l (jump b) e (liftAt S b l e z p) (liftAt S (!b) l e z f) =
      deltaPrime l * scale z * gleam b p f z := by
  rw [contact, ← integral_mul_right_eq_self _ (flash S b l e z), gleam_apply, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [rate_flash, hop_flash, liftAt, liftAt, right_flash, right_flash]
  ring

theorem tall_flash {p f : Profile K.G} {d : ℝ} (h : Deep b p f z d) :
    S.Tall l (jump b) e (liftAt S b l e z p) (liftAt S (!b) l e z f)
      (deltaPrime l * scale z * d) := by
  filter_upwards with v
  obtain ⟨u,rfl⟩ := mul_right_surjective (flash S b l e z) v
  rw [rate_flash, hop_flash, liftAt, liftAt, right_flash, right_flash]
  intro hp hf
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left (h u hp hf) (factor_pos l z).le)

theorem cross_flash {p f : Profile K.G} {d : ℝ} (h : Buried b p f z d) :
    S.Cross l (jump (!b)) e (liftAt S (!b) l e z f) (liftAt S b l e z p)
      (deltaPrime l * scale z * d) := by
  filter_upwards with v
  obtain ⟨u,rfl⟩ := mul_right_surjective (flash S (!b) l e z) v
  rw [rate_flash, hop_flash, Bool.not_not, liftAt, liftAt, right_flash, right_flash]
  intro hf
  exact (mul_le_mul_of_nonneg_left (h u hf) (factor_pos l z).le).trans_eq (by ring)

theorem twin_high (p f : Profile K.G) :
    ∀ᶠ l in cofinite, ∀ e, Twin K l (-1) (liftAt S true l e z p) (liftAt S false l e z f) := by
  let U := tsupport p ∪ tsupport (f.right z)
  have h : IsCompact U := p.hasCompactSupport.union (f.right z).hasCompactSupport
  have c : Continuous (fun w : K.Z => w.1.toAdd) := by fun_prop
  obtain ⟨a,ha⟩ := h.bddBelow_image c.continuousOn
  obtain ⟨b,hb⟩ := h.bddAbove_image c.continuousOn
  have hit {w : K.Z} (hw : w ∈ U) : w.1.toAdd ∈ Set.Icc a b :=
    ⟨ha (Set.mem_image_of_mem _ hw),hb (Set.mem_image_of_mem _ hw)⟩
  filter_upwards [tendsto_logPrime.eventually (eventually_gt_atTop (b-a))] with l hl
  intro e
  refine ⟨by decide, a,b,hl, ?_,?_⟩
  · filter_upwards with w
    simp [liftAt,slideBy,drift]
    exact fun hw => hit (Or.inl (subset_tsupport p hw))
  · filter_upwards with w
    intro hw
    change liftAt S false l e z f w ≠ 0 at hw
    have hz : f.right z (w * S.m.alpha l e) ≠ 0 := by
      simpa [liftAt,slideBy,drift,mul_assoc] using hw
    have hs := hit (Or.inr (subset_tsupport (f.right z) hz))
    simp [PrimeMotion.alpha,Set.mem_Icc] at hs
    constructor <;> push_cast <;> linarith

theorem twin_flash (p f : Profile K.G) :
    ∀ᶠ l in cofinite, ∀ e,
      Twin K l (jump b) (liftAt S b l e z p) (liftAt S (!b) l e z f) := by
  cases b
  · filter_upwards [twin_high S z f p] with l h
    exact fun e => (h e).flip
  · exact twin_high S z p f

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
