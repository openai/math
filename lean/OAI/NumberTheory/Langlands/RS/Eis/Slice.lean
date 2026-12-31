module

public import OAI.NumberTheory.Langlands.RS.Eis.Levi
public import OAI.NumberTheory.Langlands.RS.BigCell
public import OAI.NumberTheory.Langlands.RS.Poincare
import OAI.NumberTheory.Langlands.AdelicIwasawa
import OAI.NumberTheory.Langlands.FastGL
import OAI.MeasureTheory.Langlands.HaarSquareUnfolding

/-!
# Slice on N and Whittaker unfolding

With big-cell support at one place, Poincaré summation on N reindexes to
a series over rational elements of N modulo the Levi. We may therefore
unfold the Whittaker integral through the Haar square. It becomes the
integral of the Levi slice. We record absolute convergence of this
last integral.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RS

open _root_.MeasureTheory Filter Topology MGL

namespace Eis

open GroupTheory.Langlands MeasureTheory.Langlands

open scoped FastGL

variable {a b n : ℕ} (h : a+b=n)
local notation "s" => Blocks.bin a b h
local notation "P" => Blocks.lower s
variable {F : Type} [Field F] [NumberField F]
local notation "N" => unip n (Adele F)
local notation "U" => unip n F
local notation "G" => MGL n (Adele F)
local notation "D" => PairN a b (Adele F)

variable {A : Family n F} {φ : Realization A} {ψ : AddCharacter (Adele F)}

def Big (f : G → ℂ) := ∃ v : Place F, ∀ g, f g ≠ 0 → InCell s (eval v g)

def piece (ψ : AddCharacter (Adele F)) (f : G → ℂ) (u : N) :=
  f u.val * (ψ.whit u)⁻¹

def slice (ψ : AddCharacter (Adele F)) (f : G → ℂ) (u : N) :=
  ∫ x, piece ψ f (levi h x * u) ∂(dperiod a b F)

lemma slice_one (f : G → ℂ) : slice h ψ f 1 = leviPeriod h ψ f := by
  simp only [slice, piece, mul_one, whit_levi, mul_inv, ← mul_assoc]
  rfl

local notation "Q" => MGL n F ⧸ P F
local notation "J" => U ⧸ MonoidHom.range (levi h (R := F))

private def orbit (j : J) : Q := leftMk (P F) (leftOut j).val

omit [NumberField F] in
private lemma orbit_inj : Function.Injective (orbit h (F := F)) := by
  intro j k e
  rw [← leftMk_leftOut j, ← leftMk_leftOut k, leftMk_eq]
  exact (levi_iff h _).mpr (leftMk_eq.mp e)

private lemma support {x : A.Vec} (hx : Big h (φ x)) (u : N) (q : Q)
    (hne : pTerm φ x u.val q ≠ 0) : q ∈ Set.range (orbit h) := by
  obtain ⟨v,hv⟩ := hx
  have cell : InCell s (leftOut q) := by
    have z := hv _ hne
    rw [map_mul, eval_rat] at z
    exact (inCell_map ..).mp ((inCell_mul_unip s _
      ⟨_, mem_unip_iff_eval.mp u.prop v⟩).mp z)
  obtain ⟨r,hr⟩ := exists_unip_of_inCell h _ cell
  rw [leftMk_leftOut] at hr
  let j : J := leftMk _ r
  refine ⟨j, Eq.trans ?_ hr.symm⟩
  exact leftMk_eq.mpr ((levi_iff h (leftOut j * r⁻¹)).mp
    (leftMk_eq.mp (leftMk_leftOut j)))

variable (hφ : PeriodicSeed ((Blocks.bin a b h).lower F) φ) (hψ : ψ.IsGlobal)

include hψ in
private lemma whit_unr (γ : U) : ψ.whit (unr n F γ) = 1 := by
  rw [ψ.whit_apply]
  change (ψ (simpleSum (MGL.map (algebraMap F (Adele F)) γ.val)) : ℂ) = 1
  rw [simpleSum_map, hψ.2, Circle.coe_one]

include hφ hψ

private lemma term (x : A.Vec) (u : N) (j : J) :
    piece ψ (φ x) (unr n F (leftOut j) * u) =
      pTerm φ x u.val (orbit h j) * (ψ.whit u)⁻¹ := by
  rw [piece, map_mul, whit_unr hψ, one_mul]
  congr 1
  exact (leftOut_leftMk (H := P F) (fun e => φ x (rat e * u.val))
    (fun z e => by simp only [map_mul, mul_assoc, hφ.ratS x z]) _).symm

private lemma series {x : A.Vec} (hx : Big h (φ x)) (u : N) :
    (∑' j : J, piece ψ (φ x) (unr n F (leftOut j) * u)) =
      piece ψ (hφ.sum x) u := by
  simp only [term h hφ hψ, tsum_mul_right]
  rw [(orbit_inj h).tsum_eq (fun q => support h hx u q)]
  rfl

lemma piece_rat (x : A.Vec) (d) (u : N) :
    piece ψ (φ x) (unr n F (levi h d) * u) = piece ψ (φ x) u := by
  rw [piece, piece, map_mul, whit_unr hψ, one_mul]
  exact congrArg (· * (ψ.whit u)⁻¹) (hφ.ratS x ⟨_, levi_mem h d⟩ u.val)

omit hφ hψ in
lemma piece_continuous (ψ : AddCharacter (Adele F)) {f : G → ℂ}
    (h : Continuous f) : Continuous (piece ψ f) :=
  (h.comp continuous_subtype_val).mul
    (ψ.continuous_whit.inv₀ fun u => ψ.whit_ne_zero u)

variable [HaveUnipotentDHaar F]

private lemma absolute {x : A.Vec} (hx : Big h (φ x)) :
    Integrable (fun u => ∑' j : J, ‖piece ψ (φ x) (unr n F (leftOut j) * u)‖)
      (unipDHaar n F) := by
  let b := fun u : N => ∑' q : Q, ‖pTerm φ x u.val q‖
  have cont : Continuous b := (hφ.continuous_absSum x).comp continuous_subtype_val
  have per : LeftPeriodic (unr n F).range b := by
    rintro _ ⟨u,rfl⟩ v
    exact hφ.sum_rat norm x u.val v.val
  obtain ⟨C,hC⟩ := (period n F).upper cont per
  have := (period n F).prob
  have hi : Integrable b (unipDHaar n F) :=
    (integrable_const C).mono' cont.aestronglyMeasurable (Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (show 0 ≤ b u from tsum_nonneg fun q => norm_nonneg _)]
      exact hC u)
  refine hi.congr (Eventually.of_forall fun u => ?_)
  symm
  simp only [term h hφ hψ, norm_mul, norm_inv, AddCharacter.norm_whit, inv_one, mul_one]
  exact (orbit_inj h).tsum_eq (f := fun q => ‖pTerm φ x u.val q‖)
    (fun q hq => support h hx u q (norm_ne_zero_iff.mp hq))

lemma open_whittaker {x : A.Vec} (hx : Big h (φ x)) :
    Integrable (slice h ψ (φ x)) (outer h F) ∧
    whittakerCoeff ψ (hφ.sum x) 1 = ∫ u, slice h ψ (φ x) u ∂(outer h F) := by
  have e : whittakerCoeff ψ (hφ.sum x) 1 =
      ∫ u, ∑' j : J, piece ψ (φ x) (unr n F (leftOut j) * u) ∂(unipDHaar n F) := by
    simp only [whittakerCoeff, mul_one, series h hφ hψ hx]
    rfl
  rw [e]
  refine unfold_square (period n F).emb (levi_injective h) (levi_closed h).continuous.measurable
    (square h) (period n F).quotient (haar_outer h) levi_period.quotient rfl
    (piece_continuous ψ (φ.continuous x)).stronglyMeasurable (piece_rat h hφ hψ x) ?_
    (absolute h hφ hψ hx)
  intro u
  simp only [term h hφ hψ]
  exact (((hφ.summable x u.val).comp_injective (orbit_inj h)).mul_right _).norm

omit [HaveUnipotentDHaar F] in
private lemma periodic (x : A.Vec) (u : N) :
    LeftPeriodic (drat a b F).range (fun z => piece ψ (φ x) (levi h z * u)) := by
  rintro _ ⟨d,rfl⟩ z
  have sq : levi h (drat a b F d) = unr n F (levi h d) :=
    DFunLike.congr_fun (square h) d
  simp only [map_mul, sq, mul_assoc, piece_rat h hφ hψ]

lemma slice_continuous (x : A.Vec) : Continuous (slice h ψ (φ x)) := by
  refine levi_period.toIsPeriod.continuous ?_ (periodic h hφ hψ x)
  exact (piece_continuous ψ (φ.continuous x)).comp
    (((levi_closed h).continuous.comp continuous_snd).mul continuous_fst)

lemma slice_inv (x : A.Vec) (u v : N) (hv : v.val ∈ P (Adele F)) :
    slice h ψ (φ x) (v * u) = slice h ψ (φ x) u := by
  obtain ⟨z,rfl⟩ := (levi_iff h v).mpr hv
  have e := levi_period.invariant ((piece_continuous ψ (φ.continuous x)).comp
    ((levi_closed h).continuous.mul continuous_const)) (periodic h hφ hψ x u) z
  simpa only [slice, Function.comp_apply, Pi.mul_apply, map_mul, mul_assoc] using e

omit hφ hψ [HaveUnipotentDHaar F] in
lemma slice_mul (t : G → ℝ) (ht : ∀ (p : P (Adele F)) g, t (p.val * g) = t g)
    {f g : G → ℂ} (he : ∀ x, g x = t x * f x) (u : N) :
    slice h ψ g u = t u.val * slice h ψ f u := by
  rw [slice, slice, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have eq : t (levi h z * u).val = t u.val := ht ⟨_,levi_mem h z⟩ _
  change piece ψ g _ = _ * piece _ _ _
  rw [piece, piece, he, eq, mul_assoc]

end Eis

end OAI.NumberTheory.Langlands.RS
