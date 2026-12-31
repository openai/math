module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Store.Close
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Orchestra.Produce
public import OAI.ArithmeticGeometry.Langlands.PlusSt.DescendSplit
import OAI.NumberTheory.Langlands.TateBasic
import OAI.NumberTheory.Langlands.PadicLocalField
import OAI.NumberTheory.Langlands.FRep.Continuous

/-!
Enlarge coefficient field and use descent.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands OAI.NumberTheory.Langlands FF _root_.Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Orchestra

open PlusSt PlusSt LinearAlgebra.Langlands.MatrixTape LinearAlgebra.Langlands.MatrixTape Studio Store

variable {p : ℕ}[Fact p.Prime] {ι : Type}[Fintype ι] {d : ι → ℕ}

set_option backward.isDefEq.respectTransparency.types false in
private lemma label {k n : ℕ} {b : ℤ} {s : Multiset ℤ}
    (h : s.card = n) (r : ∀ j ∈ s, j ∈ Set.Icc (b - k) b) :
    ∃ w : Fin n → Fin (k + 1), s = Finset.univ.val.map (fun j => b - ((w j).val : ℤ)) := by
  subst n
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.card_cons]
    obtain ⟨w, e⟩ := ih (fun j m => r _ (Multiset.mem_cons_of_mem m))
    obtain ⟨low, hi⟩ := r a (by simp)
    let v : Fin (k + 1) := ⟨(b - a).toNat, by omega⟩
    have hv : b - (v.val : ℤ) = a := by simp [v]; omega
    refine ⟨Fin.cons v w, ?_⟩
    rw [Fin.univ_succ]
    simpa [Function.comp_def, hv] using congrArg (a ::ₘ ·) e

private lemma count {K : Type}[Field K] {k n : ℕ} {b : ℤ} {s : Multiset ℤ}
    {w : Fin n → Fin (k + 1)} (e : s = Finset.univ.val.map (fun j => b - ((w j).val : ℤ)))
    (t : ℕ) (x : K) :
    (∑ j, if (w j).val = t then x else 0) = x * s.count (b - t) := by
  rw [e, Multiset.count_map]
  change _ = x*↑(Finset.univ.filter (fun a => b - t = b - (w a).val)).card
  rw [Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [eq_comm]

section
variable {L : Type}[NontriviallyNormedField L]
variable {f : Frame p d (QpBar p)} {f' : Frame p d L} {e : L→+* QpBar p}
variable (he : Isometry e) (m : f'.MapsTo e f)
include he

private lemma norm_pi {I : Type}[Fintype I] {x : I → L} {y : I → QpBar p} (eq : ∀ i, e (x i) = y i) :
    ‖x‖ = ‖y‖ := by
  have h (i) : ‖x i‖ = ‖y i‖ := by rw [← eq, he.norm_map_of_map_zero (map_zero e)]
  exact le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => (h i).le.trans (norm_le_pi_norm _ i))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => (h i).ge.trans (norm_le_pi_norm _ i))

include m
private lemma basic (h : f.Basic) : f'.Basic where
  dim_pos := h.dim_pos
  cold_norm := (norm_pi he m.cold_map).trans h.cold_norm
  hot_norm := (norm_pi he m.hot_map).trans h.hot_norm
  integral g := by
    refine (norm_pi he ?_).le.trans (h.integral g)
    rintro ⟨i, j, k⟩
    exact Matrix.ext_iff.mpr (m.rho_map g i) j k
  orthog := by
    apply he.injective
    simp_rw [map_zero, map_sum, map_mul, m.cold_map, m.hot_map, map_natCast]
    exact h.orthog

end

variable [Theory][Theta][Divisors][TLaws][WittData]
variable [PeriodRings][PeriodRingModel][PeriodRealization][GeoAPI][SplitFrameAPI]
variable [Index.Laws][Digit.PeriodAPI]

theorem supply
    (lf : ∀ (p : ℕ)[Fact p.Prime], LExt.Theory p) (flow : ∀ (p : ℕ)[Fact p.Prime], Flow p) :
    Supply (fun _ _ => Venue.Physical) := by
  intro p hp ι fin d f k sharp h
  obtain ⟨τ, b, X, hx, bases, r, sharpcond⟩ := h.geometric
  choose c hc using bases
  have card (i) : ((X i).localHT τ).card = d i :=
    ((hx i).localHT_card τ).trans
      ((Module.finrank_eq_card_basis (c i)).trans (Fintype.card_fin _))
  choose w lab using fun i => label (card i) (r i)
  choose S ready using fun i => frame (X i) (hx i) b (c i) τ (w i) (lab i)
  classical
  refine ⟨Finset.univ.biUnion S, fun L _ _ _ e he sub f' m => ?_⟩
  let := lf p
  have pn : ‖(p : L)‖ = (p : ℝ)⁻¹ := by
    rw [← he.norm_map_of_map_zero (map_zero e), map_natCast,
        ← map_natCast (algebraMap ℚ_[p] (QpBar p)) p, norm_algebraMap, norm_one, mul_one]
    exact Padic.norm_p
  let := padicAlgebra p L pn
  have matchρ (i g) : (f'.rho g i).map e = LinearMap.toMatrix (c i) (c i) ((X i).ρ g) :=
    (m.rho_map g i).trans (hc i g).symm
  have sub' (i) : (↑(S i) : Set _) ⊆ Set.range e :=
    fun _ x => sub (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, x⟩)

  refine works_split (flow p) (basic he m h.toBasic) ?_
     (continuous_cycloPowOver ℚ_[p] p L (isometry_algebraMap _ _).continuous (-b)) ?_
     (fun i => (ready i L e he (sub' i) _ (matchρ i)).some) ?_
  · intro i j l
    apply he.isEmbedding.continuous_iff.mpr
    exact ((hx i).isContinuous.matrix (c i) |>.matrix_elem j l).congr
      (fun g => (Matrix.ext_iff.mpr (matchρ i g) j l).symm)
  · intro g
    rw [cycloPowOver_apply, norm_zpow, norm_algebraMap, norm_one, mul_one]
    change ‖(cyclo ℚ_[p] p g).val‖ ^ (-b) = 1
    rw [PadicInt.norm_units, one_zpow]
  · intro sh t
    simp_rw [count (lab _)]
    apply he.injective
    simp_rw [map_zero, map_sum, map_mul, m.cold_map, m.hot_map, map_natCast]
    exact sharpcond sh _

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Orchestra
