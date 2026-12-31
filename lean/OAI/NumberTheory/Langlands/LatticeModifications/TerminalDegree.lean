module

public import OAI.NumberTheory.Langlands.LatticeModifications.Terminal
public import OAI.NumberTheory.Langlands.LatticeModifications.Degree
import OAI.AlgebraicGeometry.Langlands.Affinoid.Rational
import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints

/-!
# Residual degree is locally constant on the analytic spectrum
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AlgebraicGeometry.Langlands

open Affinoid Matrix _root_.OAI.NumberTheory.Langlands.Witt Set

variable {p n : ℕ} [Fact p.Prime] {E K A : Type}
  [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
  [CharP K p] [PerfectRing K p]
  [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid K A] [Nontrivial A]

section

omit [Nontrivial A]

private lemma extends_finite {ι : Type} [Finite ι] [TopologicalSpace ι]
    (f : (A →ₐ[K] K) → ι)
    (h : ∀ i, ∃ a : A, ∀ z, f z = i ↔ 1 ≤ ‖z a‖) :
    ∃ g : Berk A → ι, Continuous g ∧ ∀ z, g (Berk.pt z) = f z := by
  choose a ha using h
  have hex (x : Berk A) : ∃ i, 1 ≤ x (a i) := by
    suffices x ∈ ⋃ i, {y : Berk A | 1 ≤ y (a i)} from mem_iUnion.mp this
    refine (Berk.denseRange_pt (K := K)).induction_on x
      (isClosed_iUnion_of_finite (fun i => isClosed_le continuous_const (Berk.continuous_eval _)))
      (fun z => mem_iUnion.mpr ⟨_, (ha _ _).mp rfl⟩)
  choose g hg using hex
  have uniq (x : Berk A) (i : ι) (hi : 1 ≤ x (a i)) : g x = i := by
    let d : Bool → A := fun b => if b then a i else a (g x)
    obtain ⟨B,w,h⟩ := isRegion_rat K (fun _ => 1) d (by
      intro y hy j; exact ((show 0 < y 1 by simp).trans_le (hy j)).ne')
    obtain ⟨y,-⟩ := h.surj (x := x) (by
      intro j; rw [map_one]; cases j; exact hg x; exact hi)
    have := y.nontrivial
    obtain ⟨z⟩ := nonempty_pt (A := B) K
    have hz (j) : 1 ≤ ‖(z.comp w) (d j)‖ := by simpa using h.mem (Berk.pt z) j
    exact ((ha _ _).mpr (hz false)).symm.trans ((ha _ _).mpr (hz true))
  refine ⟨g,continuous_iff_isClosed.mpr (fun S _ => ?_),fun z => uniq _ _ ((ha _ _).mp rfl)⟩
  have eq : g ⁻¹' S = ⋃ i : S, {x | 1 ≤ x (a i)} := by
    ext x
    rw [mem_iUnion, mem_preimage]
    exact ⟨fun hx => ⟨⟨_,hx⟩,hg x⟩,fun ⟨i,h⟩ => (uniq x _ h).symm ▸ i.property⟩
  rw [eq]
  exact isClosed_iUnion_of_finite (fun _ => isClosed_le continuous_const (Berk.continuous_eval _))

omit [CompleteSpace K] [IsAlgClosed K] [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A] in
private lemma detect_ban (x : Ban K A) :
    ∃ a : A, ∀ z, 1 ≤ ‖Ban.eval z x‖ ↔ 1 ≤ ‖z a‖ := by
  obtain ⟨n,a,g,h⟩ := x.approx (1/2) (by norm_num)
  refine ⟨a,fun z => ?_⟩
  have h₀ := (h z).2.trans_lt (by norm_num : (1:ℝ)/2 < 1)
  rw [← (h z).1,norm_pow,one_le_pow_iff_of_nonneg (norm_nonneg _)
    (pow_pos (expChar_pos K _) _).ne']
  rw [← dist_zero_right, ← dist_zero_right]
  constructor <;> intro he <;> by_contra! het
  · exact he.not_gt ((IsUltrametricDist.dist_triangle_max ..).trans_lt (max_lt h₀ het))
  · exact he.not_gt ((IsUltrametricDist.dist_triangle_max ..).trans_lt
      (max_lt ((dist_comm ..).trans_lt h₀) het))

end

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private abbrev detDeg (g : GL ι (Frame p (Ban K A))) (z : A →ₐ[K] K) : ℤ :=
  Residual.degree (GeneralLinearGroup.map ((Frame.red p K).comp (terminalEval p z)) g)

private lemma terminal_rep (x : Frame p (Ban K A)) :
    ∃ a, ∀ z, Frame.red p K (terminalEval p z x) =
      Laurent.map (unitBall.residue K) (Laurent.map
        (unitBall.map (Ban.eval z).toRingHom (Ban.norm_eval_le z)) a) := by
  obtain ⟨a,ha⟩ := Frame.approx x 1
  refine ⟨a, fun z => ?_⟩
  unfold terminalEval
  rw [← Frame.red_of, ← Frame.map_of (hf := .of_le (fun _ => Ban.norm_eval_le z _)),
    ← sub_eq_zero,← map_sub,← map_sub]
  exact Frame.red_eq_zero (by norm_num) (Frame.map_ideal _ ha)

private lemma detector (g : GL ι (Frame p (Ban K A))) :
    (∃ m, ∀ z, m ≤ detDeg g z) ∧ ∀ i, ∃ x : Ban K A, ∀ z,
      ‖Ban.eval z x‖ ≤ 1 ∧
      (detDeg g z = i → 1 ≤ ‖Ban.eval z x‖) ∧
      (1 ≤ ‖Ban.eval z x‖ → detDeg g z ≤ i) := by
  obtain ⟨a,ha⟩ := terminal_rep g.val.det
  let f (z) := unitBall.map (Ban.eval (K := K) (A := A) z).toRingHom (Ban.norm_eval_le z)
  have ord (z) :
      (Laurent.map (unitBall.residue K) (Laurent.map (f z) a)).ord = ↑(detDeg g z) := by
    rw [detDeg,← Residual.ord_det]
    congr 1
    change _ = (RingHom.mapMatrix _ g.val).det
    rw [← RingHom.map_det,RingHom.comp_apply,ha]
  constructor
  · obtain ⟨m,hm⟩ := a.exists_fil
    exact ⟨m,fun z => by rw [← WithTop.coe_le_coe,← ord,Laurent.le_ord_iff]; exact (hm.map _).map _⟩
  · intro i
    refine ⟨a.digit i,fun z => ?_⟩
    refine ⟨(f z (a.digit i)).property, ?_⟩
    have iff : 1 ≤ ‖Ban.eval z (a.digit i)‖ ↔
        (Laurent.map (unitBall.residue K) (Laurent.map (f z) a)).digit i ≠ 0 := by
      rw [Laurent.digit_map,Laurent.digit_map,Ne,unitBall.residue_eq_zero,not_lt]; rfl
    rw [iff]
    obtain ⟨h,h'⟩ := Laurent.ord_eq_iff.mp (ord z)
    exact ⟨fun e => e ▸ h',fun he => not_lt.mp (fun lt => he (h i lt))⟩

private lemma extends_detDeg (g : GL ι (Frame p (Ban K A))) :
    ∃ d : Berk A → ℤ, Continuous d ∧ ∀ z, d (Berk.pt z) = detDeg g z := by
  obtain ⟨⟨m,hm⟩,h⟩ := detector g
  obtain ⟨⟨n,hn⟩,k⟩ := detector g⁻¹
  have inv (z) : detDeg g⁻¹ z = -detDeg g z := by
    rw [eq_neg_iff_add_eq_zero,detDeg,detDeg,← Residual.degree_mul,← map_mul,inv_mul_cancel,
      map_one,Residual.degree_one]
  let f (z : A →ₐ[K] K) : Icc m (-n) :=
    ⟨detDeg g z,hm z,by specialize hn z; rw [inv] at hn; omega⟩
  have test (i : Icc m (-n)) : ∃ a : A, ∀ z, f z = i ↔ 1 ≤ ‖z a‖ := by
    obtain ⟨x,hx⟩ := h i.val
    obtain ⟨y,hy⟩ := k (-i.val)
    obtain ⟨a,ha⟩ := detect_ban (x*y)
    refine ⟨a,fun z => ?_⟩
    obtain ⟨x₁,x₂,x₃⟩ := hx z
    specialize hy z
    rw [inv,neg_le_neg_iff,neg_inj] at hy
    rw [Subtype.ext_iff,← ha,map_mul,norm_mul]
    exact ⟨fun he => one_le_mul_of_one_le_of_one_le (x₂ he) (hy.2.1 he),fun he =>
      (x₃ (he.trans (mul_le_of_le_one_right (norm_nonneg _) hy.1))).antisymm
        (hy.2.2 (he.trans (mul_le_of_le_one_left (norm_nonneg _) x₁)))⟩
  obtain ⟨d,dc,hd⟩ := extends_finite f test
  exact ⟨_,continuous_subtype_val.comp dc,fun z => congrArg Subtype.val (hd z)⟩

namespace Gauge

local notation "W" => WittVector p (unitBall K)

lemma continuous_degreeAt (g : Gauge n E (Frame p (Ban K A))) (e : E) :
    ∃ d : Berk A → ℤ, Continuous d ∧ ∀ z, d (Berk.pt z) =
      (Coset.mk W (map (terminalEval p z) g)).red.degreeAt e :=
  extends_detDeg (g e)

lemma continuous_redDegree [Finite E] (g : Gauge n E (Frame p (Ban K A))) :
    ∃ d : Berk A → ℤ, Continuous d ∧ ∀ z, d (Berk.pt z) =
      (Coset.mk W (map (terminalEval p z) g)).redDegree := by
  choose d hc h using continuous_degreeAt g
  let := Fintype.ofFinite E
  refine ⟨fun b => ∑ e, d e b,continuous_finsetSum _ (fun e _ => hc e),fun z => ?_⟩
  rw [Coset.redDegree,finsum_eq_sum_of_fintype]
  simp_rw [h]

lemma bounded_terminal [Finite E] (g : Gauge n E (Frame p (Ban K A))) :
    ∃ m, ∀ z, (Coset.mk W (map (terminalEval p z) g)).Bounded m := by
  have entries (x : Gauge n E (Frame p (Ban K A))) : ∃ m, ∀ z,
      (matrix (map (Frame.red p K) (map (terminalEval p z) x))).Fil m := by
    choose a ha using fun i : E × Fin n × Fin n => terminal_rep ((x i.1).val i.2.1 i.2.2)
    choose b hb using fun i => (a i).exists_fil
    obtain ⟨m,hm⟩ := (finite_range b).bddBelow
    refine ⟨m,fun z e i j => ?_⟩
    change Laurent.Fil (Frame.red p K (terminalEval p z ((x e).val i j))) _
    rw [ha (e,i,j)]
    exact (((hb _).weaken (hm (mem_range_self _))).map _).map _
  obtain ⟨a,ha⟩ := entries g
  obtain ⟨b,hb⟩ := entries g⁻¹
  refine ⟨-(min a b),fun z => ⟨(ha z).weaken (by simp),?_⟩⟩
  rw [← map_inv, ← map_inv]
  exact (hb z).weaken (by simp)

end Gauge
end OAI.NumberTheory.Langlands.LatticeModifications
