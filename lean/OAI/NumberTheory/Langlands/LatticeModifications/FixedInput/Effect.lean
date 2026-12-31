module

public import OAI.NumberTheory.Langlands.LatticeModifications.FixedInput.Incidence
public import OAI.NumberTheory.Langlands.AG.PBPushAPI.PBAPI
public import OAI.NumberTheory.Langlands.AG.Grass.API
public import OAI.NumberTheory.Langlands.AG.Length
import Mathlib.Topology.Algebra.Polynomial
import OAI.NumberTheory.Langlands.LatticeModifications.Euler.NumericProof
import OAI.NumberTheory.Langlands.LatticeModifications.Contrast.Pair.Components
import OAI.NumberTheory.Langlands.LatticeModifications.Euler.Point
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.NumberTheory.Langlands.AG.Grass.Irred
import OAI.NumberTheory.Langlands.StalkSmooth

/-!
# Degree effect on the volume

For H = λA − μB − t(x − A), vertical degree ∫ H²/2! is
t(λ−μ+t). Thus the full incidence and the graph already differ
on the j² coefficient in the volume formula (unless t(λ−μ+t)=0).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FixedInput

open _root_.CategoryTheory Filter AG Space Contrast Euler Vol
open scoped Topology

variable (k : Type) [Field k]

/-! ## Components -/

section

variable [Grass.API]

lemma baseDim : IntegralDim (X k) 1 :=
  Pair.start_components.baseIntegral

variable {k}

/-- A (possibly pulled-back) second projective bundle over X. -/
lemma two {Y Z : Space k} (D : Pair Y) {u : Z ⟶ D.space} {p : Z ⟶ X k} {j : X k ⟶ Y}
    (sq : IsPullback u p D.π j) : IntegralDim Z 2 := by
  have := (baseDim k).scheme
  have := (baseDim k).irred
  have pX := (baseDim k).proper
  have prop := (Grass.proper_π D.rank.isBundle.isFinite 1).base sq
  have sm : Smooth p := (Grass.smooth_π D.rank.isBundle 1).base sq
  have pure : FibersPureDim (toPt Z) 2 :=
    ((Grass.fibersPureDim_π D.rank 1).base sq).comp
      (Grass.fibersPureDim_π (basePair k).rank 1)
      prop.finiteType.locallyFiniteType.locallyFiniteExpansion
      pX.finiteType.locallyFiniteType.locallyFiniteExpansion sm.flat
  have sch := prop.finiteType.representable.scheme
  have irr : IrreducibleSpace Z.Pt := by
    have := Grass.irreducible_proj (D.rank.pull j) (by decide)
    let e := ptHomeo (IsPullback.isoIsPullback _ _ (Grass.isPullback j D.bundle 1) sq)
    exact e.surjective.irreducibleSpace e.continuous
  have := pt_quasiSober Z
  have sq0 : IsPullback (𝟙 Z) (toPt Z ≫ (ptIso k).hom) (toPt Z) (ptIso k).inv :=
    .of_horiz_isIso ⟨rfl⟩
  have d := pure (Field.toIsField k) sq0
  exact ⟨⟨prop.comp pX, d.dim_le⟩, sch, d.dim_eq, irr, sm.reduced (baseDim k).red⟩

omit [Grass.API] in
lemma apart {Y : Space k} (D : Pair Y) (y : Y (CommAlgCat.of k k)) :
    D.infSec.app y ≠ D.zero.app y := by
  intro h
  let p : PrimeSpectrum k := ⟨⊥, inferInstance⟩
  exact D.disjoint (point y p) ⟨point y p, by rw [ptMap_point, ptMap_point, h]⟩

variable (k)

lemma components : Components k := by
  have cs := two (P k) (.id_horiz _)
  have sep : Separated (prod.fst : Amb k ⟶ Center k) :=
    (baseDim k).proper.separated.base (prod.isPullback ..).flip
  let both : Amb k ⟶ Square k := prod.map (P k).π (𝟙 _)
  have sb : Separated both := Separated.of_comp (g := toPt _) (sep.comp cs.proper.separated)
  let y : X k (CommAlgCat.of k k) := (basePair k).zero.app ()
  exact {
    toEquations := equations k
    base := baseDim k
    source := cs
    square := two (basePair k) (prod.isPullback ..)
    closedReturn := (P k).closed
    closedGraph := ClosedImm.of_comp (ClosedImm.of_isIso (𝟙 (Center k))) sep
    closedVert := ClosedImm.of_comp (ClosedImm.of_isIso (𝟙 (Square k))) sb
    offReturn := ⟨_, apart (P k) y⟩
    offDiagonal := ⟨_, _, apart (basePair k) ()⟩ }

end

/-! ## Vertical restriction -/

lemma mem_H (l m t : ℝ) : H k l m t ∈ I (Amb k) := by
  rw [← pow_one (I _)]
  exact (((((c_same _).smul _).add (((c_same _).pull _).smul _)).pull _).add
    (((c_same _).pull _).smul _)).left

lemma bc_ret_A : bc (ret k) (A k) = B k := by
  -- the subline on return is Q
  rw [A, bc_c, Pic.pull_cls, B]
  let f : ((P k).K.pull (ret k)).sheaf ⟶ (basePair k).Q.sheaf :=
    (QC.pull (ret k)).map (Grass.ι (P k).bundle 1) ≫ QC.fst _ _
  have : IsIso f := by
    apply QC.isIso_of_app_bijective
    intro T y
    change Function.Bijective (fun v : ell ((ret k).app y) => v.val.1)
    constructor
    · intro u v h
      exact Subtype.ext (Prod.ext h
        (((ell_ret y _).mp u.property).trans ((ell_ret y _).mp v.property).symm))
    · intro u
      exact ⟨⟨(u, 0), (ell_ret y _).mpr rfl⟩, rfl⟩
  rw [QC.Line.cls_eq (asIso f)]

lemma bc_vert (l m t : ℝ) :
    bc (vert k) (H k l m t) = (l - m + t) • bc prod.fst (B k) + t • bc prod.snd (B k) := by
  have e : vert k ≫ prod.fst = prod.fst ≫ ret k := rfl
  rw [H, map_add, map_smul, ← bc_comp, e, bc_comp, map_add (bc (ret k)), map_smul, map_smul,
      bc_ret_A, ← bc_comp, show ret k ≫ _ = 𝟙 _ from rfl, bc_id, ← add_smul,
      show l + t + -m = l - m + t by abel, map_smul, ← bc_comp]
  rfl

/-! ## Degree on product of projective lines -/

lemma expand {R : Type*} [CommRing R] [Algebra ℝ R] (s t : ℝ) (x y : R) :
    dp 2 (s • x + t • y) =
      (t ^ 2 / 2) • y ^ 2 + (t * s) • (x * y) + (s ^ 2 / 2) • x ^ 2 := by
  rw [dp_add, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [dp_smul, dp_real, Nat.factorial, smul_smul]

section

variable [Grass.API] [HigherAPI] [PBPushAPI] [ProperAPI] [GLengthExact k]

lemma deg_square (p q : Square k ⟶ X k)
    (sq : IsPullback q p (toPt _) (toPt _)) :
    deg _ (bc p (B k) ^ 2) = 0 := by
  rw [← map_pow]
  have h := deg_hyper_bc (baseDim k).proper (basePair k).rank sq (B k ^ 2) (by decide : 0 < 2)
  rw [pow_zero, mul_one] at h
  rw [h]
  apply deg_vanish (baseDim k).toProperDim
  rw [pow_add, pow_one, pow_two]
  exact Ideal.mul_mem_mul (c_mem _) (c_mem _)

lemma vertical_degree (l m t : ℝ) :
    deg _ (bc (vert k) (dp 2 (H k l m t))) = t * (l - m + t) := by
  have sq := prod.isPullback (X k) (X k)
  have cross : deg (Square k) (bc prod.fst (B k) * bc prod.snd (B k)) = 1 := by
    have h := deg_hyper_bc (baseDim k).proper (basePair k).rank sq.flip (B k)
      (by decide : 1 < 2)
    rw [pow_one] at h
    rw [show bc prod.snd (B k) = _ from bc_c .., Pic.pull_cls, h]
    have u := deg_space (d := 1) (basePair k).rank
    rw [pow_one] at u
    exact u
  rw [map_dp, bc_vert, expand, map_add, map_add, map_smul, map_smul, map_smul,
    deg_square k _ _ sq.flip, deg_square k _ _ sq, cross]
  simp

lemma degree (h : Components k) (l m t : ℝ) :
    integral (incidence h) (dp 2 (H k l m t)) -
    integral (strict h) (dp 2 (H k l m t)) =
      t * (l - m + t) := by
  have diff (x) : integral (incidence h) x - integral (strict h) x = deg _ (bc (vert k) x) := by
    simp [incidence, integral]
  rw [diff, vertical_degree]

end

/-! ## Detect by leading terms -/

lemma initial {a b c : ℝ} (hne : a - b ≠ 0) (hc : c ≠ 0) (n : ℕ) (f g : Polynomial ℝ) :
    ∀ᶠ j in 𝓝[>] (0 : ℝ),
      dp n j * c * a + j ^ (n + 1) * f.eval j ≠ dp n j * c * b + j ^ (n + 1) * g.eval j := by
  let d (j : ℝ) := (n.factorial : ℝ)⁻¹ * c * (a - b) + j * (f.eval j - g.eval j)
  have hd : Continuous d := continuous_const.add
    (continuous_id.mul (f.continuous.sub g.continuous))
  have h0 : d 0 ≠ 0 := by simp [d, n.factorial_ne_zero, hc, hne]
  filter_upwards [self_mem_nhdsWithin, (hd.continuousAt.eventually_ne h0).filter_mono
    nhdsWithin_le_nhds] with j (hj : 0 < j) hj'
  intro h
  apply mul_ne_zero (pow_ne_zero n hj.ne') hj'
  rw [dp, smul_eq_mul, pow_succ] at h
  dsimp [d]
  linear_combination h

public theorem effect_mod [Grass.API] [HigherAPI] [PBPushAPI] [ProperAPI] [GLengthExact k] :
    Effect k where
  components := components k
  degree := degree k _
  volume_ne l m t hne E hE w hw := by
    have F (C : Cycle (Amb k) 2) : Formula E C (fun _ => 1) (H k l m t) w :=
      formula C hE (fun _ => Nat.zero_lt_one) (mem_H k l m t) hw
    obtain ⟨f, hf⟩ := (F (incidence (components k))).leading
    obtain ⟨g, hg⟩ := (F (strict (components k))).leading
    rw [← degree k (components k)] at hne
    have hc : (∏ i, (w i)⁻¹ ^ 1) ≠ 0 :=
      (Finset.prod_pos (fun i _ => pow_pos (inv_pos.mpr (hw i)) _)).ne'
    have hinit := initial hne hc (∑ _ : Fin 2, 1) f g
    filter_upwards [self_mem_nhdsWithin, hinit] with j (hj : 0 < j) h
    rw [hf j hj.le, hg j hj.le]
    exact h

end OAI.NumberTheory.Langlands.LatticeModifications.FixedInput
