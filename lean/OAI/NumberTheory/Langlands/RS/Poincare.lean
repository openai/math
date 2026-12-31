module

public import OAI.NumberTheory.Langlands.RS.Moderate
public import OAI.NumberTheory.Langlands.RS.Packet
public import OAI.GroupTheory.Langlands.LeftActionCosets
import OAI.NumberTheory.Langlands.DiscreteHaarUnfolding

/-!
# Periodize a realization over rational cosets
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.RS

open GroupTheory.Langlands

open _root_.MeasureTheory Filter Topology MGL

open Function

variable {n : ℕ} {F : Type} [Field F] [NumberField F] {A : Family n F}

/-- Pullback of a realization along the coset summation variable. -/
def pTerm (φ : Realization A) (x : A.Vec) (g : MGL n (Adele F))
    {S : Subgroup (MGL n F)} (q : MGL n F ⧸ S) : ℂ :=
  φ x (rat (leftOut q) * g)

/-- Criterion for absolutely convergent Poincaré series. -/
structure PeriodicSeed (S : Subgroup (MGL n F)) (φ : Realization A) : Prop where
  ratS (x) (γ : S) (g) : φ x (rat γ * g) = φ x g
  major [DecidableEq (Place F)] (x) (v) (y) :
    ∃ (d : ℕ) (B : MGL n F ⧸ S → ℝ), (∀ q, 0 ≤ B q) ∧ Summable B ∧
      ∀ᶠ z in 𝓝 y, ∀ g q,
        ‖pTerm φ (update x v z) g q‖ ≤ B q * height g ^ d
  hcont : Continuous (height (n := n) (F := F))

namespace PeriodicSeed

variable {S : Subgroup (MGL n F)} {φ : Realization A} (h : PeriodicSeed S φ)
include h

lemma bound (x) :
    ∃ (d : ℕ) (B : MGL n F ⧸ S → ℝ), (∀ q, 0 ≤ B q) ∧ Summable B ∧
      ∀ g q, ‖pTerm φ x g q‖ ≤ B q * height g ^ d := by
  classical
  let v : Place F := Classical.ofNonempty
  obtain ⟨d,B,hn,hs,he⟩ := h.major x v (x v)
  exact ⟨d,B,hn,hs,by simpa using he.self_of_nhds⟩

lemma summable (x g) : Summable (pTerm (S := S) φ x g) := by
  obtain ⟨d,B,-,hs,hb⟩ := h.bound x
  exact (hs.mul_right _).of_norm_bounded (hb g)

variable {E : Type} [NormedAddCommGroup E] [CompleteSpace E]

lemma continuous_sum_update [DecidableEq (Place F)] (x v)
    {t : ℂ → E} (ct : Continuous t) (ht : ∀ z, ‖t z‖ ≤ ‖z‖) :
    Continuous fun p : (A v).V × MGL n (Adele F) =>
      ∑' q, t (pTerm (S := S) φ (update x v p.1) p.2 q) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  obtain ⟨d,B,hn,hs,he⟩ := h.major x v p.1
  let K := height p.2 ^ d + 1
  let f (q : MGL n F ⧸ S) (r : (A v).V × MGL n (Adele F)) :=
    t (pTerm φ (update x v r.1) r.2 q)
  have cf (q) : Continuous (f q) :=
    ct.comp ((φ.continuous_update x v).comp
      (continuous_fst.prodMk (continuous_const.mul continuous_snd)))
  have hk : ∀ᶠ r in 𝓝 p, height r.2 ^ d < K :=
    (((h.hcont.pow d).comp continuous_snd).tendsto p).eventually
      (gt_mem_nhds (lt_add_one _))
  have nh : {r | ∀ q, ‖f q r‖ ≤ B q * K} ∈ 𝓝 p := by
    filter_upwards [(continuous_fst.tendsto p).eventually he, hk] with r hr hr'
    exact fun q => (ht _).trans <| (hr _ q).trans (mul_le_mul_of_nonneg_left hr'.le (hn q))
  exact (continuousOn_tsum (fun q => (cf q).continuousOn) (hs.mul_right K)
    (s := {r | ∀ q, ‖f q r‖ ≤ B q * K}) (fun q _ hr => hr q)).continuousAt nh

lemma continuous_absSum (x) :
    Continuous fun g => ∑' q, ‖pTerm (S := S) φ x g q‖ := by
  classical
  let v : Place F := Classical.ofNonempty
  have c := h.continuous_sum_update x v continuous_norm (by simp)
  simpa [comp_def] using c.comp
    ((continuous_const (y := x v)).prodMk (continuous_id' (X := MGL n (Adele F))))

omit [CompleteSpace E] in
lemma sum_rat (t : ℂ → E) (x) (γ : MGL n F) (g) :
    (∑' q, t (pTerm (S := S) φ x (rat γ * g) q)) =
      ∑' q, t (pTerm (S := S) φ x g q) := by
  simpa only [pTerm, map_mul, mul_assoc] using
    tsum_leftOut_mul (f := fun a => t (φ x (rat a * g))) S
      (fun s a => by rw [map_mul, mul_assoc, h.ratS]) γ

/-- Realization by summing over rational cosets. -/
def sum : Realization A where
  toFun x g := ∑' q, pTerm (S := S) φ x g q
  equivariant x g k := by
    refine tsum_congr fun q => ?_
    rw [pTerm, pTerm, ← mul_assoc, φ.equivariant x _ k]
  add x v y z g := by
    rw [← (h.summable ..).tsum_add (h.summable ..)]
    exact tsum_congr fun _ => φ.add ..
  smul x v c y g := by
    rw [smul_eq_mul, ← tsum_mul_left]
    exact tsum_congr fun _ => φ.smul ..
  continuous_update x v :=
    h.continuous_sum_update x v continuous_id' (fun _ => le_rfl)

lemma sum_apply (x g) :
    h.sum x g = ∑' q, pTerm (S := S) φ x g q := rfl

lemma sum_moderate (x) : IsModerate (h.sum x) where
  continuous := h.sum.continuous x
  rat := h.sum_rat id x
  bound := by
    obtain ⟨d,B,hn,hs,hb⟩ := h.bound x
    refine ⟨d, (∑' q, B q) + 1, add_pos_of_nonneg_of_pos (tsum_nonneg hn) zero_lt_one, fun g => ?_⟩
    rw [add_mul, one_mul, ← tsum_mul_right, sum_apply]
    refine le_add_of_le_of_nonneg ?_ (pow_nonneg (height_pos g).le _)
    exact (norm_tsum_le_tsum_norm (h.summable x g).norm).trans
      ((h.summable x g).norm.tsum_le_tsum (hb g) (hs.mul_right _))

lemma sum_restricted (vac) (hr : φ.Restricted vac) :
    h.sum.Restricted vac := by
  intro x g hg
  by_contra he
  have hall (k) : φ x k = 0 :=
    by_contra fun hne => he (hr x k hne)
  exact hg (by simp [sum_apply, pTerm, hall])

lemma sum_eigen (x c) (he : SplitEigen c (φ x)) : SplitEigen c (h.sum x) := by
  intro t g
  rw [sum_apply, sum_apply, ← tsum_mul_left]
  refine tsum_congr fun q => ?_
  rw [pTerm, pTerm, (split_commute _ _).symm.left_comm, he]

end PeriodicSeed

end OAI.NumberTheory.Langlands.RS
