module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.BoxLoss
public import OAI.NumberTheory.Langlands.ED.IsScore.ScoreOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationPeakBasic
import OAI.NumberTheory.Langlands.ED.Width.WidthCone
import OAI.NumberTheory.Langlands.AFExact

/-!
# Bounding kernel slopes at mixed widths

The estimate by split upper widths with arbitrarily small extra
horizontal width. Used for Paper 2 `fc:ht:variation`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections Arith ED
open scoped Ac

variable {R : Arith}

/-- A bound on slopes of the kernel. -/
def KernelBelow {X Y : R.C} (f : Mor X Y) (t : ℝ) : Prop :=
  ∀ ⦃Z : R.C⦄ (i : Mor Z X), i.Monic → i ≫ₐ f = 0 → R.deg Z ≤ t * R.rk Z

namespace KernelBelow

variable {X Y : R.C} {f : Mor X Y} {t : ℝ}

theorem deg (h : KernelBelow f t) (hf : f.Epic) :
    R.deg X ≤ t * (R.rk X - R.rk Y) + R.deg Y := by
  have e : ShortExactA f.ker.incl f := ⟨f.ker.incl_monic, f.exact_ker, hf⟩
  rw [R.deg_exact e, R.rk_exact e, add_sub_cancel_right]
  exact add_le_add (h _ e.monic e.exact.seq_eq_zero) le_rfl

theorem mono {X' Y' : R.C} {f' : Mor X' Y'}
    (h : KernelBelow f' t)
    {a : Mor X X'} {b : Mor Y Y'}
    (ha : a.Monic) (e : f ≫ₐ b = a ≫ₐ f') : KernelBelow f t :=
  fun _ i hi hz => h _ (hi.seq ha) (by rw [Mor.seq_assoc, ← e, ← Mor.seq_assoc, hz, Mor.zero_seq])

theorem pair {X' Y' : R.C} {f' : Mor X' Y'}
    (h : KernelBelow f t) (h' : KernelBelow f' t) :
    KernelBelow (bip.map f f') t := by
  intro Z i hi hz
  have hr : (i ≫ₐ bip.fst).ker.incl ≫ₐ i ≫ₐ bip.fst = 0 :=
    (i ≫ₐ bip.fst).exact_ker.seq_eq_zero
  have hm : ((i ≫ₐ bip.fst).ker.incl ≫ₐ i ≫ₐ bip.snd).Monic := by
    apply Mor.Monic.of_seq (g := bip.inr (X := X))
    convert (i ≫ₐ bip.fst).ker.incl_monic.seq hi using 1
    apply bip.ext_in <;> simp [hr]
  rw [R.deg_exact (i ≫ₐ bip.fst).short_factor, R.rk_exact (i ≫ₐ bip.fst).short_factor, mul_add]
  apply add_le_add (h' _ hm ?_) (h _ (Sb.incl_monic _) ?_)
  · rw [Mor.seq_assoc, Mor.seq_assoc, ← bip.map_snd f f', ← Mor.seq_assoc i, hz]; simp
  · apply (i ≫ₐ bip.fst).factor_epic.cancel.mp
    rw [← Mor.seq_assoc, Mor.factor_incl, Mor.seq_assoc, ← bip.map_fst f f', ← Mor.seq_assoc, hz]
    simp

theorem iff_dPlus [Coherent R]
    (K : R.Bundle) (i : Mor K.obj X) (hi : i.Monic) (he : ExactA i f) :
    KernelBelow f t ↔ K.dPlus t ≤ 0 := by
  constructor
  · intro h
    apply K.dPlus_le_of_monic
    intro Z j hj
    exact sub_nonpos.mpr (h _ (hj.seq hi) (by simp [he.seq_eq_zero]))
  · intro h Z j hj hz
    have : (he.lift hi j hz).Monic :=
      Mor.Monic.of_seq (g := i) (by rw [he.lift_seq]; exact hj)
    exact sub_nonpos.mp ((K.monic_le_dPlus this t).trans h)

theorem tensor [Compatible R] [IsBundle X] [DeviationAPI]
    (h : KernelBelow f t) (hf : f.Epic)
    (B : R.Bundle) {s} (hb : B.Firm s) :
    KernelBelow (f ⊗ₐ aid B.obj) (t+s) := by
  let K := Bundle.of f.ker.obj
  have hd : K.dPlus t = 0 := le_antisymm
    ((iff_dPlus K _ f.ker.incl_monic f.exact_ker).mp h) (K.dPlus_nonneg _)
  have he : ShortExactA f.ker.incl f := ⟨f.ker.incl_monic, f.exact_ker, hf⟩
  have he' := R.exact_right B.obj he
  apply (iff_dPlus (K.tensor B) _ he'.monic he'.exact).mpr
  simpa [hd, hb.dPlus] using K.dPlus_tensor_le B t s

end KernelBelow

variable [Division] [PencilExtension.{0}] {s : Scalar R}
variable {d : Type} [Fintype d] {D : Set (Width d)}

open Division (sqS sqT)

theorem ker_down (ht : s.target.Effective) (hd : Upper D)
    {X Y : Diagram d R.B} (hx : IsPencil s.target D X)
    {f : ∀ W, Mor (X W) (Y W)} (hf : X.Natural Y D f)
    {W V} (hw : W ∈ D) (hvw : Width.Nonneg (V-W)) {t} :
    KernelBelow (R.obj.map (f V)) t → KernelBelow (R.obj.map (f W)) t := by
  apply hd.path_down hw hvw (fun U => KernelBelow (R.obj.map (f U)) t)
  intro U hu x _ hu' h
  have hm := (hx.sq_short ht hd (sends s) hu x).monic
  apply (h.pair h).mono (b :=
    bip.lift (R.obj.map (Y.map (sqS U x))) (R.obj.map (Y.map (sqT U x)))) hm
  have e (a) : R.obj.map (X.map a) ≫ₐ R.obj.map (f (U + twice x)) =
      R.obj.map (f U) ≫ₐ R.obj.map (Y.map a) := hf hu hu' a
  apply bip.ext_in <;> simp [e]

variable {e : Type} [Fintype e]

open Filter Topology

theorem ker_bound (ht : s.target.Effective) (hd : Upper D)
    {X Y : Diagram (d ⊕ e) R.B} (hx : IsPencil s.target (joint D Set.univ) X)
    {f : ∀ U, Mor (X U) (Y U)} (hf : X.Natural Y (joint D Set.univ) f)
    {r : Width e → ℝ} (hr : IsScore r) {t}
    (hk : ∀ W ∈ D, ∀ V, KernelBelow (R.obj.map (f (W.sum V))) (t + r V))
    {U} (hu : U ∈ joint D Set.univ) :
    KernelBelow (R.obj.map (f U)) (t + r (U.corner Sum.inr)) := by
  intro Z i hi hz
  classical
  let V := U.corner Sum.inr
  have h : Tendsto (fun q : ℚ => t + r (V + q • (1 : Width e)))
      (𝓝[>] 0) (𝓝 (t + r V)) := by
    simp_rw [hr.add, hr.smul, Rat.smul_def]
    have ht' : Tendsto (fun q : ℚ => (q : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((show Continuous (fun q : ℚ => (q : ℝ)) by fun_prop).continuousWithinAt
        (s := Set.Ioi 0) (x := 0)).tendsto
    simpa using ((ht'.mul_const (r 1)).const_add (r V)).const_add t
  apply ge_of_tendsto (h.mul_const _)
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hp : Width.Positive (V + q • (1 : Width e) - U.corner Sum.inr) := by
    simpa [V] using (Width.positive_one (d := e)).smul hq
  obtain ⟨W,hw,h'⟩ := hd.larger_right hp
  exact ker_down ht (hd.joint .univ) hx hf hu h' (hk W hw _) i hi hz

set_option backward.isDefEq.respectTransparency.types false in
/-- Kernel degree inequality in total units. -/
theorem kernel_degree [Division.Laws] [Compatible R] [DeviationAPI]
    (ht : s.target.Effective) (hd : Upper D)
    {A A' : Diagram d R.B} {B : Diagram e R.B}
    {X Y : Diagram (d ⊕ e) R.B}
    (hx : Box s D Set.univ A B X)
    (hy : Box s D Set.univ A' B Y)
    {f : ∀ W, Mor (A W) (A' W)}
    (hf : A.Natural A' D f) (he : ∀ W ∈ D, (R.obj.map (f W)).Epic)
    {t : ℝ}
    (hk : ∀ W ∈ D, KernelBelow (R.obj.map (f W)) t)
    {r : Width e → ℝ} (hr : IsScore r)
    (hb : ∀ V, Bundle.Firm (R := R) (B V) (r V))
    {U} (hu : U ∈ joint D Set.univ) :
    bdeg (X U) ≤ (t + r (U.corner Sum.inr)) * (brank (X U) - brank (Y U)) + bdeg (Y U) := by
  obtain ⟨g,hg,eg⟩ := boxMap ht hd .univ hx hy hf
  have epi : (R.obj.map (g U)).Epic := by
    refine hy.pencil.epic_joint ht hd .univ (sends s) hg ?_ hu
    intro W hw V hv
    apply Mor.Epic.of_seq (f := (splitIso hx hw hv).symm.hom)
    rw [← (eg hw hv).symm.eq]
    have e' := (R.exact_right (B V : R.Bundle).obj).map_epic (he W hw)
    exact e'.seq (splitIso hy hw hv).inv_epic
  rw [brank_eq, brank_eq]
  refine (ker_bound ht hd hx.pencil hg hr ?_ hu).deg epi
  intro W hw V
  have : IsBundle (R.obj (A W)) := inferInstanceAs (IsBundle (A W : R.Bundle).obj)
  exact ((hk W hw).tensor (he W hw) _ (hb V)).mono
    (splitIso hx hw (Set.mem_univ V)).hom_monic (eg hw (Set.mem_univ V)).eq

end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
