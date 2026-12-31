module

public import OAI.NumberTheory.Langlands.RankedScoreGrid
public import OAI.NumberTheory.Langlands.Score.Bounds
import Mathlib.MeasureTheory.Function.L2Space

/-!
# First and second moments on grids

We can use linearity of pairing on a grid because it computes by the ordinary
integral. This applies only to flags *all* realized on a single grid.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter

namespace OAI.NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {F G H : Score L}

namespace Grid.Realizes

variable {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω] {D : Grid Ω L}
  {f g h : Ω → ℝ}
  (rf : D.Realizes F f) (rg : D.Realizes G g) (rh : D.Realizes H h)

include rf

theorem integrable (hf : F.L1) : Integrable f D.law := rf.l1_iff.mp hf

theorem l2_iff_memLp : F.L2 ↔ MemLp f 2 D.law :=
  rf.l2_iff.trans (memLp_two_iff_integrable_sq rf.meas.aestronglyMeasurable).symm

theorem memLp (hf : F.L2) : MemLp f 2 D.law := rf.l2_iff_memLp.mp hf

theorem integrable_sq (hf : F.L2) : Integrable (fun x => f x ^ 2) D.law := rf.l2_iff.mp hf

theorem bounded (hf : F.Bounded) : ∃ c, ∀ᵐ ω ∂D.law, ‖f ω‖ ≤ c := by
  obtain ⟨a,b,hf⟩ := hf
  refine ⟨max (-a) b, ?_⟩
  filter_upwards [(rf.inRange_iff a b).mp hf] with x hx
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(neg_le.mp ((neg_le_neg hx.1).trans (le_max_left _ _))), hx.2.trans (le_max_right _ _)⟩

include rg

theorem integrable_mul (hf : F.L2) (hg : G.L2) :
    Integrable (fun x => f x * g x) D.law := (rf.memLp hf).integrable_mul (rg.memLp hg)

theorem integrable_mul_left (hf : F.Bounded) (hg : G.L1) :
    Integrable (fun x => f x * g x) D.law := by
  obtain ⟨_,hf⟩ := rf.bounded hf
  exact (rg.integrable hg).bdd_mul rf.meas.aestronglyMeasurable hf

theorem integrable_mul_right (hf : F.L1) (hg : G.Bounded) :
    Integrable (fun x => f x * g x) D.law := by
  simpa only [mul_comm] using rg.integrable_mul_left rf hg hf

include rh

theorem add_pair (hf : F.L2) (hg : G.L2) (hh : H.L2) :
    (F + G).pair H = F.pair H + G.pair H := by
  rw [(rf.add rg).pair rh, rf.pair rh, rg.pair rh]
  simp_rw [add_mul]
  exact integral_add (rf.integrable_mul rh hf hh) (rg.integrable_mul rh hg hh)

theorem pair_add (hf : F.L2) (hg : G.L2) (hh : H.L2) :
    F.pair (G + H) = F.pair G + F.pair H := by
  rw [rf.pair (rg.add rh), rf.pair rg, rf.pair rh]
  simp_rw [mul_add]
  exact integral_add (rf.integrable_mul rg hf hg) (rf.integrable_mul rh hf hh)

end Grid.Realizes

namespace Score

namespace L1

theorem add (hf : F.L1) (hg : G.L1) : (F + G).L1 := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  exact (rf.add rg).l1_iff.mpr ((rf.integrable hf).add (rg.integrable hg))

theorem sup (hf : F.L1) (hg : G.L1) : (F ⊔ G).L1 := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  exact (rf.sup rg).l1_iff.mpr ((rf.integrable hf).sup (rg.integrable hg))

theorem inf (hf : F.L1) (hg : G.L1) : (F ⊓ G).L1 := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  exact (rf.inf rg).l1_iff.mpr ((rf.integrable hf).inf (rg.integrable hg))

theorem scale (hf : F.L1) (a : ℝ) : (F.scale a).L1 :=
  (F.realizes.scale_max a).l1_iff.mpr ((F.realizes.integrable hf).const_mul _)

theorem addConst (hf : F.L1) (a : ℝ) : (F.addConst a).L1 :=
  (F.realizes.addConst a).l1_iff.mpr ((F.realizes.integrable hf).add (integrable_const _))

end L1

namespace L2

theorem add' (hf : F.L2) (hg : G.L2) : (F + G).L2 := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  exact (rf.add rg).l2_iff_memLp.mpr ((rf.memLp hf).add (rg.memLp hg))

theorem sup' (hf : F.L2) (hg : G.L2) : (F ⊔ G).L2 := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  exact (rf.sup rg).l2_iff_memLp.mpr ((rf.memLp hf).sup (rg.memLp hg))

theorem inf' (hf : F.L2) (hg : G.L2) : (F ⊓ G).L2 := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  exact (rf.inf rg).l2_iff_memLp.mpr ((rf.memLp hf).inf (rg.memLp hg))

theorem scale' (hf : F.L2) (a : ℝ) : (F.scale a).L2 :=
  (F.realizes.scale_max a).l2_iff_memLp.mpr ((F.realizes.memLp hf).const_mul _)

theorem addConst' (hf : F.L2) (a : ℝ) : (F.addConst a).L2 :=
  (F.realizes.addConst a).l2_iff_memLp.mpr ((F.realizes.memLp hf).add (memLp_const _))

end L2

theorem mean_monotone (hf : F.L1) (hg : G.L1) (h : F ≤ G) : F.mean ≤ G.mean := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  rw [rf.mean, rg.mean]
  exact integral_mono_ae (rf.integrable hf) (rg.integrable hg) ((rf.le_iff rg).mp h)

theorem eq_of_le_of_mean_ge (hf : F.L1) (hg : G.L1) (h : F ≤ G) (hm : G.mean ≤ F.mean) :
    F = G := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  rw [rf.eq_iff rg]
  rw [rf.mean, rg.mean] at hm
  exact (integral_eq_iff_of_ae_le (rf.integrable hf) (rg.integrable hg)
    ((rf.le_iff rg).mp h)).mp
    (le_antisymm (integral_mono_ae (rf.integrable hf) (rg.integrable hg) ((rf.le_iff rg).mp h)) hm)

theorem mean_add (hf : F.L1) (hg : G.L1) : (F + G).mean = F.mean + G.mean := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  rw [(rf.add rg).mean, rf.mean, rg.mean]
  exact integral_add (rf.integrable hf) (rg.integrable hg)

@[simp] theorem mean_constant (a : ℝ) :
    (constant a : Score L).mean = rk (⊤ : L) * a := by
  rw [((0 : Score L).grid.realizes_constant a).mean, integral_const, smul_eq_mul, Grid.total]

@[simp] theorem mean_zero : (0 : Score L).mean = 0 := by
  change (constant 0).mean = _
  simp

theorem mean_scale (F : Score L) {a : ℝ} (ha : 0 ≤ a) : (F.scale a).mean = a * F.mean := by
  rw [(F.realizes.scale ha).mean, integral_const_mul, ← F.realizes.mean]

theorem pair_comm (F G : Score L) : F.pair G = G.pair F := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  rw [rf.pair rg, rg.pair rf]
  simp_rw [mul_comm]

@[simp] theorem pair_constant (F : Score L) (a : ℝ) :
    F.pair (constant a) = F.mean * a := by
  rw [F.realizes.pair (F.grid.realizes_constant _), integral_mul_const, ← F.realizes.mean]

@[simp] theorem constant_pair (F : Score L) (a : ℝ) :
    (constant a).pair F = a * F.mean := by
  rw [pair_comm, pair_constant, mul_comm]

@[simp] theorem pair_zero (F : Score L) : F.pair 0 = 0 := by
  change F.pair (constant 0) = _
  simp

@[simp] theorem zero_pair (F : Score L) : (0 : Score L).pair F = 0 := by
  rw [pair_comm, pair_zero]

theorem scale_pair (F G : Score L) {a : ℝ} (ha : 0 ≤ a) :
    (F.scale a).pair G = a * F.pair G := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  rw [(rf.scale ha).pair rg, rf.pair rg]
  simp_rw [mul_assoc]
  exact integral_const_mul ..

theorem pair_scale (F G : Score L) {a : ℝ} (ha : 0 ≤ a) :
    F.pair (G.scale a) = a * F.pair G := by
  rw [pair_comm, scale_pair _ _ ha, pair_comm]

theorem pair_self_eq_integral (F : Score L) : F.pair F = ∫ x, x ^ 2 ∂F.law := by
  rw [F.realizes.pair F.realizes, F.law_grid]
  simp only [sq]

theorem pair_self_nonneg (F : Score L) : 0 ≤ F.pair F := by
  rw [pair_self_eq_integral]
  exact integral_nonneg fun x => sq_nonneg _

omit [CutOK L] in
theorem d2_nonneg (F G : Score L) : 0 ≤ F.d2 G := Real.sqrt_nonneg _

omit [CutOK L] in
theorem d2_sq_eq_integral (F G : Score L) :
    F.d2 G ^ 2 = ∫ p, (p.1 - p.2)^2 ∂F.pairLaw G :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem d2_sq (hf : F.L2) (hg : G.L2) :
    F.d2 G ^ 2 = F.pair F + G.pair G - 2 * F.pair G := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  have i := rf.integrable_mul rf hf hf
  have j := rg.integrable_mul rg hg hg
  have k := rf.integrable_mul rg hf hg
  rw [d2_sq_eq_integral, ← law_pairGrid, rf.pair rf, rg.pair rg, rf.pair rg]
  rw [← integral_add i j, ← integral_const_mul]
  refine Eq.trans ?_ (integral_sub (i.add j) (k.const_mul 2))
  apply integral_congr_ae
  exact .of_forall fun _ => by ring

theorem add_pair_self (hf : F.L2) (hg : G.L2) :
    (F + G).pair (F + G) = F.pair F + G.pair G + 2 * F.pair G := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  rw [rf.add_pair rg (rf.add rg) hf hg (hf.add' hg), rf.pair_add rf rg hf hf hg,
    rg.pair_add rf rg hg hf hg, G.pair_comm F]
  ring

@[simp] theorem d2_zero_sq (F : Score L) : (F.d2 0)^2 = F.pair F := by
  rw [F.realizes.d2 F.grid.realizes_zero, F.law_grid, pair_self_eq_integral]
  simp only [sub_zero]
  exact Real.sq_sqrt (integral_nonneg fun x => sq_nonneg x)

theorem d2_comm (F G : Score L) : F.d2 G = G.d2 F := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  rw [rf.d2 rg, rg.d2 rf]
  simp_rw [sub_sq_comm]

@[simp] theorem d2_self (F : Score L) : F.d2 F = 0 := by
  rw [F.realizes.d2 F.realizes]
  simp

theorem eq_of_d2_eq_zero (hf : F.L2) (hg : G.L2) (h : F.d2 G = 0) : F = G := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  have h' := F.d2_sq_eq_integral G
  rw [h, zero_pow two_ne_zero, ← law_pairGrid] at h'
  have i : Integrable (fun x => (x.1 - x.2)^2) (F.pairGrid G).law :=
    ((rf.memLp hf).sub (rg.memLp hg)).integrable_sq
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) i).mp h'.symm
  rw [rf.eq_iff rg]
  filter_upwards [ha] with x hx using sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

end OAI.NumberTheory.Langlands.Score
