module

public import OAI.NumberTheory.Langlands.Spec
public import OAI.NumberTheory.Langlands.WireSys.Sample
import OAI.NumberTheory.Langlands.ObsBasic
import OAI.NumberTheory.Langlands.WireSys.Spec.SpecLocus
import OAI.NumberTheory.Langlands.WireSys.AttainedTest
import Mathlib.Topology.Instances.Real.Lemmas

/-! An inverse-limit criterion for attainment from specializations. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WireSys.Spec

open scoped Ac
open Sample Filter Topology

variable {C : Ac} [Tensor C] {S T U : WireSys C} (f : S.Spec T) {X : C}

include f in
lemma mass_eq (X : C) : T.mass X = S.mass X := by
  simpa only [f.sp_top] using! f.rk_sp (⊤ : S.pred X)

def sample (a : S.Sample X) : T.Sample X :=
  ⟨a.Y, by rw [f.mass_eq]; exact a.pos, f.sp a.p⟩

theorem avg_sample (a : S.Sample X) : (f.sample a).avg = a.avg := by
  simp only [avg, sample, f.mass_eq]
  exact congrArg (· / S.mass a.Y) (f.rk_sp _)

theorem sp_cyl12 {Y : C} (Z : C) (p : S.pred (X ⊗ₒ Y)) :
    f.sp (S.ten.cyl12 Z p) = T.ten.cyl12 Z (f.sp p) := by
  rw [TensorPP.cyl12, TensorPP.cyl12, f.sp_map_iso, f.sp_cyl]

theorem sp_cyl13 {Y : C} (Z : C) (p : S.pred (X ⊗ₒ Y)) :
    f.sp (S.ten.cyl13 Z p) = T.ten.cyl13 Z (f.sp p) := by
  rw [TensorPP.cyl13, TensorPP.cyl13, ← f.sp_cyl12]
  exact f.sp_map_iso ((tLeft X).iso _) _

theorem D_sample (a b : S.Sample X) :
    (f.sample a).D (f.sample b) ≤ a.D b := by
  simp only [D, sample, f.mass_eq, replicaDist]
  apply div_le_div_of_nonneg_right _ (mul_pos a.pos b.pos).le
  rw [← f.sp_cyl12, ← f.sp_cyl13]
  exact f.dist_sp_le ..

theorem sample_cauchy {a : ℕ → S.Sample X} (ha : IsCauchy a) :
    IsCauchy (fun n => f.sample (a n)) :=
  ⟨squeeze_zero (fun _ => D_nonneg ..) (fun _ => f.D_sample ..) ha.tendsto⟩

/-- Transition between specializations; needn't itself be a specialization.
This lets replica coordinates converge coherently. -/
structure Ladder (g : S.Spec U) where
  proj {X : C} : T.pred X → U.pred X
  sp {X : C} (p : S.pred X) : proj (f.sp p) = g.sp p
  cyl {X : C} (Y : C) (p : T.pred X) : proj (T.ten.cyl Y p) = U.ten.cyl Y (proj p)
  lip : ∃ c : ℝ, ∀ {X : C} (p q : T.pred X), dist (proj p) (proj q) ≤ c * dist p q

theorem Ladder.converges {f : S.Spec T} {g : S.Spec U} (l : f.Ladder g)
    {a : ℕ → S.Sample X} {x : T.pred X}
    (h : Converges (fun n => f.sample (a n)) x) :
    Converges (fun n => g.sample (a n)) (l.proj x) := by

  obtain ⟨c, hc⟩ := l.lip
  have t := h.tendsto.const_mul c
  rw [mul_zero] at t
  constructor
  refine squeeze_zero (fun _ => err_nonneg ..) ?_ t
  intro n
  dsimp only [sample, err]
  rw [f.mass_eq, g.mass_eq, ← mul_div_assoc, ← l.sp, ← l.cyl]
  exact div_le_div_of_nonneg_right (hc ..) (a n).pos.le

private theorem err_le {a : ℕ → S.Sample X} {x : T.pred X}
    (h : Converges (fun n => f.sample (a n)) x) {n : ℕ} {ε : ℝ}
    (ha : ∀ᶠ m in atTop, (a m).D (a n) ≤ ε) :
    (f.sample (a n)).err x ≤ ε := by
  have t := h.tendsto.const_add ε
  rw [add_zero] at t
  apply ge_of_tendsto t
  filter_upwards [ha] with m hm
  apply le_trans _ (add_le_add_left ((f.D_sample _ _).trans hm) _)
  apply sub_le_iff_le_add'.mp
  rw [← neg_sub]
  exact neg_le.mp (abs_le.mp (D_sub_err_le _ _ x)).1

/-- Descend attainment. Distances on the source are detected by specializations.
And every family in the targets with compatible transitions and equal ranks lifts.
The transitions need only be Lipschitz cylinder maps—we don't require each of
them to be a specialization. -/
theorem attained {ι : Type*} {V : ι → WireSys C} (g : ∀ i, S.Spec (V i))
    (h : ∀ i, (V i).Attained)
    (detect : ∀ {X : C} (p q : S.pred X) (r : ℝ),
      (∀ i, dist ((g i).sp p) ((g i).sp q) ≤ r) → dist p q ≤ r)
    (lift : ∀ {X : C} (x : ∀ i, (V i).pred X),
      (∀ i j (l : (g i).Ladder (g j)), l.proj (x i) = x j) →
      (∀ i j, rk (x i) = rk (x j)) →
      ∃ p, ∀ i, (g i).sp p = x i) :
    S.Attained := by
  apply Sequential.attained
  intro X a ha
  choose x hx using fun i => ((g i).sample_cauchy ha).exists_converges
  have t i : Tendsto (fun n => (a n).avg) atTop (𝓝 (rk (x i))) := by
    simpa only [avg_sample] using! (hx i).tendsto_avg
  obtain ⟨p, hp⟩ := lift x
    (fun i j l => (l.converges (hx i)).unique (hx j))
    (fun i j => tendsto_nhds_unique (t i) (t j))

  refine ⟨p, ⟨tendsto_order.2 ⟨fun _ he => .of_forall (fun _ =>
    he.trans_le (err_nonneg ..)), ?_⟩⟩⟩
  intro ε he
  obtain ⟨⟨N,M⟩, hm⟩ := eventually_atTop.mp
    (ha.tendsto.eventually (gt_mem_nhds (half_pos he)))
  filter_upwards [eventually_ge_atTop M] with n hn
  apply lt_of_le_of_lt _ (half_lt_self he)
  rw [err, div_le_iff₀ (a n).pos]
  apply detect
  intro i
  rw [sp_cyl, hp]
  have e := (g i).err_le (hx i) (n := n) (ε := ε/2) (by
    filter_upwards [eventually_ge_atTop N] with m hmn
    exact le_of_lt (hm (m,n) ⟨hmn, hn⟩))
  dsimp only [sample, err] at e
  rw [(g i).mass_eq, div_le_iff₀ (a n).pos] at e
  exact e

end OAI.NumberTheory.Langlands.WireSys.Spec
