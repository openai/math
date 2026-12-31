module

public import OAI.NumberTheory.Langlands.UltraRealization.Recovery
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Metric lemmas on ultra-realizations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UltraRealization

open _root_.Filter
open scoped Topology

variable {ι : Type*} {U : UFrame ι} {X : Type*} {Y : ι → Type*}
  [PseudoMetricSpace X] [∀ i, PseudoMetricSpace (Y i)]
variable {R : UltraRealization U X Y} {x y : X} {u v : ∀ i, Y i}

lemma realizes_rep (R : UltraRealization U X Y) (x : X) : R.Realizes (R.rep x) x := by
  simp [Realizes]

lemma Realizes.tendsto_dist (hu : R.Realizes u x) (hv : R.Realizes v y) :
    Tendsto (fun i => R.scale i * dist (u i) (v i)) U.f (𝓝 (dist x y)) := by
  have he := Tendsto.add hu hv
  rw [add_zero] at he
  have lo := (R.tendsto_dist x y).sub he
  have hi := (R.tendsto_dist x y).add he
  rw [sub_zero] at lo
  rw [add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi ?_ ?_ <;>
    intro i <;> dsimp only <;> simp only [← mul_add, ← mul_sub] <;>
    refine mul_le_mul_of_nonneg_left ?_ (R.pos i).le
  · exact sub_le_iff_le_add.mpr (dist_triangle4_left ..)
  · rw [add_comm]
    exact dist_triangle4_right ..

lemma Realizes.iff (hu : R.Realizes u x) :
    R.Realizes v x ↔ Tendsto (fun i => R.scale i * dist (v i) (u i)) U.f (𝓝 0) := by
  constructor
  · intro hv; simpa only [dist_self] using hv.tendsto_dist hu
  intro hv
  have hi := hv.add hu
  rw [add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
    (fun i => mul_nonneg (R.pos i).le dist_nonneg) fun i => ?_
  dsimp only
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (dist_triangle ..) (R.pos i).le

lemma Realizes.congr (hu : R.Realizes u x) (h : ∀ᶠ i in U.f, u i = v i) : R.Realizes v x :=
  Tendsto.congr' (h.mono fun _ hi => by rw [hi]) hu

lemma realizes_of_sq {e : ι → ℝ} (he : Tendsto e U.f (𝓝 0))
    (h : ∀ᶠ i in U.f, (R.scale i * dist (u i) (R.rep x i)) ^ 2 ≤ e i) : R.Realizes u x := by
  apply tendsto_order.mpr
  refine ⟨fun _ hb => .of_forall fun i => hb.trans_le (mul_nonneg (R.pos i).le dist_nonneg),
    fun b hb => ?_⟩
  filter_upwards [h, he.eventually (gt_mem_nhds (sq_pos_of_pos hb))] with i hi ei
  exact lt_of_pow_lt_pow_left₀ _ hb.le (hi.trans_lt ei)

lemma Realizes.interp [CAT0 X] [∀ i, CAT0 (Y i)]
    (hu : R.Realizes u x) (hv : R.Realizes v y) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    R.Realizes (fun i => interp (u i) (v i) t) (interp x y t) := by
  have hp := R.realizes_rep (Langlands.interp x y t)
  have he := (((hu.tendsto_dist hp).pow 2).const_mul (1 - t) |>.add
    (((hv.tendsto_dist hp).pow 2).const_mul t)).sub
    (((hu.tendsto_dist hv).pow 2).const_mul (t * (1 - t)))
  rw [dist_comm x (Langlands.interp ..), dist_comm y (Langlands.interp ..), dist_interp_left x y ht ht',
    dist_interp_right x y ht ht'] at he
  refine realizes_of_sq (e := _) (he.trans_eq (by congr 1; ring)) (.of_forall fun i => ?_)
  convert! mul_le_mul_of_nonneg_left (dist_interp_sq_le (u i) (v i) (R.rep (Langlands.interp x y t) i)
    ht ht') (sq_nonneg (R.scale i)) using 1 <;> ring

variable {κ : ι → Type*} {V : ∀ i, UFrame (κ i)}
  {Z : ∀ i, κ i → Type*} [∀ i j, PseudoMetricSpace (Z i j)]
  {S : ∀ i, UltraRealization (V i) (Y i) (Z i)}

/-- Pass limits through a bound filter. -/
lemma tendsto_bind {T : Type*} [TopologicalSpace T]
    {a : Sigma κ → T} {b : ι → T} {c : T}
    (h : Tendsto b U.f (𝓝 c))
    (h' : ∀ᶠ i in U.f, Tendsto (fun j => a ⟨i, j⟩) (V i).f (𝓝 (b i))) :
    Tendsto a (U.bind V).f (𝓝 c) := by
  intro t ht
  show ∀ᶠ i in U.f, ∀ᶠ j in (V i).f, a ⟨i, j⟩ ∈ t
  filter_upwards [h.eventually (eventually_eventually_nhds.mpr ht), h'] with i ht hi
  exact hi.eventually ht

variable (R S) in
def bind : UltraRealization (U.bind V) X (fun p => Z p.1 p.2) where
  scale p := R.scale p.1 * (S p.1).scale p.2
  rep x p := (S p.1).rep (R.rep x p.1) p.2
  pos p := mul_pos (R.pos _) ((S _).pos _)
  tendsto_dist x y := tendsto_bind (R.tendsto_dist x y) (.of_forall fun i => by
    simp only [mul_assoc]
    exact ((S i).tendsto_dist _ _).const_mul _)

lemma Realizes.bind (hu : R.Realizes u x) {w : ∀ p : Sigma κ, Z p.1 p.2}
    (hw : ∀ᶠ i in U.f, (S i).Realizes (fun j => w ⟨i, j⟩) (u i)) :
    (R.bind S).Realizes w x := by
  refine tendsto_bind hu ?_
  filter_upwards [hw] with i hi
  simp only [UltraRealization.bind, mul_assoc]
  exact (hi.tendsto_dist ((S i).realizes_rep _)).const_mul _

variable (R) in
def bindCenter (c : ι → ℝ) (d : ∀ i, κ i → ℝ) (p : Sigma κ) : ℝ :=
  R.scale p.1 ^ 2 * d p.1 p.2 + c p.1

lemma Recovers.bind {f : Concave X} {g : ∀ i, Concave (Y i)} {c}
    {k : ∀ i j, Concave (Z i j)} {d : ∀ i, κ i → ℝ}
    (h : R.Recovers f g c)
    (hk : ∀ᶠ i in U.f, (S i).Recovers (g i) (k i) (d i)) :
    (R.bind S).Recovers f (fun p => k p.1 p.2) (R.bindCenter c d) where
  M x _ ht := by
    refine tendsto_bind (h.M x ht) ?_
    filter_upwards [hk] with i hi
    simp only [UltraRealization.bind, mul_pow, mul_assoc, bindCenter, ← sub_sub, ← mul_sub]
    exact ((hi.M _ ht).const_mul _).sub_const _
  prox x _ ht := (h.prox x ht).bind (hk.mono fun i hi => hi.prox (R.rep x i) ht)

lemma RecoversPair.bind {f : DegreePair X} {g : ∀ i, DegreePair (Y i)} {ch cv}
    {k : ∀ i j, DegreePair (Z i j)} {dh dv : ∀ i, κ i → ℝ}
    (h : R.RecoversPair f g ch cv)
    (hk : ∀ᶠ i in U.f, (S i).RecoversPair (g i) (k i) (dh i) (dv i)) :
    (R.bind S).RecoversPair f (fun p => k p.1 p.2) (R.bindCenter ch dh) (R.bindCenter cv dv) where
  h := h.h.bind (hk.mono fun _ hi => hi.h)
  v := h.v.bind (hk.mono fun _ hi => hi.v)
  mix {a b} ha hb := by
    have hcenter : (fun p => a * R.bindCenter ch dh p + b * R.bindCenter cv dv p) =
        R.bindCenter (fun i => a * ch i + b * cv i) (fun i j => a * dh i j + b * dv i j) := by
      ext; unfold bindCenter; ring
    rw [hcenter]
    exact (h.mix ha hb).bind (hk.mono fun _ hi => hi.mix ha hb)

end OAI.NumberTheory.Langlands.UltraRealization
