module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Probe
public import OAI.NumberTheory.Langlands.EN.FixedBay

/-!
# Probe limit on a fixed bay

* Through a scaled UL of entropy geometries on the fixed finite kit.
* To get a base chip at level s, we need at index i a base chip
  at level s + log(T i).
* A macro probe ray is represented by zoomed micro rays at scaled temperature.
  Indeed, the graph of its HC arrow transfers exactly.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open EN ArithmeticGeometry.Langlands.Adic MT Analysis.Langlands.Square MeasureTheory Filter
open Arrows.Scene.Windows
open scoped Ac Topology

namespace Ride

open WChip

variable {p : ℕ} {z : ℝ}

/-- View image at temperature multiplied by z. -/
def adj (z : ℝ) (f : Image) := z • slide (Real.log z) f

lemma adj_apply (f : Image) (x) : adj z f x = z * f (back (Real.log z) x) :=
  rfl

lemma back_shell (x : Xi) (s : ℝ) : (back (Real.log z) x).2 ∈ shell p s ↔
    x.2 ∈ shell p (s + Real.log z) := by
  simp only [back_apply, shell, Set.mem_Ico, le_sub_iff_add_le, sub_lt_iff_lt_add]
  rw [add_right_comm s (Real.log p)]

lemma integral_adj (f : Image) :
    ∫ x, adj z f x ∂rays = z * ∫ x, f x ∂rays := by
  change (∫ x, z * slide _ f x ∂rays) = _
  rw [integral_const_mul, integral_slide]

lemma adj_zero : adj z 0 = 0 := by ext; simp [adj_apply]

variable (hz : 0 < z)
include hz

lemma adj_mono {f g} (h : f ≤ᵐ[rays] g) : adj z f ≤ᵐ[rays] adj z g := by
  filter_upwards [slide_mono (Real.log z) h] with x hx
  exact mul_le_mul_of_nonneg_left hx hz.le

lemma max_shift (h : ℝ) : max 0 (h * z) = z * max 0 h := by
  rw [mul_max_of_nonneg _ _ hz.le, mul_zero, mul_comm]

lemma adj_inf (f g) : adj z (f ⊓ g) = adj z f ⊓ adj z g := by
  ext; simp [adj_apply, mul_min_of_nonneg _ _ hz.le]

lemma adj_sup (f g) : adj z (f ⊔ g) = adj z f ⊔ adj z g := by
  ext; simp [adj_apply, mul_max_of_nonneg _ _ hz.le]

lemma adj_peel (t f) : adj z (peel t f) = peel (t*z) (adj z f) := by
  ext x; simp [peel, adj_apply, mul_max_of_nonneg _ _ hz.le, mul_sub, mul_comm z t]

lemma adj_fade (d f) : adj z (fade d f) = fade d (adj z f) := by
  ext x
  have e : z * (d / (z * radius x)) = d / radius x := by
    rw [mul_comm z (radius x), ← div_div, mul_div_cancel₀ _ hz.ne']
  simp [fade, adj_apply, mul_max_of_nonneg _ _ hz.le, mul_sub, radius_back,
    Real.exp_log hz, e]

lemma adj_spend (d f) : adj z (spend .base p d f) = spend .base p d (adj z f) :=
  adj_fade hz _ _

lemma adj_flat (s h) :
    adj z (flat p s h) = flat p (s + Real.log z) (h * z) := by
  funext x
  by_cases hx : x.2 ∈ shell p (s + Real.log z)
  · rw [adj_apply, flat_apply _ ((back_shell ..).mpr hx),
      flat_apply _ hx, max_shift hz]
  · rw [adj_apply, flat_outside _ (mt (back_shell ..).mp hx),
      flat_outside _ hx, mul_zero]

lemma valid_adj {s h f} (hf : Valid p s h f) :
    Valid p (s + Real.log z) (h*z) (adj z f) := by
  refine ⟨?_, ?_⟩
  · rw [show shell p (s + Real.log z) = {x | x - Real.log z ∈ shell p s} from by
      ext x; simp [shell, le_sub_iff_add_le, sub_lt_iff_lt_add, add_right_comm s (Real.log p)]]
    exact (hf.toMask.slide (Real.log z)).smul hz.le
  · rw [max_shift hz]
    exact (hf.top.slide (Real.log z)).smul hz.le

lemma step {a b t} (h : Step a b t) : Step (a*z) (b*z) (t*z) := by
  refine ⟨mul_nonneg h.nonneg hz.le, ?_⟩
  rw [max_shift hz, max_shift hz, mul_comm t, ← mul_add]
  exact mul_le_mul_of_nonneg_left h.le hz.le


end Ride

variable [Env] [FixedBayTheorem] {p : ℕ} [Fact p.Prime]
  {I : Type} {U : UFrame I} {s : ULScale I} (B : FixedBay U s)

namespace Ride

open WChip

variable {d : ℝ} (Cs : ∀ i, WChip (B.Gs i) p .base (d + Real.log (s.T i)))

def act (T : Type) [Finite T] [AddCommGroup T] [PPow p T] :
    AinfC p →+* Mor (B.tgt (B.slot T)) (B.tgt (B.slot T)) :=
  (B.liftEnd (B.slot T)).comp (RingHom.pi (fun i => (Cs i).act T))

theorem act_apply (T : Type) [Finite T] [AddCommGroup T] [PPow p T] (z) :
    act B Cs T z = B.lift (B.slot T) (B.slot T) (fun i => (Cs i).act T z) := rfl

def chip : WChip B.G p .base d where
  act := act B Cs
  val T _ _ _ h f := B.sub h (B.slot T)
    (fun i => (Cs i).val T (h*s.T i) (adj (s.T i) f))
  act_natural a z := by
    rw [act_apply, act_apply, ← B.lift_castMap a, ← B.lift_seq, ← B.lift_seq]
    exact congrArg _ (funext fun i => (Cs i).act_natural a z)
  val_zero T _ _ _ h := by
    simp_rw [adj_zero, WChip.val_zero]
    exact B.sub_bot ..
  val_flat T _ _ _ h := by
    refine Eq.trans ?_ (B.sub_top h (B.slot T))
    apply congrArg; funext i
    rw [adj_flat (s.T_pos i), WChip.val_flat]

  val_mono T _ _ _ _ _ _ hf hg he := B.sub_mono _ _ fun i =>
    (Cs i).val_mono T (valid_adj (s.T_pos i) hf) (valid_adj (s.T_pos i) hg)
      (adj_mono (s.T_pos i) he)
  val_inf T _ _ _ _ _ _ hf hg := by
    rw [← B.sub_inf]
    apply congrArg; funext i
    rw [adj_inf (s.T_pos i)]
    exact (Cs i).val_inf T (valid_adj (s.T_pos i) hf) (valid_adj (s.T_pos i) hg)
  val_sup T _ _ _ _ _ _ hf hg := by
    rw [← B.sub_sup]
    apply congrArg; funext i
    rw [adj_sup (s.T_pos i)]
    exact (Cs i).val_sup T (valid_adj (s.T_pos i) hf) (valid_adj (s.T_pos i) hg)
  len_val T _ _ _ _ _ hf := by
    refine tendsto_nhds_unique (B.lim_len _ (B.slot T) _) ?_
    refine (((B.L.rate (.ofFinite T)).div_const _).mul_const _).congr (fun i => ?_)
    rw [(Cs i).len_val T (valid_adj (s.T_pos i) hf), integral_adj, ULScale.L]
    change rate (B.Gs i) (.ofFinite T) / _ / _ * _ = _
    have h := s.T_pos i
    field_simp
  drop_val T _ _ _ _ _ _ _ st hf := by
    rw [← B.sub_drop (B.slot T) st]
    apply congrArg; funext i
    rw [adj_peel (s.T_pos i)]
    exact (Cs i).drop_val T (step (s.T_pos i) st) (valid_adj (s.T_pos i) hf)

  stable T _ _ _ _ _ hf z := by
    rw [act_apply, ← B.sub_push]
    exact B.sub_mono _ _ fun i => (Cs i).stable T (valid_adj (s.T_pos i) hf) z
  teich T _ _ _ _ _ hf x _ hx := by
    rw [act_apply, ← B.sub_push]
    apply congrArg; funext i
    rw [adj_spend (s.T_pos i)]
    exact (Cs i).teich T (valid_adj (s.T_pos i) hf) x hx
  push_val_le a _ _ hf := by
    rw [← B.lift_castMap a, ← B.sub_push]
    exact B.sub_mono _ _ fun i => (Cs i).push_val_le a (valid_adj (s.T_pos i) hf)
  push_val a ha _ _ hf := by
    rw [← B.lift_castMap a, ← B.sub_push]
    apply congrArg; funext i
    exact (Cs i).push_val a ha (valid_adj (s.T_pos i) hf)
  pull_val a ha _ _ hf := by
    rw [← B.lift_castMap a, ← B.sub_pull]
    apply congrArg; funext i
    exact (Cs i).pull_val a ha (valid_adj (s.T_pos i) hf)

lemma lift_on {h : ℝ} {X Y : B.Row} (f g : B.ArrayMor X Y) (u : B.ArraySub h X)
    (e : ∀ i, ∀ x ∈ u i, (B.mic h i).map (f i) x = (B.mic h i).map (g i) x)
    {x} (hx : x ∈ B.sub h X u) :
    (B.mac h).map (B.lift X Y f) x = (B.mac h).map (B.lift X Y g) x := by
  have le : B.sub h X u ≤ ((B.mac h).map (B.lift X Y (f - g))).ker := by
    rw [← B.sub_ker]
    apply B.sub_mono
    intro i y hy
    rw [Mor.mem_ker, Pi.sub_apply, AF.map_sub, Mor.sub_apply, sub_eq_zero]
    exact e i y hy
  have := le hx
  rwa [Mor.mem_ker, map_sub, AF.map_sub, Mor.sub_apply, sub_eq_zero] at this

section

variable (T : Type) [Finite T] [AddCommGroup T] [PPow p T]

lemma sub_region (A : Set Xi) (h : ℝ) :
    B.sub h (B.slot T) (fun i =>
      (Cs i).region T (back (Real.log (s.T i)) ⁻¹' A) (h * s.T i)) =
    (chip B Cs).region T A h := by
  unfold WChip.region
  change _ = B.sub h (B.slot T) (fun i =>
    (Cs i).val T (h*s.T i) (adj (s.T i) (A.indicator (flat p d h))))
  refine congrArg _ (funext fun i => congrArg _ ?_)
  rw [← adj_flat (s.T_pos i)]
  ext x
  by_cases e : back (Real.log (s.T i)) x ∈ A <;> simp [e, adj_apply]

lemma lift_paint {J : Type} [Finite J] (σ : SimpleFunc Xi J) (a : J → AinfC p) :
    B.lift (B.slot T) (B.slot T) (fun i =>
      (Cs i).paint (σ.comp _ (back (Real.log (s.T i))).measurable) T a) =
    (chip B Cs).paint σ T a := by
  refine (chip B Cs).stripe_ext T σ fun j h x hx => ?_
  rw [(chip B Cs).paint_on T σ a j hx]
  rw [← sub_region] at hx
  refine lift_on B (X := B.slot T) (Y := B.slot T)
    (fun i => (Cs i).paint (σ.comp _ (back (Real.log (s.T i))).measurable) T a)
    (fun i => (Cs i).act T (a j)) _
    ?_ hx
  intro i _ hi
  exact (Cs i).paint_on T (σ.comp _ (back _).measurable) a j hi

end

variable {Ω : Type} {r : Drift p} (k : Probe Ω r)
  (Ks : ∀ i, WChip (B.Gs i) p .base (k.level + Real.log (s.T i)))

lemma lift_arrow (x : r.T.X) :
    B.lift (B.slot k.T) (B.slot k.S) (fun i => (k.zoom (s.T i)).arrow (Ks i) x) =
    k.arrow (chip B Ks) x := by
  let σ i := k.stripe.comp _ (back (Real.log (s.T i))).measurable
  let f (j : k.J) : B.ArrayMor (B.slot k.T) (B.slot k.T) :=
    fun i => (Ks i).paint (σ i) k.T (k.coeff x j)
  let g (j : k.J) : B.ArrayMor (B.slot k.T) (B.slot k.S) :=
    fun i => (B.Ss i).castMap (k.v j)
  let v (j : k.J) : B.ArrayMor (B.slot k.T) (B.slot k.S) :=
    fun i => f j i ≫ₐ g j i
  have e : (∑ j, v j) = (fun i => (k.zoom (s.T i)).arrow (Ks i) x) := by
    funext i
    rw [Finset.sum_apply]
    rfl
  rw [← e, map_sum, Probe.arrow]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  refine (B.lift_seq _ _ _ (f j) (g j)).trans ?_
  dsimp only [f, g, σ]
  rw [lift_paint, B.lift_castMap]

lemma rep_point (x t) :
    B.L.Rep (fun i => (k.zoom (s.T i)).point (Ks i) x (t * s.T i))
      (k.point (chip B Ks) x t) := by
  let w := (B.S.wireFor k.T).prod (B.S.wireFor k.S)
  let f : B.ArrayMor (B.slot k.T) (B.slot k.S) :=
    fun i => (k.zoom (s.T i)).arrow (Ks i) x
  let g (i) : Mor (B.first t i (B.slot k.T)) (B.first t i (B.slot k.S)) :=
    (B.mic t i).map (f i)
  have e : (B.atWidth t).map g = (B.mac t).map (k.arrow (chip B Ks) x) :=
    (B.eval_lift _ _ _ f).symm.trans (congrArg _ (lift_arrow B k Ks x))
  have h := B.transfer.rep_view t w (fun i => (B.first t i).graphSb (g i))
  have se := (B.atWidth t).sub_graph g
  rw [e] at se
  rw [se] at h
  exact h

lemma rep_ray [Finite Ω] [Nonempty Ω] (x t) :
    B.L.Rep (fun i => (k.zoom (s.T i)).ray (Ks i) x (t * s.T i))
      (k.ray (chip B Ks) x t) :=
  (rep_point B k Ks x t).push_const k.gate.symm

end Ride

/-- Limit chips (base, all shell levels), representing all passive probe rays. -/
public theorem exists_chip_limit (cs : ∀ i d, WChip (B.Gs i) p .base d) :
    ∃ chip : ∀ d, WChip B.G p .base d,
      ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {r : Drift p} (k : Probe Ω r) (x t),
        B.L.Rep (fun i => (k.zoom (s.T i)).ray (cs i _) x (t * s.T i))
          (k.ray (chip _) x t) :=
  ⟨fun _ => Ride.chip B (fun i => cs i _),
   fun k => Ride.rep_ray B k (fun i => cs i _)⟩

omit [Env] [FixedBayTheorem] in
public theorem Probe.zoom_one {Ω : Type} {r : Drift p} (k : Probe Ω r) :
    k.zoom 1 = k := by
  have e : k.stripe.comp _ (back (Real.log 1)).measurable = k.stripe := by
    ext x
    change k.stripe (back (Real.log 1) x) = k.stripe x
    simp [back_apply]
  rw [zoom, e, Real.log_one, add_zero]
  rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
