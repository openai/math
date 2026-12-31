module

public import OAI.NumberTheory.Langlands.JensenMarks
public import OAI.NumberTheory.Langlands.MarkInterp
public import OAI.NumberTheory.Langlands.Rack.MarkGeo
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Motion rules on curves

Paper 1 calculus:interpolation.
-/

public section

namespace OAI.NumberTheory.Langlands.Jensen

open Langlands

open Langlands.BLine Langlands.Rack _root_.Filter Set Topology
open scoped NNReal

universe u v

variable {K : Type v} [NontriviallyNormedField K] [IsUltrametricDist K] {U V : Set (BLine K)}

section Metric

variable {X : Type*} [MetricSpace X] [Zero X] [CAT0 X]
  {o x y : K → X}

lemma RegOn.interp (hx : RegOn U x) (hy : RegOn U y)
    {f} (hf : RegOn U f) : RegOn U (fun z => interp (x z) (y z) (f z)) where
  cont z hz := (hx.cont z hz).tendsto.interp (hy.cont z hz) (hf.cont z hz)
  bounded p hp := by
    obtain ⟨a,h⟩ := hx.bounded p hp
    obtain ⟨b,k⟩ := hy.bounded p hp
    exact ⟨max a b, (h.and k).mono fun z l =>
      (dist_interp_le_max' ..).trans (max_le_max l.1 l.2)⟩

lemma RegOn.ray (hx : RegOn U x) (ξ : K → Tits X)
    (ho : ∀ t, 0 ≤ t → RegOn U (fun z => (ξ z).ray (o z) t))
    (s : ℝ) : RegOn U (fun z => (ξ z).ray (x z) s) := by
  rcases le_total s 0 with h|h
  · simpa only [Tits.ray_nonpos _ _ h] using hx
  have hr : RegOn U o := by simpa using ho 0 le_rfl
  refine .of_approx fun p hp ε he => ?_
  obtain ⟨M,hM⟩ := (hx.dist hr).bounded p hp
  obtain ⟨t,ht⟩ := exists_gt (max s (s*M/ε))
  obtain ⟨hst,hsmall⟩ := max_lt_iff.mp ht
  have ht := h.trans_lt hst
  refine ⟨_, (hx.interp (ho t ht.le) (.const (s/t))).mono (singleton_subset_iff.mpr hp), ?_⟩
  filter_upwards [hM] with z hz
  rw [← Tits.interp_ray_div _ _ h hst.le]
  have lo := div_nonneg h ht.le
  refine (dist_interp_interp_le _ _ _ _ lo ((div_le_one ht).mpr hst.le)).trans ?_
  rw [dist_self, mul_zero, zero_add]
  refine (mul_le_mul_of_nonneg_left ((Tits.ray_dist_le ..).trans
    ((Real.le_norm_self _).trans (by simpa using hz))) lo).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ ht]
  exact ((div_lt_iff₀' he).mp hsmall).le

lemma RegOn.busemann (hx : RegOn U x) (ξ : K → Tits X)
    (ho : ∀ t, 0 ≤ t → RegOn U (fun z => (ξ z).ray (o z) t)) :
    RegOn U (fun z => (ξ z).busemann (o z) (x z)) := by
  have hr : RegOn U o := by simpa using ho 0 le_rfl
  have hd : RegOn U (fun z => Dist.dist (ξ z) 0) := by
    simpa only [Tits.dist_ray_base _ _ zero_le_one, one_mul]
      using (ho 1 zero_le_one).dist hr
  refine .of_approx fun p hp ε he => ?_
  obtain ⟨M,hM⟩ := ((hr.dist hx).pow 2).bounded p hp
  obtain ⟨t,ht⟩ := exists_gt (max 0 (M / (2 * ε)))
  obtain ⟨ht,hs⟩ := max_lt_iff.mp ht
  have q : RegOn U (fun z => (ξ z).Q (o z) (x z) t) :=
    (((hx.dist (ho t ht.le)).pow 2).sub
      ((RegOn.const (t ^ 2)).mul_real (hd.pow 2))).post (continuous_id.div_const _)
  refine ⟨_, q.mono (singleton_subset_iff.mpr hp), ?_⟩
  filter_upwards [hM] with z hz
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (Tits.busemann_le_Q _ _ _ ht))]
  refine (sub_le_iff_le_add'.mpr (Tits.Q_le _ _ _ ht)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have hz : Dist.dist (o z) (x z) ^ 2 ≤ M := (Real.le_norm_self _).trans (by simpa using hz)
  linarith only [hz, (div_lt_iff₀ (by positivity)).mp hs]

end Metric

namespace MarkOn

variable {C : Ac.{u}} [Tensor C] [Rows C] {S : LMS C} {A : Row C}
  {g : Gens S K} {o x y w : K → S A} {d : ℝ}

lemma segment [MarkGeoAPI.{u,v}] (hx : MarkOn S U g x) (hy : MarkOn S U g y)
    (hw : RegOn U w)
    (h : ∀ z, pt z ∈ U → dist (x z) (w z) + dist (w z) (y z) = dist (x z) (y z))
    (hxw : HarmOn U (fun z => dist (x z) (w z)))
    (hwy : HarmOn U (fun z => dist (w z) (y z))) :
    MarkOn S U g w :=
  ⟨hw, fun hb T => MarkGeoAPI.result.segment (hx.mark hb T) (hy.mark hb T)
    (fun z => h z (hb z.2)) (T.mem_of_harm hxw hb) (T.mem_of_harm hwy hb)⟩

lemma interp [NatTransferWorks.{u,v}] [TransferAPI.{u,v}]
    [IsAlgClosed K] (hx : MarkOn S U g x) (hy : MarkOn S U g y)
    {t} (ht : HarmOn U t)
    (ht01 : ∀ z, pt z ∈ U → t z ∈ Icc 0 1)
    (hd : HarmOn U (fun z => dist (x z) (y z) ^ 2)) :
    MarkOn S U g (fun z => interp (x z) (y z) (t z)) :=
  ⟨hx.reg.interp hy.reg ht.regOn, fun hb T =>
    (hx.mark hb T).interp (hy.mark hb T) (T.mem_of_harm ht hb)
      (fun z => ht01 z (hb z.2)) (T.harmonic (T.mem_of_harm hd hb))⟩

lemma ray [MarkGeoAPI.{u,v}]
    (hx : MarkOn S U g x) (ξ : K → Tits (S A))
    (hd : ∀ z, pt z ∈ U → dist (ξ z) 0 = d)
    (ho : ∀ t, 0 ≤ t → MarkOn S U g (fun z => (ξ z).ray (o z) t))
    (h : HarmOn U (fun z => (ξ z).busemann (o z) (x z)))
    (t : ℝ) : MarkOn S U g (fun z => (ξ z).ray (x z) t) :=
  ⟨hx.reg.ray (o := o) ξ (fun s hs => (ho s hs).reg) t, fun {b} hb T =>
    (MarkGeoAPI.result (J := T.test) (g := sample g b)).ray
      (x := fun z => x z) (fun z => ξ z.val) (fun z => hd _ (hb z.2))
      (o := fun z : b.Sample => o z) (fun s hs => (ho s hs).mark hb T) (hx.mark hb T)
      (T.harmonic (T.mem_of_harm h hb)) t⟩

lemma ray_const [MarkGeoAPI.{u,v}]
    (hx : MarkOn S U g x) (ξ : Tits (S A)) (o : S A)
    (h : HarmOn U (fun z => ξ.busemann o (x z)))
    (t : ℝ) : MarkOn S U g (fun z => ξ.ray (x z) t) :=
  hx.ray (o := fun _ => o) (fun _ => ξ) (fun _ _ => rfl) (fun _ _ => .const _) h t

variable [IsAlgClosed K] [CompleteSpace K] [NatTransferWorks.{u,v}] [TransferAPI.{u,v}]

lemma dist_sq (hx : MarkOn S U g x) (hy : MarkOn S U g y)
    (hU : IsOpen U) (hg : On S U g) :
    WPSHOn U (fun z => dist (x z) (y z) ^ 2) :=
  ((hx.reg.dist hy.reg).pow 2).wpsh hU (fun _ hb T =>
    (hx.mark hb T).dist_sq (hy.mark hb T) (hg.joint hb T))

lemma busemann (hx : MarkOn S U g x) (ξ : K → Tits (S A))
    (hd : ∀ z, pt z ∈ U → dist (ξ z) 0 = d)
    (ho : ∀ t, 0 ≤ t → MarkOn S U g (fun z => (ξ z).ray (o z) t))
    (hU : IsOpen U) (hg : On S U g) :
    WPSHOn U (fun z => (ξ z).busemann (o z) (x z)) :=
  (hx.reg.busemann (o := o) ξ (fun s hs => (ho s hs).reg)).wpsh hU (fun b hb T =>
    (hx.mark hb T).busemann (fun z => ξ z.val) (fun z => hd _ (hb z.2))
      (o := fun z : b.Sample => o z) (fun s hs => (ho s hs).mark hb T)
      (hg.joint hb T))

lemma busemann_const (hx : MarkOn S U g x) (ξ : Tits (S A)) (o : S A)
    (hU : IsOpen U) (hg : On S U g) :
    WPSHOn U (fun z => ξ.busemann o (x z)) :=
  hx.busemann (o := fun _ => o) (fun _ => ξ) (fun _ _ => rfl)
    (fun _ _ => .const _) hU hg

end MarkOn

end OAI.NumberTheory.Langlands.Jensen
