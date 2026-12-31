module

public import OAI.NumberTheory.Langlands.TimeGroup
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Topology.Connected.TotallyDisconnected

/-! Homomorphisms preserving the time coordinate. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.TimeGroup

open Function Topology

variable {G H J : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Group J] [TopologicalSpace J]

/-- Preserves first projection to time. -/
structure TimePreserving (f : TimeGroup G →ₜ* TimeGroup H) : Prop where
  fst (z : TimeGroup G) : (f z).1 = z.1

/-- Restrict to the compact factor (then project). -/
def compactPart (f : TimeGroup G →ₜ* TimeGroup H) : G →ₜ* H :=
  (.comp (.snd _ _) (f.comp (.inr _ _)))

/-- Compact part of the kernel. -/
def compactKer (f : TimeGroup G →ₜ* TimeGroup H) : Subgroup G :=
  (compactPart f).toMonoidHom.ker

instance (f : TimeGroup G →ₜ* TimeGroup H) : (compactKer f).Normal :=
  inferInstanceAs ((compactPart f).toMonoidHom.ker.Normal)

/-- Compact drift with respect to time. -/
def drift (f : TimeGroup G →ₜ* TimeGroup H) : Multiplicative ℝ →ₜ* H :=
  (.comp (.snd _ _) (f.comp (.inl _ _)))

@[simp] lemma compactPart_map (f : G →ₜ* H) : compactPart (map f) = f := rfl

@[simp] lemma compactKer_map (f : G →ₜ* H) : compactKer (map f) = f.toMonoidHom.ker := rfl

lemma snd_eq_drift_mul (f : TimeGroup G →ₜ* TimeGroup H) (z : TimeGroup G) :
    (f z).2 = drift f z.1 * compactPart f z.2 := by
  have e : f z = f (z.1, 1) * f (1, z.2) := by rw [← map_mul]; simp
  exact congrArg Prod.snd e

namespace TimePreserving

lemma id : TimePreserving (ContinuousMonoidHom.id (TimeGroup G)) := ⟨fun _ => rfl⟩

lemma map (f : G →ₜ* H) : TimePreserving (TimeGroup.map f) := ⟨fun _ => rfl⟩

lemma comp {g : TimeGroup H →ₜ* TimeGroup J} {f : TimeGroup G →ₜ* TimeGroup H}
    (hg : TimePreserving g) (hf : TimePreserving f) :
    TimePreserving (g.comp f) :=
  ⟨fun _ => (hg.fst _).trans (hf.fst _)⟩

variable {f : TimeGroup G →ₜ* TimeGroup H}

lemma compact (hf : TimePreserving f) (g : G) :
    f (1, g) = (1, compactPart f g) :=
  Prod.ext (hf.fst _) rfl

lemma apply_eq_one (hf : TimePreserving f) (z : TimeGroup G) :
    f z = 1 ↔ z.1 = 1 ∧ z.2 ∈ compactKer f := by
  rw [Prod.ext_iff, Prod.fst_one, Prod.snd_one, hf.fst]
  apply and_congr_right
  obtain ⟨t,g⟩ := z
  intro (ht : t = 1)
  subst t
  rfl

lemma ker_le_iff (hf : TimePreserving f) {g : TimeGroup G →ₜ* TimeGroup J}
    (hg : TimePreserving g) :
    f.toMonoidHom.ker ≤ g.toMonoidHom.ker ↔ compactKer f ≤ compactKer g := by
  constructor
  · intro h x hx
    exact ((hg.apply_eq_one (1, x)).1 (h ((hf.apply_eq_one _).2 ⟨rfl, hx⟩))).2
  · intro h z hz
    replace hz := (hf.apply_eq_one z).1 hz
    exact (hg.apply_eq_one _).2 ⟨hz.1, h hz.2⟩

lemma compactPart_comp (hf : TimePreserving f) (g : TimeGroup H →ₜ* TimeGroup J) :
    compactPart (g.comp f) = (compactPart g).comp (compactPart f) := by
  ext x
  change (g (f (1, x))).2 = _
  rw [hf.compact]
  rfl

lemma compactPart_surjective (hf : TimePreserving f) (hs : Surjective f) :
    Surjective (compactPart f) := by
  intro y
  obtain ⟨⟨t,x⟩,e⟩ := hs (1, y)
  have ht : t = 1 := (hf.fst _).symm.trans (congrArg Prod.fst e)
  subst t
  exact ⟨x,congrArg Prod.snd e⟩

lemma surjective (hf : TimePreserving f) (hs : Surjective (compactPart f)) :
    Surjective f := by
  rintro ⟨t,y⟩
  obtain ⟨x,hx⟩ := hs ((drift f t)⁻¹ * y)
  refine ⟨(t,x), Prod.ext (hf.fst _) ?_⟩
  simp only [snd_eq_drift_mul, hx, mul_inv_cancel_left]

variable [CompactSpace G] [T2Space H]

lemma isProperMap (hf : TimePreserving f) : IsProperMap f :=
  isProperMap_of_comp_of_t2 (map_continuous f) continuous_fst (by
    rw [show Prod.fst ∘ f = Prod.fst from funext hf.fst]
    exact isProperMap_fst_of_compactSpace)

lemma isClosed_range (hf : TimePreserving f) : IsClosed (Set.range f) :=
  hf.isProperMap.isClosedMap.isClosed_range

lemma isQuotientMap (hf : TimePreserving f) (hs : Surjective f) :
    IsQuotientMap f :=
  hf.isProperMap.isClosedMap.isQuotientMap (map_continuous _) hs

lemma factor_iff (hf : TimePreserving f) (hs : Surjective f) {g : TimeGroup G →ₜ* TimeGroup J}
    (hg : TimePreserving g) :
    (∃ h : TimeGroup H →ₜ* TimeGroup J, TimePreserving h ∧ h.comp f = g) ↔
      compactKer f ≤ compactKer g := by
  rw [← hf.ker_le_iff hg]
  constructor
  · rintro ⟨h,_,rfl⟩ z (hz : f z = 1)
    change h (f z) = 1
    rw [hz,map_one]
  · intro hker
    let g' := f.toMonoidHom.liftOfSurjective hs ⟨g.toMonoidHom,hker⟩
    have he (z) : g' (f z) = g z :=
      f.toMonoidHom.liftOfRightInverse_comp_apply _ _ _ _
    have hc : Continuous g' := by
      rw [(hf.isQuotientMap hs).continuous_iff]
      rw [show g' ∘ f = g from funext he]
      exact map_continuous _
    refine ⟨⟨g', hc⟩, ⟨?_⟩, DFunLike.ext _ _ he⟩
    intro z; obtain ⟨z,rfl⟩ := hs z
    change (g' (f z)).1 = _
    rw [he, hg.fst, hf.fst]

lemma has_inverse (hf : TimePreserving f) (hs : Surjective f) (hi : Injective f) :
    ∃ h : TimeGroup H →ₜ* TimeGroup G, TimePreserving h ∧
      h.comp f = .id _ ∧ f.comp h = .id _ := by
  have hker := (hf.ker_le_iff id).mp (fun z hz => hi (hz.trans (map_one f).symm))
  obtain ⟨h,hh,e⟩ := (hf.factor_iff hs id).2 hker
  refine ⟨h,hh,e,DFunLike.ext _ _ ?_⟩
  intro z; obtain ⟨x,rfl⟩ := hs z
  exact congrArg f (DFunLike.congr_fun e x)

end TimePreserving

lemma drift_center (f : TimeGroup G →ₜ* TimeGroup H) (hs : Surjective f)
    (t : Multiplicative ℝ) :
    drift f t ∈ Subgroup.center H := by
  rw [Subgroup.mem_center_iff]
  intro y
  obtain ⟨z,hz⟩ := hs (1, y)
  have e : (1, y) * f (t, 1) = f (t, 1) * (1, y) := by
    rw [← hz, ← map_mul, ← map_mul]
    congr 1
    apply Prod.ext (mul_comm _ _)
    simp
  exact congrArg Prod.snd e

lemma central_is_one [Finite (Subgroup.center H)] [T2Space H]
    (d : Multiplicative ℝ →ₜ* H) (hd : ∀ t, d t ∈ Subgroup.center H)
    (t : Multiplicative ℝ) : d t = 1 := by
  have hc : Continuous (fun t : ℝ =>
      (⟨d (.ofAdd t), hd _⟩ : Subgroup.center H)) :=
    ((map_continuous d).comp (Continuous.ofAdd continuous_id)).subtype_mk _
  calc d t = d 1 := congrArg Subtype.val (PreconnectedSpace.constant inferInstance hc
          (x := t.toAdd) (y := 0))
       _ = _ := map_one _

lemma TimePreserving.eq_map [Finite (Subgroup.center H)] [T2Space H]
    {f : TimeGroup G →ₜ* TimeGroup H} (hf : TimePreserving f) (hs : Surjective f) :
    f = TimeGroup.map (compactPart f) := by
  refine DFunLike.ext _ _ fun z => Prod.ext (hf.fst _) ?_
  rw [snd_eq_drift_mul, central_is_one _ (drift_center f hs), one_mul]
  rfl

end OAI.NumberTheory.Langlands.TimeGroup

