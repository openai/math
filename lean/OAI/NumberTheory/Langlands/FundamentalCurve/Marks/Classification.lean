module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Marks.Frac
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Generation

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Marks

open Sites Display TopologicalSpace
open scoped CompactlySupported

variable {X : Type} [TopologicalSpace X] {k : Type} [CommRing k] {D : Display k}
variable (M : Marks X D)

/-- Properties both for unary and graph orders.
The classification and its immediate consequences below express the ordered group
isomorphism: multiplication vs addition, order reversal in both directions, unit
and inverse, bijectivity on the specified subsets. -/
structure Classifies : Prop extends M.Fracs where
  ord_le_iff {a b} : M.ord b ≤ M.ord a ↔ a ≤ b
  largest {s I} : Eqn.patch I ≤ M.patch s → I ≤ M.m s
  reflects (s) {I J} : Eqn.frac I (M.patch s) ≤ J.frac (M.patch s) → I ≤ J
  generated {s I} : IsInvertible (M.m0 s) I → I.LocallyGenerated
  classify {s I} : IsInvertible (M.m0 s) I →
    ∃ f : C_c(X, ℝ), tsupport f ⊆ (s : Set X) ∧ M.frac s f = I

variable {M}

namespace Classifies

variable (h : M.Classifies) {s t : Compacts X} {f g : C_c(X, ℝ)}
include h

theorem le_m_iff {I} : I ≤ M.m s ↔ I.patch ≤ M.patch s :=
  ⟨fun i => Eqn.patch_mono i, h.largest⟩

theorem patch_le_iff : M.patch t ≤ M.patch s ↔ s ≤ t := by
  refine ⟨fun e => ?_, fun e => h.patch_anti e⟩
  exact (h.ord_le_iff.mp (h.largest e)).1

theorem patch_eq_top_iff : M.patch s = ⊤ ↔ s = ⊥ := by
  rw [← top_le_iff, ← h.patch_bot, h.patch_le_iff, le_bot_iff]


theorem patch_injective : Function.Injective M.patch :=
  fun _ _ e => le_antisymm (h.patch_le_iff.mp e.ge) (h.patch_le_iff.mp e.le)

theorem ord_injective : Function.Injective M.ord :=
  fun _ _ e => le_antisymm (h.ord_le_iff.mp e.ge) (h.ord_le_iff.mp e.le)

theorem eqn_injective (s) :
    Function.Injective (fun I : D.Eqn => I.frac (M.patch s)) :=
  fun _ _ e => le_antisymm (h.reflects s e.le) (h.reflects s e.ge)

theorem pos_le_iff (s) {a b} : M.pos s b ≤ M.pos s a ↔ a ≤ b :=
  ⟨fun e => h.ord_le_iff.mp (h.reflects s e), fun e => h.pos_anti _ e⟩

theorem frac_le_iff (hf : tsupport f ⊆ (s : Set X)) (hg : tsupport g ⊆ (s : Set X)) :
    M.frac s f ≤ M.frac s g ↔ g ≤ f := by
  refine ⟨fun e x => ?_, h.frac_anti hg hf⟩
  obtain ⟨a,b,_,_,ab,p⟩ := (h.signed hf).diff
  obtain ⟨c,d,_,_,cd,q⟩ := (h.signed hg).diff
  have z := mul_le_mul' (mul_le_mul' e (le_refl (M.pos s b))) (le_refl (M.pos s d))
  rw [p, mul_right_comm (M.frac s g), q, ← h.pos_add, ← h.pos_add] at z
  have i := ((h.pos_le_iff s).mp z).2 x
  rw [cd, ab, le_sub_iff_add_le, sub_add_eq_add_sub, sub_le_iff_le_add]
  exact i


theorem frac_inj (hf : tsupport f ⊆ (s : Set X)) (hg : tsupport g ⊆ (s : Set X))
    (e : M.frac s f = M.frac s g) : f = g :=
  le_antisymm ((h.frac_le_iff hg hf).mp e.ge) ((h.frac_le_iff hf hg).mp e.le)

theorem frac_m0 (hf : tsupport f ⊆ (s : Set X)) :
    M.frac s f ≤ M.m0 s ↔ 0 ≤ f := by
  have hz : tsupport ⇑(0 : C_c(X, ℝ)) ⊆ (s : Set X) := by
    change tsupport (0 : X → ℝ) ⊆ _
    simp
  rw [← h.frac_zero, h.frac_le_iff hf hz]

theorem frac_le_one (hf : tsupport f ⊆ (s : Set X)) :
    M.frac s f ≤ 1 ↔ 0 ≤ f := by
  rw [← h.frac_m0 hf]
  refine ⟨fun e => ?_, fun i => i.trans (Eqn.frac_le_one _)⟩
  have z := mul_le_mul' (le_refl (M.m0 s)) e
  rwa [h.clip hf, mul_one] at z

theorem eqn_iff (hf : tsupport f ⊆ (s : Set X)) :
    (∃ I : D.Eqn, I.frac (M.patch s) = M.frac s f) ↔ 0 ≤ f := by
  refine ⟨?_, fun e => ⟨_, (h.frac_nonneg hf e).symm⟩⟩
  rintro ⟨I, i⟩
  exact (h.frac_le_one hf).mp (i.ge.trans (Eqn.frac_le_one _))


theorem invertible_iff {I} : IsInvertible (M.m0 s) I ↔
    ∃ f : C_c(X, ℝ), tsupport f ⊆ (s : Set X) ∧ M.frac s f = I := by
  refine ⟨h.classify, ?_⟩
  rintro ⟨f,hf,rfl⟩
  exact (h.pair hf).isInvertible

/-- Intrinsic test for positive continuous orders. -/
theorem positive_iff {I : D.Eqn} :
    IsInvertible (M.m0 s) (I.frac (M.patch s)) ↔ ∃ a, Pattern.Profile s a ∧ M.ord a = I := by
  refine ⟨?_, ?_⟩
  · intro hI
    obtain ⟨f,hf,he⟩ := h.classify hI
    have h₀ := (h.eqn_iff hf).mp ⟨I, he.symm⟩
    exact ⟨_, Pattern.profile_bulge hf, h.eqn_injective s
      ((h.frac_nonneg hf h₀).symm.trans he)⟩
  · rintro ⟨a,ha,rfl⟩
    exact h.inv ha

theorem pos_invertible_iff {a} : IsInvertible (M.m0 s) (M.pos s a) ↔ Pattern.Profile s a := by
  refine ⟨fun i => ?_, h.inv⟩
  obtain ⟨b,hb,e⟩ := h.positive_iff.mp i
  rwa [← h.ord_injective e]

theorem invertible_continuous (a : Pattern X) :
    IsInvertible (M.m0 a.foot) (M.pos a.foot a) ↔ Continuous a :=
  h.pos_invertible_iff.trans ⟨fun i => i.continuous, fun c => ⟨rfl,c⟩⟩

end Classifies


variable (M) [T2Space X]

/-- Detection of the graph ideals on Y² and on the squared curve:
`fc:topos:detection`. Equation locus conditions are tested on all affines. -/
structure Detects : Prop extends M.Classifies where
  via_points {b : Pattern X} {I} :
    (∀ x ∈ b.carrier, I ≤ M.ord (.single x ⟨b x, b.nonneg x⟩)) → I ≤ M.ord b
  detects {b} {I : D.Eqn} :
    (∀ T, (M.ord b).on T = ⊥ → I.on T = ⊥) → I ≤ M.ord b
  largest_open {U : D.Patch} {s : Compacts X} :
    (∀ x ∈ s, ∀ T, (M.m {x}).on T = ⊥ → U.on T = ⊥) → U ≤ M.patch s

namespace Detects

variable {M} (h : M.Detects)
include h

theorem vanishes_iff {b} {I : D.Eqn} :
    (∀ T, (M.ord b).on T = ⊥ → I.on T = ⊥) ↔ I ≤ M.ord b :=
  ⟨h.detects, fun e T i => le_bot_iff.mp ((e T).trans i.le)⟩

theorem locus_subset {a b} :
    (∀ T, (M.ord a).on T = ⊥ → (M.ord b).on T = ⊥) ↔ a ≤ b :=
  h.vanishes_iff.trans h.ord_le_iff


set_option backward.isDefEq.respectTransparency.types false in
theorem point_vanishes_iff {b : Pattern X} {I : D.Eqn} :
    (∀ x ∈ b.carrier, ∀ T,
      (M.ord (.single x ⟨b x, b.nonneg x⟩)).on T = ⊥ → I.on T = ⊥) ↔ I ≤ M.ord b := by
  simp only [h.vanishes_iff]
  refine ⟨h.via_points, fun i x hx => i.trans (h.anti ?_)⟩
  refine ⟨Set.singleton_subset_iff.mpr hx, fun y => ?_⟩
  by_cases e : y = x
  · rw [e, Pattern.single_apply]; exact le_rfl
  · simp [Pattern.single, Pattern.const_apply, e, b.nonneg]

theorem misses_iff {s : Compacts X} {U : D.Patch} :
    (∀ x ∈ s, ∀ T, (M.m {x}).on T = ⊥ → U.on T = ⊥) ↔ U ≤ M.patch s := by
  refine ⟨h.largest_open, fun e x hx T i => ?_⟩
  have j : U ≤ M.patch {x} := e.trans (h.patch_anti (Set.singleton_subset_iff.mpr hx))
  apply le_bot_iff.mp
  refine (j T).trans ?_
  rw [Marks.patch, Eqn.patch_on, i, affD_bot]

end Detects
end OAI.NumberTheory.Langlands.FundamentalCurve.Marks
