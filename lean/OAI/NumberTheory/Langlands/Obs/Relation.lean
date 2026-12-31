module

public import OAI.NumberTheory.Langlands.ObsBasic
import OAI.NumberTheory.Langlands.CutsGap

/-!
# Observations via representing pairs

To construct a specialization it suffices to give pairs of predicates (source, target)
with a numerical condition involving any two pairs. This is convenient when negotiating
different presentations of the same predicate or using an approximation. See `Obs.Limit`
for density.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Obs

open scoped Ac

variable {C : Ac} {X Y : C}
variable {G : Type} [Ring G] [PartialOrder G] {S T : RankPP C G}

structure IsRel (S T : RankPP C G) (s : G)
    (R : ∀ {X}, S.pred X → T.pred X → Prop) : Prop where
  nonneg : 0 ≤ s
  bot {X : C} : R (⊥ : S.pred X) ⊥
  top {X : C} : R (⊤ : S.pred X) ⊤
  len : ∀ ⦃X⦄ ⦃p : S.pred X⦄ ⦃q⦄, R p q → T.len q = s * S.len p
  map_sup : ∀ ⦃X Y⦄ (f : Mor X Y) ⦃p q p' q'⦄, R p q → R p' q' →
    T.len (T.map f q ⊔ q') ≤ s * S.len (S.map f p ⊔ p')

theorem isRel (o : Obs S T) : IsRel S T o.scale (fun p q => o.sp p = q) where
  nonneg := o.nonneg
  bot := o.sp_bot
  top := o.sp_top
  len := by rintro _ p _ rfl; exact o.len p
  map_sup := by
    rintro X Y f p _ p' _ rfl rfl
    rw [← o.len]
    exact T.strict.mono (sup_le (o.inc f le_sup_left) (o.toSpMap.mono le_sup_right))

namespace IsRel

variable {s : G} {R : ∀ {X}, S.pred X → T.pred X → Prop} (h : IsRel S T s R)
include h

theorem inc (f : Mor X Y) {p q p' q'} (hp : R p q) (hp' : R p' q') (hle : S.map f p ≤ p') :
    T.map f q ≤ q' := by
  have h₁ := h.map_sup f hp hp'
  rw [sup_eq_right.mpr hle, ← h.len hp'] at h₁
  exact sup_eq_right.mp (T.strict.eq_of_le le_sup_right h₁).symm

theorem le {p p' : S.pred X} {q q'} (hp : R p q) (hp' : R p' q') (hle : p ≤ p') :
    q ≤ q' := by simpa using h.inc (aid X) hp hp' (by simpa using hle)

theorem unique {p : S.pred X} {q q'} (hq : R p q) (hq' : R p q') : q = q' :=
  le_antisymm (h.le hq hq' le_rfl) (h.le hq' hq le_rfl)

theorem dist_le [IsOrderedAddMonoid G] {p p' : S.pred X} {q q'}
    (hp : R p q) (hp' : R p' q') :
    T.len.dist q q' ≤ s * S.len.dist p p' := by
  have g {p p' : S.pred X} {q q'} (hp : R p q) (hp' : R p' q') :
      T.len.gap q q' ≤ s * S.len.gap p p' := by
    rw [T.len.gap_eq, S.len.gap_eq, h.len hp', mul_sub]
    refine sub_le_sub ?_ le_rfl
    simpa using h.map_sup (aid X) hp hp'
  rw [T.len.dist_eq, S.len.dist_eq, mul_add]
  exact add_le_add (g hp hp') (g hp' hp)

variable (ht : ∀ ⦃X⦄ (p : S.pred X), ∃ q, R p q)

/-- Construct the observation in case of full domain. -/
noncomputable def obs (h : IsRel S T s R)
    (ht : ∀ ⦃X⦄ (p : S.pred X), ∃ q, R p q) : Obs S T where
  sp p := (ht p).choose
  sp_bot := h.unique (ht _).choose_spec h.bot
  sp_top := h.unique (ht _).choose_spec h.top
  inc f _ _ hle := h.inc f (ht _).choose_spec (ht _).choose_spec hle
  scale := s
  nonneg := h.nonneg
  len _ := h.len (ht _).choose_spec

theorem obs_rel (p : S.pred X) : R p ((h.obs ht).sp p) :=
  (ht p).choose_spec

theorem obs_eq {p : S.pred X} {q} (hp : R p q) : (h.obs ht).sp p = q :=
  h.unique (h.obs_rel ht p) hp

end IsRel
end OAI.NumberTheory.Langlands.Obs
