module

public import OAI.NumberTheory.Langlands.StorageTransport
public import OAI.NumberTheory.Langlands.Twins

/-!
# Twins portable along a store morphism

A store morphism needn't preserve disjointness of the entire
ranges of the twins. The spare-range trick below makes it possible
to replace the target moves by genuine twins agreeing on the
transported region.
-/

public section
namespace OAI.NumberTheory.Langlands.Store

universe u
variable {S T : Store.{u}}

private theorem on_top (m : S.Move) (r : S.Region) :
    S.act m ⊤ = S.act m r ⊔ S.act m rᶜ := by
  rw [← S.act_sup, sup_compl_eq_top]

theorem Hom.spare (h : S.Hom T) {r : S.Region} {b : S.Move}
    (hb : Disjoint r (S.act b ⊤)) :
    ∃ k : T.Move, Disjoint (h.region r) (T.act k ⊤) := by
  have ha : Disjoint (T.act (h.move b) (h.region ⊤)) (T.act 1 (h.region ⊤)ᶜ) := by
    rw [← h.act, one_act]
    exact disjoint_compl_right.mono_left (h.mono le_top)
  obtain ⟨k,ha₁,ha₂⟩ := T.glue ha
  refine ⟨k, ?_⟩
  rw [on_top k (h.region ⊤), ha₁ _ le_rfl, ha₂ _ le_rfl, ← h.act, one_act]
  exact disjoint_sup_right.mpr ⟨h.disjoint hb, disjoint_compl_right.mono_left (h.mono le_top)⟩

/-- Extend twins on part of a store to the whole store using a spare move. -/
theorem twins_extend {a r : S.Region} (ha : a ≤ r) {m n k : S.Move}
    (he : S.Agree a m n) (hi : S.act m r ⊓ S.act n r = S.act m a)
    (hk : Disjoint (S.act m r ⊔ S.act n r) (S.act k ⊤)) :
    ∃ u v, S.Twins a u v ∧ S.Agree r u m ∧ S.Agree r v n := by
  have aux₁ (i) : Disjoint (S.act m r) (S.act (k*i) rᶜ) := by
    rw [mul_act]
    exact hk.mono le_sup_left (S.act_mono k le_top)
  have aux₂ (i) : Disjoint (S.act n r) (S.act (k*i) rᶜ) := by
    rw [mul_act]
    exact hk.mono le_sup_right (S.act_mono k le_top)
  obtain ⟨i,j,hij⟩ := S.split
  have aux : Disjoint (S.act (k*i) rᶜ) (S.act (k*j) rᶜ) := by
    rw [mul_act, mul_act]
    exact S.act_disjoint k (hij.mono (S.act_mono i le_top) (S.act_mono j le_top))
  obtain ⟨u,hu,hu'⟩ := S.glue (aux₁ i)
  obtain ⟨v,hv,hv'⟩ := S.glue (aux₂ j)
  refine ⟨u, v, ⟨(hu.mono ha).trans (he.trans (hv.symm.mono ha)), ?_⟩, hu, hv⟩
  rw [on_top u r, on_top v r,
    hu _ le_rfl, hv _ le_rfl, hu' _ le_rfl, hv' _ le_rfl, hu _ ha,
    inf_sup_right, inf_sup_left, inf_sup_left, hi,
    disjoint_iff.mp (aux₂ i).symm, disjoint_iff.mp (aux₁ j),
    disjoint_iff.mp aux, sup_bot_eq, sup_bot_eq, sup_bot_eq]

/-- Universal choice of twins witnessing support in the source
and, up to agreement on the transported region, in the target. -/
theorem exists_portable_twins (r : S.Region) :
    ∃ m n, S.Twins r m n ∧
      ∀ {T : Store.{u}} (h : S.Hom T), ∃ u v,
        T.Twins (h.region r) u v ∧
        T.Agree (h.region ⊤) u (h.move m) ∧
        T.Agree (h.region ⊤) v (h.move n) := by
  obtain ⟨m,n,ht⟩ := S.exists_twins r
  obtain ⟨i,j,hij⟩ := S.split
  have hp : S.Twins r (i*m) (i*n) := by
    constructor
    · intro s hs
      rw [mul_act, mul_act, ht.agree _ hs]
    · rw [mul_act, mul_act, mul_act, ← S.act_inf, ht.inf]
  refine ⟨_, _, hp, ?_⟩
  intro T h
  have hr : Disjoint (S.act (i*m) ⊤ ⊔ S.act (i*n) ⊤) (S.act j ⊤) := by
    rw [mul_act, mul_act, ← S.act_sup]
    exact hij.mono_left (S.act_mono i le_top)
  obtain ⟨k,hk⟩ := h.spare hr
  rw [h.sup, h.act, h.act] at hk
  refine twins_extend (h.mono le_top) (h.agree hp.agree) ?_ hk
  rw [← h.act, ← h.act, ← h.inf, hp.inf, h.act]

end OAI.NumberTheory.Langlands.Store
