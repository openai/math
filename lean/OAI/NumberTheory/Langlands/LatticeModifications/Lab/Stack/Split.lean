module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Solvent
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.SplitAPI
import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Quotes
import OAI.NumberTheory.Langlands.BUP.Summable.TakeCalc
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Splitting a bill
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stack

open CategoryTheory Filter Topology Venue

variable {ι : Type} {L : Lab ι}
  {I : Type} {U : UFrame I}
  {J : I → Type} {V : ∀ i, UFrame (J i)}
  {K : Type} {W : UFrame K}

variable (s : Stack U V W L)

abbrev shop (i : I) (j : J i) := s.A (s.r ⟨i,j⟩)
abbrev mall (i) := mix (V i) (s.shop i)

variable (x : ∀ k, (s.A k).C.Obj → ℂ)

abbrev shopFee (i : I) (j : J i) := x (s.r ⟨i,j⟩)
abbrev mallFee (i) := pool (V i) (s.shop i) (s.shopFee x i)

structure Ledger : Prop where
  flat : Solvent W s.A x
  outer : U.CI
  inner : ∀ᶠ i in U.f, (V i).CI

namespace Ledger

variable {s x} (h : s.Ledger x)
include h

lemma shop : ∀ᶠ i in U.f, Solvent (V i) (s.shop i) (s.shopFee x i) := by
  obtain ⟨k, hk⟩ := h.flat.purse.bound
  have hb := (UFrame.eventually_bind U).mp (s.r.tendsto.eventually h.flat.crew.bench)
  have hc := (UFrame.eventually_bind U).mp (s.r.tendsto.eventually h.flat.purse.eventually)
  have hk' := (UFrame.eventually_bind U).mp (s.r.tendsto.eventually hk)
  filter_upwards [h.inner, hb, hc, hk'] with i ci b c e
  exact ⟨⟨ci, h.flat.crew.finite, _, b⟩, ⟨c, _, e⟩⟩

lemma good : s.Good h.flat.crew.degree where
  flat := h.flat.crew.stock
  outer := h.outer
  rows := by
    have := h.flat.crew.finite
    filter_upwards [h.inner, (UFrame.eventually_bind U).mp
      (s.r.tendsto.eventually h.flat.crew.bench)] with i ci b
    exact Catalog.family_stock b

variable [BookLaw] [Price.InitialAPI]

lemma mall : Solvent U s.mall (s.mallFee x) where
  crew :=
    { ci := h.outer
      finite := h.flat.crew.finite
      bound := ⟨_, h.good.rows.mono fun _ r => r.inPrint.bench⟩ }
  purse :=
    { eventually := h.shop.mono fun _ c => c.charge
      bound := by
        obtain ⟨k, hk⟩ := h.flat.purse.bound
        use k
        filter_upwards [h.shop, (UFrame.eventually_bind U).mp (s.r.tendsto.eventually hk)]
          with i c b
        exact c.purse.funds c.crew (L.tube_subset_ctube L.base_mem) b }

variable [SplitLaw]

lemma pull :
    s.split.pull (pool U s.mall (s.mallFee x)) = pool W s.A x := by
  obtain ⟨p⟩ := h.good.computes
  funext X

  obtain ⟨X', ⟨e⟩⟩ := h.flat.valid.exists_rep X
  obtain ⟨a, rfl⟩ := h.good.extend X'
  apply tendsto_nhds_unique _ (h.flat.summable.tendsto_at h.flat.valid e)
  refine s.exit ?_ (h.mall.summable.tendsto_at h.mall.valid
    ((p.app a).symm ≪≫ s.split.h.mapIso e))
  filter_upwards [h.shop, a.piled, share a.x] with i o p si
  obtain ⟨e⟩ := p si
  exact o.summable.tendsto_at o.valid e

end Ledger
end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stack
