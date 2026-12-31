module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Wage.Ledger
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.High

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Wage

open _root_.CategoryTheory DG Lab Probe Filter
open Supply PIT Emission Oriel
open scoped Ac

public theorem claimLaw : ClaimLaw := by
  constructor
  intro _ I K _ T P c r A w γ h ha
  unfold Stout at ha
  -- Every live test inherits from a domestic one.
  have to_pos {X} {f : X ⟶ r.root} (hf : Stern.Pos P.U P.F P.m c w A (f ≫ γ.hom)) :
      r.Positive A f := by
    unfold Reader.Positive
    unfold Stern.Pos at hf
    filter_upwards [hf, ha] with y hpos sq p qty hp u Q renew
    subst y
    obtain ⟨e, he, _, _, link⟩ := h.link p hp u
    exact (link A Q sq renew f).mpr (hpos e he)
  -- Actual readings at rank one are available for every high width.
  have to_sparse {X} {f : X ⟶ r.root} (hf : r.Positive A f) :
      r.Sparse A f := by
    unfold Reader.Sparse
    unfold Reader.Positive at hf
    filter_upwards [hf, ha, upper_white P.F] with y hpos sq hw
    obtain ⟨p, qty, hp, rk⟩ := h.viable y hw
    obtain ⟨u⟩ := h.ticket p hp
    obtain ⟨Q, renew⟩ := h.issue A y sq
    exact ⟨p, qty, rk, hp, u, Q, renew, hpos p qty hp u Q renew⟩
  -- Redemption preserves the sparse witness's rank,
  -- and the mint shared across widths.
  have to_once {X} {f : X ⟶ r.root} (hf : r.Sparse A f) :
      Stern.Once P.U P.F P.m c w A (f ≫ γ.hom) := by
    refine ⟨r.Y, ?_⟩
    unfold Reader.Sparse at hf
    filter_upwards [hf, ha] with y hy sq
    obtain ⟨p, qty, rk, hp, u, Q, renew, reads⟩ := hy
    subst y
    obtain ⟨e, he, mint, rank, link⟩ := h.link p hp u
    exact ⟨e, mint, he, rank.trans rk, (link A Q sq renew f).mp reads⟩
  refine ⟨to_pos, to_sparse, to_once, ?_⟩
  rintro active ⟨_, g, hg⟩ _ f
  exact ⟨fun hf => (active.once hg).mpr (to_once hf), fun hf => to_sparse (to_pos hf)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Wage
