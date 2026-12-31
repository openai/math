module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Spool
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Market.Wave
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Border
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.DockRights
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.FareUses
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.CassetteAPI
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage

/-! Verification of fees and travel rights for elementary moves. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Stereo Filter Stand


open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {t : Twin} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U t.fx t.fy m} {M : Type} [GeneralizedBooleanAlgebra M]
    {σ : Tide.Strait t} {c : Trolley h M} {p : x.Buttons} {s : ℕ → ℕ} {fee : Qty → M → ℝ}

theorem Market.spool (k : Market p s σ c) (free : Free σ c fee) (f : Fiscal σ c fee)
    (cast : h.billX.Cast) : Spool c where
  cast := cast
  mid {a _} g := k.hot_add (seed_le g.e) le_rfl a.3
  funded a q := k.staff.fits (k.wave a.3 q.2)

  toll {a b} g _ _ := by
    refine ⟨⟨g.shot, Freight.legal_toll (H := h.hedgeY) rfl ?_ _⟩, rfl⟩
    have e : g.e.shoot.mx.Uses U h.hedgeX.region :=
      Tape.Uses.mx ((Freight.shoot_uses g.e.shoot).mpr g.e.legal.supports)
    have b := Loom.uses (L := h.billX.edict.loom) g.go
    refine Tape.uses_cut (MX.Uses.seq (MX.Uses.wr (MX.Uses.wl (e.mono ?_) _) _)
      (MX.Uses.wl (b.mono ?_) _)) _
    · exact k.valid.layout.mono (fun _ l => l.seed_le)
    · exact k.valid.layout.mono (fun _ l => l.test_le)
  slip {v w} e {u} hv hw q := by
    have := f.complete
    have a := f.purse _ _ _ hv q.2
    have b := f.purse _ _ _ hw q.2
    have le : c.label v u q.val ≤ c.label w u q.val :=
      add_le_add (add_le_add (seed_le e) le_rfl) le_rfl
    have le' : ∀ᶠ i in U.f, turn c v u q.val i ≤ turn c w u q.val i :=
      e.legal.width.mono fun _ j => add_le_add (add_le_add j le_rfl) le_rfl
    have send := free.sends a.wide a.swell b.wide b.swell le le' (slide c e u q.val)
    exact ⟨⟨_,_,a.funds.extend (b.funds.pre _ send)⟩, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
