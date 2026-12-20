module
public import OAI.NumberTheory.ShaFiniteness.Jets.RamBridge
public import OAI.NumberTheory.ShaFiniteness.Jets.PairBridge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Jets.Workshop
open OAI.NumberTheory.RankCircuits

theorem Routes.specs {E : EC.Geo} {u : Param} {M : Type} {D : ActData E u} {s : ℝ}
    {W : Workshop D s} {J : ArchKit D.arena} {l : Layout u M}
    {S : Switch D.arena M} (h : W.Routes J l S) :
    Specs W J l S (W.hub l S) where
  eligible := h.eligible
  onPool := h.onPool
  clears := h.clears
  idle := h.idle
  ram _ hot w := h.ram w hot
  atP σ := W.center_at l σ _ (fun i => S.site_z i σ)
  bridge w := h.bridge w

end OAI.NumberTheory.ShaFiniteness.Jets.Workshop
