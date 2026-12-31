module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Receipt

import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Bins

/-!
# Summarizing receipts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

open Filter
open scoped Topology

namespace Scheme

variable {S : Scheme} {d : Draft} {T : Tray} {ε : ℝ}

private lemma receipt (l : S.Legible d T) (f : S.Fine d T ε)
    (s : Stable d T ε) (b : Bin d ε) :
    S.Receipt d T ε where
  legible := l
  stretch := s.stretch
  keeps := ⟨le_trans (le_add_of_nonneg_right (Vacuum.β_pos d 1).le)
    (buffer_more d),s.frugal.room⟩
  premium_coin := premium_coin d
  dyadic _ m _ := dyadic (l.n m)
  companion _ m on_ _ e := Parcel.companions ⟨l,m,e⟩ on_
  order _ _ k _ x _ y := stroke_lags x y k
  tabulate _ a on_ := Clear.tabulate ⟨l,a,on_⟩
  delta _ a on_ := Clear.delta ⟨l,a,on_⟩ f s b
  drift _ a on_ c := by simpa using Clear.floor ⟨l,a,on_⟩ c le_rfl (one_scale _).le
  rms _ a on_ := Clear.rms ⟨l,a,on_⟩ s.pos f
  upward _ a on_ c := Clear.total ⟨l,a,on_⟩ s c
  reserve _ _ := reserve
  surplus _ a on_ _ _ m _ e _ k := Clear.surplus ⟨l,a,on_⟩ m e k

end Scheme

theorem ReceiptLaw.of_mesh
    (mesh_small :
      Tendsto (fun n : ℕ => ((n : ℝ)^2 + 1) * ((mesh n : ℝ) + thin n)) atTop (𝓝 0)) :
    ReceiptLaw where
  receipts h ε e := by
    have sm := ((mesh_small.comp h.valid_tempo.design.tendsto).eventually
      (gt_mem_nhds (half_pos e)))
    filter_upwards [h.legible,h.fine e,h.stable e,sm] with _ l f s b
    refine Scheme.receipt l f s ?_
    rw [Scheme.Bin,mul_left_comm,← le_div_iff₀' (by norm_num)]
    exact b.le

end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
