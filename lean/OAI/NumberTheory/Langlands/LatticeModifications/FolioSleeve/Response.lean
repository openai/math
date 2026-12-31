module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Responsive

import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Tariff
import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Solvent

/-!
# Response activation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

namespace Scheme

open Finset Vacuum

variable {S : Scheme} {d : Draft} {T : Tray}

private lemma responsive (l : S.Legible d T)
    {R ε ξ M} (sol : S.Solvency d T R ε ξ M) (fgy : Frugal d T ξ) :
    S.Responsive d T R (cap T.kit.tokens) ε ξ M where
  legible := l
  charges {s F A} := by
    intro sub f b n
    let pack : S.Packet d T s A := ⟨b,n,l⟩
    have good t (a : t ∈ snow A) :=
      sol s (image_subset_image sub f) t (pack.slot _ (snow_sub _ a)) (pack.parcel a).kind
    have snow_le := (snow_sub A).trans b.valid
    obtain ⟨c,k⟩ := pack.tint_ne
    -- Use the group with largest grain width.
    obtain ⟨_,m,g⟩ := exists_max_image _ (fun t => (S.stroke d t).bite) pack.owes
    obtain ⟨δ,p,due,e⟩ := (good _ m).pays
    have lo : δ ≤ S.margin d A := due.trans
      (single_le_sum (fun _ a => (good _ a).pos.le) m)
    have hi : S.margin d A ≤ ξ :=
      (sum_le_sum (fun _ a => (good _ a).small)).trans (fgy.total snow_le)
    refine ⟨_,δ,S.tariff c,rfl,pack.fee f k (p.trans_le lo),p,?_,
      lo.trans (pack.margin_eq k).symm.le,(pack.margin_eq k).le.trans hi,?_⟩
    · calc
        _ ≤ ∑ _ ∈ snow A, (2 : ℝ) := sum_le_sum fun _ a => by linarith [(good _ a).foot]
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul,cap]
          linarith [Nat.cast_le (α:=ℝ) |>.mpr (card_le_card snow_le)]
    · intro _ y
      obtain ⟨_,a,v⟩ := flake y
      rw [pack.grain k a v]
      exact (g _ a).trans e

end Scheme

theorem ResponseLaw.proved : ResponseLaw where
  responsive h τ _ _ _ hr he hx := by
    filter_upwards [h.legible,h.solvency τ hr he hx,h.ae_frugal hx] with _ l s f
    exact ⟨_,by unfold Scheme.cap; positivity,Scheme.responsive l s f⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
