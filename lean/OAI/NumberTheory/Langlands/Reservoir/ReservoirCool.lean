module
public import OAI.NumberTheory.Langlands.Reservoir.ReservoirDerived
public import OAI.NumberTheory.Langlands.UFrame.ReservoirFee
import OAI.NumberTheory.Langlands.Reservoir.ReservoirFF
import OAI.NumberTheory.Langlands.Wires.ApertureLift
import OAI.NumberTheory.Langlands.Wires.Lattice
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.Scale
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic

/-!
Effective criterion in the enlargement; short-window covering.
-/

public section
namespace OAI.NumberTheory.Langlands.Reservoir
open DG Depths _root_.CategoryTheory
open scoped Ac

variable {I : Type} (U : UFrame I) (P : I → Cloud) (w : Width)
  [U.CI] [Serre.Available.{0}] [∀ i, QLinear (P i).C] [Db.Law] [BUP.Law]

abbrev GaugeFee := UFrame.GaugeFee (u := intake U P w)

abbrev Cool := UFrame.Cool (intake U P w)
abbrev Hot := UFrame.Hot (intake U P w)

theorem intake_mass (M : (U.tank P w).cat) :
    (dPrice U P w).mass (intake U P w M).val = len _ M / w := by
  let := (Db.step_integral U (ap P w)).iMeasured
  refine ((Db.step_integral U (ap P w)).iMeasured_length _).symm.trans ?_
  rw [(intake_scales U P w).len_mul, div_eq_inv_mul]

variable [Brew] {U P w} {c d : ℝ}

theorem effective {X : (D U P w).Obj} (h : Cool U P w c X) :
    (cmp U P w).h.essImage X := by
  have := (cmp_ff U P w).1
  refine h.control w.2 (intake_equiv U P w).essSurj
    (cmp_shows U P w).display.sealed_ess.toStable ?_
  exact fun M ↦ ⟨_, ⟨(cmpUp U P w).app M⟩⟩


local notation "p" => (-1/2 : ℝ)

theorem profile_killed {Y : (Eff U P w).Obj}
    (hc : Cool U P w c ((cmp U P w).obj Y))
    (hd : Hot U P w d ((cmp U P w).obj Y))
    (M : basin U P w) (i : IsoA (Db.unit _ M) ((effPrice U P w).H p Y)) :
    (len _).profile (Aperture.incl M) 0 ≤ c*w/2 ∧ Killed d (Aperture.incl M) := by
  have l := (cmp_shows U P w).display
  rw [Price.scale_one] at l
  obtain ⟨j⟩ := l.piece p (p+1) Y
  let e := (cmpUp U P w).symm.app M ≪≫ (cmp U P w).h.mapIso i.unheart ≪≫ j.symm
  exact ⟨hc.piece_profile w.2 M e, hd.piece_killed w.2 (intake_equiv ..).essSurj
    (intake_mass U P w) M e⟩


theorem cover {v : Width} (h : w ≤ v) {Y : (Eff U P v).Obj}
    (y : (effWide U P h).h.essImage Y)
    (hc : Cool U P v c ((cmp U P v).obj Y))
    (hd : Hot U P v d ((cmp U P v).obj Y))
    (R : (U.brew P).N) (hr : c*v/2 ≤ (U.brew P).W.rank R)
    {s : ℝ} (hs : 0 ≤ s) (ds : d ≤ s) (sw : s ≤ w) (wv : (w : ℝ) + s ≤ v) :
    let R' : basin U P v := (U.brew P).W.pane (sw.trans h) R
    ∃ M, (∃ g : Mor R' M, g.Epic) ∧ (∃ a : Mor M R', a.Monic) ∧
      ∃ f : (Db.up _).obj M ⟶ Y, ((effPrice U P v).Hmap p f).IsIso := by
  dsimp only
  obtain ⟨M, ⟨i⟩⟩ := (Db.unit_equiv _).essSurj ((effPrice U P v).H p Y)
  obtain ⟨r, k⟩ := profile_killed hc hd M i
  have epi := (U.brew P).W.pane_cover (sw.trans h) R (k.mono ds) (r.trans hr)
  obtain ⟨f, hf⟩ := (U.brew P).W.aperture_lift h y R hs sw wv M epi i.hom
  have iso := i.hom_isIso
  rw [← hf] at iso
  exact ⟨M, epi, (U.brew P).W.cocover_sharp R (k.mono ds) (r.trans hr),
    f, iso.of_seq_right (IsoA.hom_isIso _)⟩

end OAI.NumberTheory.Langlands.Reservoir
