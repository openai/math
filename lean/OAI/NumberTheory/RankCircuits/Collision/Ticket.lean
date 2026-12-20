/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Show
public import OAI.NumberTheory.RankCircuits.Collision.Venue
public import OAI.NumberTheory.RankCircuits.Collision.Distance
public import OAI.NumberTheory.RankCircuits.Collision.Balance

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
set_option synthInstance.maxSize 4096
variable [PlaceAPI]
variable {z : Archive} (F : Cab z)

namespace Assembly.Cab

variable {s : Slot} {p : HParam} {ε : ℝˢ}

lemma base_fits (h : Spot ε p s) : (F.base ε p s).Fits gS := by
  rw [F.base_eq h.eps]
  exact (dawn_fits (F.dawn_ret h.ns) s).scale h.eps.2.2

lemma turn_ready {w : Paint lane} (hw : ∀ i, w i ≼ 1) :
    Pas.Ready F.air.home (tickMany (icomp w (hpGet F.air.mix))) :=
  .tick vol_volLong ((F.air.orth_mix_wing _ _).symm.get.map w)
    (fun i => by rw [icomp_apply]; trop only [hw (F.air.mix i)])

lemma turn_fits (hs : z.main.Live s) {w v : Paint lane} (hw : ∀ i, w i ≼ 1)
    (hv : ∀ i, v i ≼ 1) {M} (hm : zHt M = 0) (hf : Fits M w v) :
    SemiconjBy ((F.board s).seat M) (F.turn s w).hom (F.turn s v).hom :=
  (F.torch.trio hs).gun.fits_move (F.turn_ready hw) (F.turn_ready hv)
    (F.air.orth_mix_wing _ _).symm (by trop only [hm]) (hf.inf _).tick

lemma venue (hs : s.Good gS) : Venue gS (F.board s) where
  small := by trop
  lower := by rw [z.main.dim_X (by trop)]; rtrop
  upper := by rw [z.main.dim_X (by trop)]; rtrop
  seats := ⟨PackLog.focus F.air.mix (by unfold PackLog; rtrop only [z.spect_mod]),
    ((z.cold_fueled (by trop)).focus F.air.mix).toCovers.slim⟩


lemma hears_lamp (hs : s.Good gS) (hp : NS p) {M : zMat z.Spect} (hm : zHt M = 0) :
    Hears gS (F.lamp s p) ((z.helm s).seat M) (F.lamp s p) := by
  refine hears_of_cut (by trop) (dawn_fits (F.dawn_ret hp) s)
    (dawn_fits (F.dawn_ret hp) s) ?_
  intro u
  rw [Archive.helm_seat]
  refine (((F.dawn_ret hp).spectator (s := s) (by trop) _ ?_ u).weaken_eye (h := gS) (by trop)).tiny
  refine (show ∀ x : ℝˢ, x = 0 → pin.Mod (x / z.main.n) by intro x; trop only) _ ?_
  have ff : HFinite z.Spect := inferInstance
  standardize with ff hm
  let := @Fintype.ofFinite _ ff
  apply le_antisymm ((integral_icast _ _).rowPrice_le.trans ?_) (rowPrice_nonneg _)
  exact le_of_eq ((icast_zHeight ..).trans hm)


lemma sound (h : Spot ε p s) : (F.stage ε p s).Sound gS := by
  have hs := h.good
  have hl : z.main.Live s := by trop
  let : HFinite z.Spect := inferInstance
  refine
    { large := by trop
      covers := (F.venue hs).seats.covers
      box := z.main.rampX_box s
      ys := ⟨F.base_fits h, ?_⟩
      Ps := ⟨(z.main.rampX_box s).fits (by trop only), ?_⟩
      turns := fun _ _ hw hv _ => F.turn_fits hl hw hv }
  · intro M hm
    change Hears _ (F.base ε p s) ((z.helm s).seat (hpInf F.air.mix M)) (F.base ε p s)
    rw [F.base_eq h.eps]
    exact (F.hears_lamp hs h.ns (le_antisymm ((zHt_inf _ _).trans_eq hm)
      (zHt_nonneg _))).scale h.eps.2.2
  · intro M hm
    exact Hears.via (z.main.rampX_ver hl
      (z.hawser.cheap (P := hpInf F.air.mix M) (by trop only [zHt_inf F.air.mix M,hm])))

end Assembly.Cab
end OAI.NumberTheory.RankCircuits
