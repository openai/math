/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Taxi
public import OAI.NumberTheory.RankCircuits.Pas.Seam
public import OAI.NumberTheory.RankCircuits.Pas.Delta.Engrave
public import OAI.NumberTheory.RankCircuits.Pas.Linen

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Pas
set_option synthInstance.maxSize 4096

variable [PlaceAPI] {z : Archive}

namespace VF.Dawn
variable {o : Output z} (h : Dawn o) {s : Slot}

include h

lemma stableY (hs : s.Good pin) : Station.SheetStable pin (o.Y s) :=
  ⟨(h.boxY _).fits (by trop), h.stable hs⟩


lemma loftY (hs : s.Good pin) : Loft (o.Y s) where
  le := by trop
  eq := by rw [Station.volume_X _ (by trop),z.main.dim_X (by trop)]
  box := (h.boxY _).mono (by trop)


lemma seatY (hs : s.Good pin) {P} (hp : LoadsMat P) (t) :
    ((z.helm s).seat P).image ((o.Y s).cut t) ⊆ₐ[pin] (o.Y s).cut t := by
  rw [z.helm_seat]
  refine h.spectator hs _ ?_ _
  apply (show ∀ x : ℝˢ, 0 ≤ x ∧ x ≤ zHt P → pin.Mod (x / z.main.n)
    from by intro x xx; trop only [hp,xx])
  have f : HFinite z.Spect := inferInstance
  standardize with f
  exact ⟨rowPrice_nonneg _, (integral_icast _ _).rowPrice_le.trans
    (by let := @Fintype.ofFinite _ f; exact (icast_zHeight ..).le)⟩


lemma linenY (hs : s.Good pin) : Linen (z.helm s) (o.Y s) where
  toLoft := h.loftY hs
  fueled := z.cold_fueled (by trop)
  log := by unfold PackLog; rtrop only [z.spect_mod]
  seat _ hp := Bye.of_cut (h.loftY hs) _ (fun t => by
    rw [Station.volume_X _ (by trop)]
    rtrop only [hs,(h.seatY hs hp t).tiny])


end VF.Dawn

omit [PlaceAPI] in
lemma Square.Station.SheetStable.move {s : Slot} {g : Scale} {Y : (z.main.X s).Flag}
    (h : Station.SheetStable g Y) {f : (z.main.X s).Aut} (hs : z.main.Live s) (le : g ≤ z.main.d)
    (hf : Neat f) :
    Station.SheetStable g (f • Y) := by
  rw [Flag.smul_eq]
  obtain ⟨a,ma,ha⟩ := h.fits
  refine ⟨⟨a,ma,ha.move _⟩,fun t => ?_⟩
  rw [Iso.cut_move]
  exact hf.stable hs le (h.stable _)


namespace Assembly.Cab

variable (F : Cab z) {s : Slot} {p : HParam}

lemma lamp_linen (hs : s.Good pin) (hp : NS p) :
    Linen (z.helm s) (F.lamp s p) :=
  (F.dawn_ret hp).linenY hs

lemma lamp_stable (hs : s.Good pin) (hp : NS p) :
    Station.SheetStable pin (F.lamp s p) :=
  (F.dawn_ret hp).stableY hs

lemma neat_glide (s w) : Neat (F.glide s w) := Neat.swing ..

lemma move_stable (hs : s.Good pin) (w) (hp : NS p) :
    Station.SheetStable pin (F.move s w p) :=
  (F.lamp_stable hs hp).move (by trop) (by trop) (F.neat_glide s w)
