module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ParcelAPI.ParcelAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.FarAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pressure
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.BandLaw
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Session.Price
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Session.Relay
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Session.Gate
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Roads

/-!
# Finishing the integer packing argument

Assumes the independent inputs: entropy ReadingComparisonResults,
FarAPI, Pressure and Band.Theorem.
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
open scoped _root_.OAI.Analysis.Langlands

open Logic.Langlands.Pulse Real Stage

namespace Session

open Analysis.Langlands


variable [Scope] [Clock] [Scene] [Site] [Receiver] [Roster] [Packet] [CastMembers]
open Scene Site Receiver Roster Packet CastMembers

omit [Site] [Receiver] [Roster] [Packet] [CastMembers] in
private lemma mesh_cost {x y : HR}
    (bx : x ≼ₙ (glim ↑gain : HR)) (by' : y ≼ₙ (glim ↑gain : HR)) :
    Negligible (glim k) ((x+y)^2 * ink (steps⁻¹)) := by
  have g := ink_gap (steps⁻¹)
  unfold steps count gain at *
  pace [g,bx,by',rough,kb,hk]

variable {z : ∀ [Tick], Paint} {r : ∀ [Tick], Row} {a : ∀ [Tick], Tone D}

lemma Race.close (h : Race z r) (i : ∀ [Tick], Segment)
    (ht : Often (a.Tuned K F (lo r))) :
    Negligible (glim k)
      (gap (A.bare (lo r) i.succ) (A.gateEnd (lo r) i a)) := by
  have g := lo_ok r
  have cmp : Compare _ _ _ _ _ := Panel.extract (packet.pick i) (ready r) ht
    (fund_button g .low _).tame (packet.coord i) gain_word g_mod
  simp only [Score2.dilate_eq] at cmp
  have u := segment_close (s := digit (packet.coord i)) (t := roll D.W N P.m (packet.coord i))
    (d := A.bead (lo r) i) (m := A.coin (lo r) a)
    _ hk (A.string i) cmp (h.loss i)
    (fund_bead g i).tame (fund_coin g a).tame
    (mesh_cost (bead_size g i) (coin_size g a))
    (A.bare (lo r) i.castSucc)
    (hop_limited g i 0).moderate (.pure (A.away_bare (lo r) i))
  simp only [← Arena.click_eq, ← Arena.lift_eq] at u
  simp only [Arena.gateEnd,Arena.bare,march_step]
  exact u (fun j => (hop_limited g i j).moderate) _


lemma Race.end (h : Race z r) : False := by
  apply h.finish
  intro i
  have g := lo_ok r
  have w := hi_ok .main r
  have cheap (j : ∀ [Tick], stride) :=
    (fund_pass w i j).cheap world.works (w.bench _)
  have f := (sta i).full .main r
  have v := (sta i).route
  obtain ⟨left,branch,harmony,tuned⟩ := (clears i).match r r v
  refine Cross.step (h := A.h) (n := packet.len)
    f (v.out ..) (v.stop ..) plan_ready h.steam (z_limited h.steam)
    steps_mod (kb.subpower.moderate.trans short)
    (fund_start g) (fund_plain g) (A.click (lo r)) (fund_click g)
    i (pass (hi .main r) i) cheap (fun j => ?_)
    ((scan i (hi .main r)).wires (boat .main r r (station i)))
    (start_gate i f.opens) (fix_gate i f.opens)
    branch (fun o => A.lift (lo r) (packet.coord i) (left o))
    (fun o => fund_lift g i _ (left o))
    (harmony.gate v (hears i))
    (fun o => h.close i (tuned.imp fun h => h o))
  exact send_nonneg h.steam (w.bench _) (cheap j)
    (fun k => fast .main k r) (fun k => pool_test k.1 r i j)

end Session

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
open scoped _root_.OAI.Analysis.Langlands
open Parcel.Session

public theorem parcelAPI [EN.ReadingComparisonResults] [FarAPI]
    (laws : Band.Theorem) (pressure : Pressure) : ParcelAPI := by
  apply api_of_scene laws
  intro _ _ _
  obtain ⟨_⟩ := site
  obtain ⟨_⟩ := receiver
  obtain ⟨_⟩ := roster
  obtain ⟨_⟩ := buy
  obtain ⟨_⟩ := castMembers
  obtain ⟨_,_,h⟩ := race pressure
  exact h.end

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
