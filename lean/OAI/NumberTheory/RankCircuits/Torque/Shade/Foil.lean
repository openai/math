/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Toll.Reflect
public import OAI.NumberTheory.RankCircuits.Torque.Ink.Shot
public import OAI.NumberTheory.RankCircuits.Pas.Boiler.Hold
public import OAI.NumberTheory.RankCircuits.Pas.Boiler.Mantle

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096


namespace Ink.Shot

variable {z : Archive} {s : Slot} {p : HPrime} {m : ℕˢ} {D : Rotor z.Spect m} {t : ℝˢ}

variable (h : Shot z s p)
include h

attribute [local trop_trigger hintCast] hintCast_hnatCast

lemma hold : Hold z s p (depth z s p) := by
  have g : s.Good gS := by trop only [h.ready.1]
  refine ⟨g,h.large,?_,?_⟩
  · trop only [h.bounds.2.2,h.large]
  · have a : 1 ≼ₐ[Q 20000000] s.a := by trop only [g]
    trop only [a,h.large,h.rounds.1]

lemma land : Landing z s p .canon := h.hold.landing
lemma live : z.main.Live s := h.land.slot


abbrev deck : Deck z p (Film z s p) := h.hold.deck

local notation "proj" => z.main.vl s p (depth z s p)
local notation "snap" => lens z s p
local notation "P" => lens z s p (z.main.rampX s)

lemma link : h.land.deck.Link h.deck proj := h.land.link_vl _

lemma kill : h.deck.depth (depth z s p) = 0 := h.land.vl_depth _

lemma ramp {A : z.main.localMat p} (ha : z.main.OkLocal A) :
    (P).Via (h.deck.spin A) P := by
  have u := h.land.mode.valid
  have l := z.main.rampY_fly h.live h.has (h.land.flies ha)
  intro t
  rw [lens, Station.engrave, Hom.Surjective.cut_push,
    ← Hom.image_comp, ← h.link ha, Hom.image_comp]
  exact (proj).image_mono (l t)

lemma maps {A : zMat z.Spect} (ha : Hawser.FitsSeat z.main A)
    {U V} (m : ((z.helm s).seat A).image U ≤ V) :
    (h.deck.helm.seat A).image (h.map U) ≤ h.map V := by
  change _ ≤ (proj).image _
  change (h.deck.helm.seat A).image ((proj).image _) ≤ _
  rw [← Hom.image_comp, ← h.link.seat, Hom.image_comp]
  exact (proj).image_mono ((z.hawser.home_spec_seat h.live h.has h.land.mode.valid ha).red_maps m)

lemma add_stripe {X} (k : (z.helm s).Split X)
    {f : Paint z.Spect} (pf : Printable z.main.G f) :
    snap (X + (z.helm s).stripe f) =
      snap X + h.deck.helm.stripe f := by
  rw [h.lens_eq]
  exact (z.hawser.cold_covers h.live).map_stripe h.deck.covers _
    (fun {c} => h.maps ((z.hawser.cold_covers h.live).ok_mask c)) k pf

lemma stripe {f : Paint z.Spect} (pf : Printable z.main.G f) :
    snap ((z.helm s).stripe f) = h.deck.helm.stripe f := by
  have k : (z.helm s).Split 0 := by
    intro _ _
    simp; split <;> simp
  have t := h.add_stripe k pf
  rw [h.lens_eq] at *
  simpa using t

lemma sorted (v : D.Valid t) (r) :
    snap (D.sorted z s r) =
      (P).scale D.a v.ma + h.deck.helm.stripe (D.paint r) := by
  rw [v.sorted_eq, h.add_stripe (z.hawser.rampX_split h.live _ _) (v.ink r),
    h.lens_eq, CutMap.map_scale]

lemma ballast : (h.deck.helm.seat (Rotor.weight • 1)).Bijective := by
  have full := Rotor.ballast h.live h.has h.land.mode.valid
  apply Hom.Surjective.bijective _ le_rfl
  intro i x
  obtain ⟨y,rfl⟩ := z.main.vl_surjective _ _ _ x
  change (h.land.deck.helm.seat _).Bijective at full
  obtain ⟨u,rfl⟩ := full.2 y
  exact ⟨proj u,by rw [← Hom.comp_apply, ← h.link.seat, Hom.comp_apply]⟩

lemma seated {A B : zMat z.Spect} (e : A*B = Rotor.weight • 1) :
    (h.deck.helm.seat A).Bijective ∧ (h.deck.helm.seat B).Bijective := by
  have l := h.ballast
  rw [← e, h.deck.covers.mul trivial trivial] at l
  exact ⟨l.of_comp_outer,l.of_comp_inner⟩

def code (v : D.Valid t) (w : D.Sized) : (Film z s p).Aut :=
  ⟨_, (h.seated (v.decode_encode w)).2⟩

lemma plain (v : D.Valid t) (w : D.Sized) :
    snap (D.plain z s) = h.code v w • snap (D.sorted z s (natural _)) := by
  ext1 x
  rw [Flag.smul_eq, Iso.cut_move, lens, Station.engrave, Station.engrave,
    Hom.Surjective.cut_push, Hom.Surjective.cut_push,
    v.dyHome_plain_cut h.live h.has w h.land.mode.valid,
    ← Hom.image_comp, ← Hom.image_comp]
  exact congrArg (fun f => Hom.image f _) (h.link.seat _)

lemma gate (T : Torch z) :
    h.deck.yaw T D.k • snap (D.gate T s) = snap (D.plain z s) := by
  suffices e : snap (D.gate T s) = h.deck.yaw T (-D.k) • snap (D.plain z s) by
    rw [e,(h.deck.trio T).yaw_neg,smul_inv_smul]
  exact (Caravan.wind T (T.pivot_safe _)).engrave h.land _ _
