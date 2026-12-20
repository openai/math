/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ink.Waiver
public import OAI.NumberTheory.RankCircuits.Torque.Ink.Lining
public import OAI.NumberTheory.RankCircuits.Torque.Ink.Lot

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
set_option synthInstance.maxSize 4096


open VF Square Igneous Freeze ScaleSeq Pas Assembly
open scoped Square.CastFees

variable {z : Archive} {s : Slot}

namespace Ink

variable {p : HPrime}

attribute [local trop_trigger hintCast] hintCast_hnatCast


local notation "Cold" => z.main.X s
local notation "γ" => z.main.G.res pin.v
local notation "tar" => z.main.G.res (z.main.fare p (depth z s p))
local notation "heat" => lens z s p


/-- Lens tally. -/
def tare (z : Archive) (s : Slot) (H X : (z.main.X s).Flag) (p : HPrime) :=
  2 * (lens z s p X).ntr - (lens z s p X).npair (lens z s p H)

/-- Add defect of the tally. -/
def tax (z : Archive) (s : Slot) (H X Y : (z.main.X s).Flag) (p : HPrime) :=
  tare z s H (X+Y) p - tare z s H X p - tare z s H Y p

@[legal] lemma legal_tare (z : Archive) : Legal (tare z) := by unfold tare; legal
@[legal] lemma legal_tax (z : Archive) : Legal (tax z) := by unfold tax; legal

variable {X X' Y H : (z.main.X s).Flag}

lemma tare_lip (h : Shot z s p) (b : H.box 2) (X X') :
    |tare z s H X p - tare z s H X' p| ≤ 4 * (heat X).nd₁ (heat X') := by
  have e : |(heat X).npair (heat H) - (heat X').npair (heat H)| ≤
      2 * (heat X).nd₁ (heat X') := by
    rw [Flag.npair_eq, Flag.npair_eq, ←sub_div,abs_div,abs_of_pos (volumeUnit_pos _),
      Flag.nd₁_eq, ←mul_div_assoc]

    refine div_le_div_of_nonneg_right ?_ (volumeUnit_pos _).le
    have l := (h.box b).pair_lip (heat X) (heat X')
    rwa [show z.main.G.res 2 = 2 by rtrop only] at l
  unfold tare
  trop -triggers only [e,(heat X).abs_ntr_sub_le_nd₁ (heat X')]

lemma tax_lip (h : Shot z s p) (b : H.box 2) (X X' Y) :
    tax z s H X Y p ≤ tax z s H X' Y p +
      4 * ((heat X).nd₁ (heat X') + (heat (X+Y)).nd₁ (heat (X'+Y))) := by
  unfold tax
  xtrop -triggers only [tare_lip h b X X', tare_lip h b (X+Y) (X'+Y)]

variable [PlaceAPI]

namespace Lot

variable (L : Lot z s)

private lemma waive (b : H.box 2) :
    ∃ φ, (z.fixture.bank s).Waives φ ∧ ∀ X Y,
      Scale.sumOn L.k (fun p => weight z s p * tax z s H X Y p) =
        4*((X+Y).lift φ - X.lift φ - Y.lift φ) := by
  let q (p : HPrime) :=
    (z.main.vl s p (depth z s p)).comp
      (z.main.changeY s p (z.fixture.base p) .canon)
  have cuts (p) (m : p ∈ L.k) (B r) :
      (lens z s p B).cut r = (q p).image ((z.fixture.bank s).red p (B.cut r)) := by
    have h := L.shot m
    have e := z.fixture.base_big (p := p) (by trop only [h.large])

    have l := h.vault.room.live
    have v : z.main.Valid (z.fixture.base p) := by rw [e]; exact z.main.valid_canon
    unfold lens SQ.Fixture.bank q
    rw [z.main.cut_engrave _ _ h.has, z.main.slot_red l h.has 0 v, e,
      z.main.changeY_self l h.has z.main.valid_canon, Hom.comp_id]
    rfl
  obtain ⟨φ,w,u⟩ := (z.fixture.bank s).tangent_waiver
    L.k L.pays q (lens z s) cuts (fun _ m => (L.shot m).zero)
    (fun p => lens z s p H) (fun _ m => (L.shot m).box b) (lq := by unfold q; legal)
  refine ⟨φ,w,fun X Y => ?_⟩
  rw [u,u,u]
  focus_sum
  intro p
  unfold weight tax tare
  simp only [Flag.ntr_eq,Flag.npair_eq]
  have n := (volumeUnit_pos (Film z s p)).ne'
  field_simp
lemma upper_back {lo hi} (a : Back z s X lo hi) (b : H.box 2) (pay : Paid z s Y) :
    L.draw.mean (tax z s H X Y) ≤ₐ[2] 0 := by
  obtain ⟨φ,w,u⟩ := L.waive b
  have n : L.draw.mean (tax z s H hi Y) ≤ₐ[2] 0 := by
    change Scale.sumOn L.k (fun p => weight z s p * _) / Scale.sumOn L.k (weight z s) ≤ₐ[2] 0
    rw [u]
    trop -triggers only [a.calm.waived pay.cheap w,L.total]
  apply AlmostLE.trans (L.draw.mean_mono (f := tax z s H X Y) (g := tax z s H hi Y)
    (c := 0) (by legal) (by legal) _)
  · simpa using n
  intro p m
  have h := L.shot m
  have l := tax_lip h b X hi Y
  rw [Flag.nd₁_comm,Flag.nd₁_comm (lens z s p (X+Y))] at l
  trop -triggers only [l,h.lining a,h.lining (a.add pay)]


lemma upper (a : Floats z s X) (b : H.box 2) (pay : Paid z s Y) :
    L.draw.mean (tax z s H X Y) ≤ₐ[2] 0 := by
  apply L.draw.upper (by legal)
  intro e pos u v
  obtain ⟨V,_,_,back,d⟩ := a.approx (e/8) (by trop) (by trop)
  refine ⟨tax z s H V Y,by legal,L.upper_back back b pay,?_⟩
  intro p m
  have h := L.shot m
  have d' : (X+Y).nd₁ (V+Y) ≤ X.nd₁ V := by
    rw [Flag.nd₁_eq,Flag.nd₁_eq]
    exact div_le_div_of_nonneg_right (by simpa using X.d₁_add_add V Y Y)
      (volumeUnit_pos _).le
  have i := h.d₁ a.toStill back.toStill (by trop [X.nd₁_nonneg V])
  have j := h.d₁ (a.add pay).toStill (back.add pay).toStill
    (by trop [(X+Y).nd₁_nonneg (V+Y)])
  xtrop -triggers only [d,d',i,j,tax_lip h b X V Y]
