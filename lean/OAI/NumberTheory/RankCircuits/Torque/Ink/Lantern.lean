/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ink.Stock
public import OAI.NumberTheory.RankCircuits.Assembly.Maps

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
set_option synthInstance.maxSize 4096


open VF Square Igneous Freeze ScaleSeq Pas Assembly
open scoped Square.CastFees

variable {z : Archive} {s : Slot}

variable [PlaceAPI]


namespace Ink

variable (F : Cab z) (r : Ready s) {p : HParam} (hp : NS p)


include r
omit [PlaceAPI] in
lemma Test.rep {b f} (t : Test z s b f) :
    ∃ (p : HPrime) (i : ℕˢ), pin.Mod (z.main.fare p i) ∧
      (b = true → z.main.fare p i ≤ s.mu) ∧
      f = z.main.ver s (z.main.powMat p i) := by
  rcases t with e | e
  · refine ⟨z.main.q, 0, ?_⟩
    rw [show ((0 : ℕˢ) : ℤˢ) = 0 by standardize; simp, z.main.powMat_zero, z.main.ver_one (by trop)]
    exact ⟨by trop,fun _ => by trop,e⟩
  · exact e


lemma Ready.vol (z : Archive) : (z.fixture.bank s).vol ≺ flood z s := by
  xrtrop only [r,
    z.fixture.vol_lower (s := s) (by trop),
    z.fixture.vol_upper (s := s) (by trop)]

omit [PlaceAPI] in
set_option maxHeartbeats 600000 in
private lemma dryCanon (z : Archive) :
    (z.main.slot s (2*s.mu) .canon).vol ≺ flood z s := by
  have h : z.main.Live s := by trop
  have sn : s.mu * s.nu ≤ z.main.tax s := by trop [z.main.tax_covers s]
  rtrop +ring only [r, sn, z.main.intercept_lower h,z.main.intercept_upper h,
    z.main.slot_vol_canon (x := 2*s.mu) h (by trop)]


private lemma rebank (X : (z.main.X s).Flag)
    (hx : (z.main.slot s (2*s.mu) .canon).Calm (flood z s) X) :
    (z.fixture.bank s).Calm (flood z s) X := by
  rw [←Iso.move_refl X]
  refine hx.move _ (r.vol z) ?_
  as_aux_lemma =>
    have h : z.main.Live s := by trop
    have b := ((z.main.slot_shrink h 0 z.main.worn_canon z.fixture.worn_base
      (z.fixture.under_base s)).bill.comp
      (z.main.slot_price_width h (x := 2*s.mu) (by trop) (by trop) z.main.worn_canon)).2
    rw [Hom.comp_id] at b
    change ((z.main.slot s (2*s.mu) .canon).pole (z.fixture.bank s) (Hom.id _)) ≺ _
    have n := (z.main.slot s (2*s.mu) .canon).pole_nonneg (z.fixture.bank s) (Hom.id _)
    change (_ : ℝˢ) ≤ₐ[z.main.u.v] _ at b
    rtrop only [n, r, b, z.main.tax_covers s]

/-- Evaluated twice-width K at the bank. -/
theorem calm_eval (hp : NS p) (X : (z.main.X s).Flag)
    (box : X.box amplitude)
    (hi : ∀ t, X.cut t =
      (z.main.ev s (2*s.mu)).image (((F.ret p).K (2*s.mu)).cut t)) :
    (z.fixture.bank s).Calm (flood z s) X := by

  apply rebank r
  have ar := z.main.slot_arrow_ev (s := s) (by trop)
    (x := 2*s.mu) (y := 2*s.mu) (by trop) (by trop) (by trop)
  refine ar.calm (z.main.sec_vol _) (fun _ => z.main.sec_upper _)
    (by rtrop) (by rtrop) (dryCanon r z) ?_
    (((F.dawn_ret hp).boxK _).fits (by trop))
    (box.fits (by trop)) hi
  as_aux_lemma =>
    have hp' : NS (p.dome z.E) := HParam.ns_dome _ hp
    have c := F.charge hp' (HParam.diagonal _ _) (x := 2*s.mu) (by trop)
    unfold sectionCost at c
    change -((z.main.sec (2*s.mu)).dg ((F.ret p).K (2*s.mu))) / _ ≤ₐ[_] _ at c
    rtrop only [r, c, charge_rate hp']
