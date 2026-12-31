module

public import OAI.NumberTheory.Langlands.LatticeModifications.Schedule
public import OAI.NumberTheory.Langlands.LatticeModifications.AgendaDefs

/-!
# Calibration rates of inventories

In ordinary section gear, we use a ribbon twist on each sigil:
a spectator of rank equal to the inverse microscopic price. After twisting,
units use only the name of the fastest badge (per slot) given an era.
We supply this price and the common scales (estimated at scalar speed-ratio one,
and also taking account of a schedule on the station).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply

/-- The two pieces required for physical calibration (dimension here is that
of the plaque fiber including auxiliaries, for the speed boost). -/
structure Fuel where
  d : ℕ
  gears : Gears

namespace Fuel

variable (q : Fuel)

/-- Rank of a ribbon. -/
def load (i : Sigil) : ℝ := (q.gears.cost i.1.chip (zoomMicro i.2))⁻¹

lemma load_pos (i : Sigil) : 0 < q.load i := inv_pos.mpr (q.gears.cost_pos ..)

def ribbon (w : Sigils) : ℝ := ∏ i ∈ w, q.load i

lemma ribbon_pos (w : Sigils) : 0 < q.ribbon w :=
  Finset.prod_pos fun _ _ => q.load_pos _

def swift (i : Sigil) : ℝ := q.gears.boost q.d 1 i.1.chip (zoomMicro i.2)

lemma swift_pos (i : Sigil) : 0 < q.swift i := q.gears.boost_pos _ _ _ zero_lt_one


/-- The proxy scale; sufficient for calibrating wires-for-markers. -/
def proxy (T : Tray) : Scale where
  factor t := q.swift (t.markBadge, T.badgeZoom t.markBadge)
  pos _ := q.swift_pos _

theorem proxy_countable_range :
    (Set.range (fun z : Tray × Token => (q.proxy z.1).factor z.2)).Countable :=
  (Set.countable_range q.swift).mono (by rintro _ ⟨⟨T,t⟩,rfl⟩; exact ⟨_, rfl⟩)

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}

/-- The exact scale in the given reference. -/
def scale (s : Schedule c) (T : Tray) : Scale where
  factor t := (q.proxy T).factor t * s.ratio t.markBadge
  pos _ := mul_pos ((q.proxy T).pos _) (s.ratio_pos _)

lemma factor_eq (s : Schedule c) (T : Tray) (t : Token) :
    (q.scale s T).factor t =
      q.gears.boost q.d (s.ratio t.markBadge) t.markBadge.chip (T.micro t.markBadge) := by
  let i := t.markBadge
  change q.gears.boost _ 1 i.chip (T.micro i) * _ = _
  rw [Gears.boost, Gears.boost, one_mul, mul_comm]

lemma scale_unit (s : Schedule c) (T : Tray) (m : Marker) :
    (q.scale s T).unit m = (q.proxy T).unit m * ∏ t ∈ m.word, s.ratio t.markBadge :=
  Finset.prod_mul_distrib


lemma ribbon_withZoom (A : Badges) (z : Badge → ℕ) :
    q.ribbon (A.withZoom z) = (∏ b ∈ A, q.gears.cost b.chip (zoomMicro (z b)))⁻¹ := by
  unfold ribbon Badges.withZoom load
  rw [Finset.prod_image (by intro a _ b _ e; exact (Prod.mk.inj e).1), Finset.prod_inv_distrib]

lemma twist_one (s : Schedule c) (A : Badges) (z : Badge → ℕ) (b) (hb : b ∈ A)
    (h : ∀ a ∈ A, a ≠ b →
      a.chip.speed (zoomMicro (z a)) < b.chip.speed (zoomMicro (z b))) :
    q.ribbon (A.withZoom z) *
        q.gears.unit q.d A s.ratio Badge.chip (fun b => zoomMicro (z b)) =
      q.gears.boost q.d (s.ratio b) b.chip (zoomMicro (z b)) := by
  rw [ribbon_withZoom, Gears.unit_eq _ _ _ _ _ hb h]
  exact inv_mul_eq_iff_eq_mul₀
    (Finset.prod_pos fun a _ => q.gears.cost_pos a.chip (zoomMicro (z a))).ne' |>.mpr
      (mul_comm _ _)

end Fuel
end OAI.NumberTheory.Langlands.LatticeModifications
