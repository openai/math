module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Raw
public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Cinder
public import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Loan

/-!
# Renewal weather

Interface. Annual basis and desk bridge. A renewal of an ordinary (squeezed)
fee works for loose positive tests too; on the overlap -- positive sheets
with approach *from above* -- Ticket wages are literally unchanged. No
requirement that the same renewal be used for all nominal widths.

Lower-level tools: sparks with erosion, Cinder and Gleam criteria.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull

open _root_.CategoryTheory Emission PIT Supply

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Bonus.Port K T)

open Impeller Bursary

abbrev spread (d : ℚ) := {station P with pad := d}

abbrev asReal (y : Qty) : Col → ℝ := fun c => (y c : ℝ)

/-- Testing from a (strictly, at positive coordinates for loose) lower width. -/
structure Floor (F : Face) (b : Bool) (d : ℚ) (x y : Qty) : Prop where
  radius : 0 ≤ d
  white : F.White x
  lower : x ≤ y
  upper (c) : y c ≤ x c + d
  gap : b = true → ∀ c, 0 < y c → x c < y c

omit [Serre.Available] in
lemma Floor.strict {F : Face} {y : Qty} (h : F.White y) : Floor F false 0 y y :=
  ⟨le_rfl,h,le_rfl,fun _ => (add_zero _).ge, by simp⟩

omit [Serre.Available] in
lemma Floor.exists_gap {F : Face} {y : Qty} (h : F.White y)
    (b : Bool) {d : ℚ} (hd : 0 < d) : ∃ x, Floor F b d x y := by
  let x : Qty := fun c => max (y c / 2) (y c - d)
  have nn (c) : 0 ≤ y c := h.nonneg c
  have lo (c) : y c / 2 ≤ x c := le_max_left _ _
  have hi (c) : x c ≤ y c :=
    max_le (by linarith [nn c]) (by linarith)
  refine ⟨x, hd.le, ⟨?_, ?_, ?_⟩, hi,
    fun c => sub_le_iff_le_add.mp (le_max_right ..),
    fun _ c hc => max_lt (by linarith) (by linarith)⟩
  · intro c n
    linarith [hi c, lo c, h.supports c n]
  · intro c
    change 0 ≤ x c
    linarith [lo c, nn c]
  · intro i n
    obtain ⟨k,a⟩ := h.positive i n
    exact ⟨k, (by linarith : 0 < y (i,k) / 2).trans_le (lo _)⟩

structure Weather : Prop where
  aboard {d} (h : 0 ≤ d) : Aboard (spread P d) P.v.lamp
  spark {b S d x y} (a : Amber P b S) (w : S.tag.width = y) (f : Floor P.F b d x y) :
    Spark (spread P d) x (asReal y) P.bill.stamp.mark S.box
  cinder {b d x y Q} (f : Floor P.F b d x y) :
    Cinder (spread P d) x (asReal y) P.bill.stamp.mark Q → Paid P b y Q
  gleam {b S d x y H Q} (a : Amber P b S) (w : S.tag.width = y)
      (f : Floor P.F b d x y) (g : Gleam (spread P d) x (asReal y) P.bill.stamp.mark H Q)
      (u : Ticket P S) :
    u.wage H = u.wage Q
  strict {y H} (sq : Squeeze (station P) y y H H) :
    Paid P false y H
  exists_renewal {y} {H : Fee P} (sq : Squeeze (station P) y y H H) :
    ∃ Q, Renewal (station P) y H Q
  loose {y H Q} (r : Renewal (station P) y H Q) :
    Paid P true y Q
  agrees {S y H Q} (a : Amber P false S) (w : S.tag.width = y)
      (r : Renewal (station P) y H Q) (u : Ticket P S) :
    u.wage H = u.wage Q

class WeatherLaw : Prop where
  weather {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
      (P : Bonus.Port K T) (h : P.Valid) :
    Weather P

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull
