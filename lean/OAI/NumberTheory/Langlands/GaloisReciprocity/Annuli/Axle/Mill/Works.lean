module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Axle.Split
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt.Laws
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Studio.Retail
import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Axle.Mill.Span
import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Axle.Mill.Sound

/-!
# Price estimate from split period data and marker wiring
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Langlands OAI.ArithmeticGeometry.Langlands.FF _root_.Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Axle

open Tube Pricing Studio Store
open Costume Matrix Play Index ArithmeticGeometry.Langlands.PlusSt ArithmeticGeometry.Langlands.PlusSt
open scoped Matrix.Norms.Elementwise
open Spindle Paint Disc

variable {p : ℕ} [Fact p.Prime] [Theory]
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}

theorem Mill.works [Theta][Divisors][TLaws][WittData][LExt.Theory p]
    [Laws][Digit.PeriodAPI]
    {ι : Type}[Fintype ι]{dim : ι → ℕ}
    {L : Type}[NontriviallyNormedField L][LocalFld L][IsUltrametricDist L]
    (M : Mill p I k) (flow : Flow p)
    {f : Frame p dim L} {a : ℕ} {sharp : Bool} {c : I → Shade} {beds : Gp p → Dress p I}
    (s : M.Split a sharp c) (ha : 0 < a) (r : M.Root beds)
    {q : ℝ} (pos : 0 < q) (w : Wired f c beds q) :
    Works Venue.Physical f k sharp := by
  obtain ⟨B, b, cost⟩ := s.flag_cost
  let C := packing a k + B
  let E : ℝ := Fintype.card I * (k * slack C (a + 2) k)
  let T : Tariff := ⟨k, sharp, q, pos, max E 0, le_max_right ..⟩
  have ok : Ready T c C (a + 2) :=
    ⟨by unfold C packing; positivity, by positivity, le_max_left .., w.signs⟩
  have sd := M.sound r
  have pr := Node.priced ok (s.spun (T := T) ha cost) sd.solid
  exact (Reel.supply sd pr).works flow w

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Axle
