module

public import OAI.NumberTheory.Langlands.LatticeModifications.Markhouse.Span.Angle
public import OAI.NumberTheory.Langlands.LatticeModifications.Markhouse.Legacy
public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Shears.Roll
import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Gusset

/-!
# Warranty on widths

Application at a stitched Year.

Use over a `Weal`, and with Year licence and epoch.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Markhouse

open PIT Supply Emission FolioSleeve

variable {I : Type} {T : Theme I} {K : Ac.{0}} [Tensor K]

/-- Sewn `Span`. Left bill **defeq** original bill, including stamp.
Right billing: new. -/
abbrev span (x : Years K T) (U : UFrame I) (m n : T.Records)
    (sew : Patchwork.Sew x m) (F : Face) : Span K T :=
  ⟨U,F,m,sew.y,n,fun i => (x i).gear (m i)⟩

abbrev policy {U : UFrame I} (p : Shears U) := tailor p.a.tempo p.lit

variable [Serre.Available.{0}]

/-- Applies on a future station, from the perspective of an earlier one.
Every native rank-one evaluation also transported, even respecting
frames at the readings on live generators. And one may license a
policy-restricted presentation at the future station.
Use along with Licence (also: Unity at policy-authorized packets).
No claim that all of those earlier native packets would respect the
policy. -/
structure Warranty (P : Span K T) (s : ℕ → ℕ) (π : (I → Tokens) → Prop) : Prop extends
    Regalia P.right s π where
  dryFit : DryFit P.right π
  angle (c) : ∃ a : P.Angle c, a.Square


lemma batchAE {U : UFrame I} (y : Years K T) {m n : T.Records} {F : Face}
    (mark : ∀ᶠ i in U.f, m.mark F i = n.mark F i)
    (pay : ∀ᶠ i in U.f,
      (m.scale i).payment (m.mark F i) = (n.scale i).payment (n.mark F i)) :
    y.StampAE U F m n := by
  filter_upwards [mark,pay] with i h k
  let issue (b : Marker) (q : ℚ) :=
    Pkt.atom (deg b.word) ((y.scenery i).stampAux q)
  exact congrArg₂ issue h k

lemma warranty [DayLaw] [Lab.BookLaw] [SealLaw] [EdenLaw] [YStampLaw] [FullTest.TreatyLaw]
    {x : Years K T} {U : UFrame I} {p : Shears U} {m n w F r vol}
    (h : p.Weal x m n w F r vol) :
    Warranty (span x U m n (p.sew x m w) F) p.dims (policy p) := by
  let sew := p.sew x m w
  let P := span x U m n sew F
  have e := touch_tailor P.right h.new.age p.tempo ⟨_,p.edge,p.lit_sibling⟩
  exact {
    patch := e.1
    armed := FullTest.TreatyLaw.easy P.right h.new.age e.2
    dryFit := DryFit.tailor _ h.tempo _
    angle := P.angle (funext fun i => (sew.gear_old i).symm) h.old.age h.new.age h.aug
      p.sub p.cofinal (batchAE sew.y h.mark h.payment)
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Markhouse
