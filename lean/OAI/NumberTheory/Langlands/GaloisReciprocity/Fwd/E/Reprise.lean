module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Company
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Cue
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Concert
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps

/-!
# The simultaneous concert principle

A booth turns each cue into an icon. At each slot and aperture,
it reads at a tuned access in the macro room.

Reprise: for many bin choices, any such booth yields a concert —
with *joint* dictionary panels (for all pitches), singleton calibration,
and full low dictionary comparisons to thinner panels with other
viewing pitches.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped _root_.Topology

variable {P : Seed} {I : Type} {U : UFrame I}

open Delivery ArithmeticIntersections
open scoped Ac

variable {f : Farm P U} {y : f.State}

/-- Macro auxiliary light (e.g. clipped bath). -/
abbrev Farm.Light (f : Farm P U) :=
  ∀ i, (f i).g.S.Flag (f i).hall

/-- Suitable for grading: near nominal. -/
def CloseLight (y : f.State) (d : f.Light) :=
  Tendsto (fun i => dist (d i) (y i).bath) U.f (𝓝 0)

def Visit.base (v : Visit y) (d : f.Light) : v.Movie :=
  fun i => (v.stage i).base (d i)

lemma CloseLight.located {d : f.Light} (hd : CloseLight y d) {v : Visit y}
    (hv : v.Good) {A : Type} [CompleteLattice A] [Ranked A]
    {g : GradeAccess v.Air A} {bins}
    (hg : g.Tuned U (v.base d) bins) : Located U (v.base d) v.anchor where
  around := (show Tendsto _ _ _ from hd).congr' <| by
    filter_upwards [hv] with i h
    rw [Visit.base, Visit.anchor, Stage.base, Stage.base, Screen.dist_adjoin_right,
      h.2, one_mul]
  bounded := by
    filter_upwards [hg.fit] with i h
    refine ⟨(bins i).edge (Fin.last _), (bins i).edge 0, fun t => ?_, fun t => ?_⟩
    · rw [Score.ge_constant]
      split
      · next e => simpa only [h.2] using ((v.base d i).ge_antitone e)
      · exact bot_le
    · rw [Score.ge_constant]
      split
      · exact le_top
      · next e => simpa only [h.1] using ((v.base d i).ge_antitone (le_of_not_ge e))

section

variable {R : Arith} [R.Full] {π : PrimePlaces R} {L : ℝ}

/-- Turning cues into icons on a final tape. -/
structure Booth (y : f.State) (t : ETape π L) where
  ferry : Ferry t
  icon : Cue y → Icon t

namespace Booth
variable {t : ETape π L}

def keys (z : Booth y t) : Keyboard t where
  ferry := z.ferry
  pad n r k x := z.icon (Farm.pad y n r k x)
  knob r k i c := z.icon (Farm.knob y r k i c)

structure Valid (k : f.Sky) (j : I → ℕ) (d : f.Light) (bins : I → Bins)
    (wide : L ≤ bandwidth) (z : Booth y t) : Prop where
  ferry : z.ferry.Valid P.sig.good
  icon (q) : q.Valid → (z.icon q).Valid P.sig.good z.ferry
  dry (m) (B : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Box L) (fit : B.mass < m) :
    let v := Farm.generic y j (B.relax wide)
    ∃ g : GradeAccess v.Air (Cell t m B), g.Tuned U (v.base d) bins ∧
      ∀ q : Cue y, q.Valid →
        let r := q.sound v (fun _ a => a)
        (z.icon q).dry m B = g.play r ∧ g.Ready (g.vel r)
  wet (m) (B : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Box L) (fit : B.mass < m) (w : Window) (hp : w.p ∈ P.sig.good) :
    let C := B.relax wide
    let v := Farm.wet y k j w C
    ∃ g : GradeAccess v.Air (Bay t m B w.p w.a w.b), g.Tuned U (v.base d) bins ∧
      (∀ x, g.Ready x) ∧
      ∀ q : Cue y, q.Valid → ∀ l,
        (z.icon q).wet m B w.p w.a w.b l = g.play (q.sound v (Farm.addr y k j w C l))

end Booth

end

def Show (y : f.State) (k : f.Sky) (j : I → ℕ) (d : f.Light) (bins : I → Bins) :=
  ∀ {R : Arith} [R.Full] {π : PrimePlaces R} {L : ℝ} {t : ETape π L}
    (_ : L ≤ finalBandwidth) {wide : L ≤ bandwidth} {z : Booth y t},
    z.Valid k j d bins wide → z.keys.Concert P.toPacket

class Reprise : Prop where
  many {P : Seed} {I : Type} {U : UFrame I} {f : Farm P U}
    {y : f.State} (h : Plays y) {k : f.Sky} {j} {c : Farm.Company y k j}
    (hc : c.Valid) {d : f.Light} (hd : CloseLight y d) :
    ∀ᶠ bins in Bins.many U, Show y k j d bins

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
