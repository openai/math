module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Stereoscope.Solder
public import OAI.NumberTheory.Langlands.LatticeModifications.FeedLamp
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Bifocal
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Iris.Inspect

/-! # Iris with a solder -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac

open CategoryTheory.Functor

-- Composite frame projections.
set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {c z : Seal.Mode} {Y : Mint (bare x U F m).studio.heart}
  {σ : Type} [Fintype σ] {d : σ → ℕ}

variable (k : Stereoscope t U F a m d) (v : Monocle t U F a m)
  (S : (bare x U F m).studio.Sightline F.cone c Y)
  (S' : (t.bill U F a m).studio.Sightline (wedge F a).cone z (v.mint Y))
  {F₀ : (x.venue U c F m).C ⟶ (tab t U F a m z).C}
  (V : Voucher F₀)

namespace Stereoscope


variable [CanvasLaw] [PackLaw] [Test.RFLaw]
  {r : ℝ} (y : Y.Good r) (bill : Billed F₀)
  {n n' : ℕ}
  (valid : (bare x U F m).studio.Valid F.cone n)
  (valid' : (t.bill U F a m).studio.Valid (wedge F a).cone n')
  (lic : (t.venue U F a m z).License F.cone (railPath F))
  (high : (bare x U F m).studio.High k.cal.pencil)
  (weld : Solder Y k v)

include y bill valid valid' lic high weld

theorem focuses {τ : Type} [Fintype τ] {d' : τ → ℕ}
    {a₀ : Stencil τ F} {b₀ : Stencil τ (Option F)}
    (P : (t.bill U F a m).test.Pencil d' b₀)
    (route : ∀ w, b₀.route w = railPath F (a₀.route w))
    (soft : ∃ w, a₀.Soft F.cone w) :
    ∃ j : Light (tab t U F a m z).C (silver Y.metal) d',
      Light.Shines j F.cone a₀ (tab t U F a m z).P.price r ∧
      ∀ u i, P.f.obj u = k.point' i →
        Nonempty (Iris k v S S' V i (Light.trace j u)) := by
  have tiny := valid'.softly z (v.good y) P
  have whole := valid'.softly z (v.good y) k.cal'.pencil
  have gm := (v.good y).metal
  have gl := (whole.defer lic k.route gm).shines lic.staffed.bench
  have all := iris_of_light k v S S' V valid.ready gm (high.positive _) weld
    (whole.delay lic k.route gm k.covers)
    (valid.shines c y k.cal.pencil) (gl.comp bill.shows)
  refine ⟨_,(tiny.defer lic route gm).shines lic.staffed.bench, fun u i eq =>
    (all i).some.shift ?_⟩
  have hw := soft.choose_spec
  exact (bifocal _ lic.stock.inPrint.valid
    ((tiny.marquee lic route gm hw).spin lic.stock.inPrint)
    ((whole.arrayed lic k.route gm).spin lic.stock.inPrint k.covers) eq).some

end Stereoscope
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
