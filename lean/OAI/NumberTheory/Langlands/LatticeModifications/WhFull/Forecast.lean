module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Season
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.LooseBound
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Currency
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.LooseWidths

/-! # The weather law -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull

open _root_.CategoryTheory Emission PIT Supply
open scoped Ac

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Bonus.Port K T}

open Impeller FullTest Bursary Filter

omit [Serre.Available] in
lemma bigger (h : P.Valid) {d : ℚ} (hd : 0 ≤ d) :
    Aboard (spread P d) P.v.lamp := by
  obtain ⟨_,_,_,age⟩ := h
  have a := age.aboard
  refine ⟨⟨⟨a.stock,hd,a.trim,?_⟩,a.furnished,a.bound,a.positive⟩,a.full⟩
  intro x c z A g
  obtain ⟨Y,s,⟨f,l,t,w⟩,k⟩ := a.refills x c z A g
  exact ⟨Y,s,⟨f,l,t,w⟩,k⟩

variable {S : RollSheet P} {x y : Qty} {d : ℚ} {b : Bool}

variable (h : P.Valid)

lemma spark (a : Amber P b S) (w : S.tag.width = y) (f : Floor P.F b d x y) :
    Spark (spread P d) x (asReal y) P.bill.stamp.mark S.box := by
  subst y
  have t := a.loose.twinkle
  refine ⟨⟨t.allowed,t.terms,t.slots,t.widths,t.positive,t.mass⟩,f.white,?_,?_,
    a.loose.badge.mono (fun _ e => e.2.2),a.loose.regular.spare⟩
  · cases b with
    | false =>
      exact (a.strict rfl).term.mono fun _ l j => f.lower.trans (l j).2.1
    | true => exact loose_bound (s := station P) t f
  · intro c
    change (S.tag.width c : ℝ) ≤ ((x c + d : ℚ) : ℝ)
    exact_mod_cast f.upper c

variable [SootLaw] {H Q : Fee P}
include h

lemma cinder (f : Floor P.F b d x y)
    (g : Cinder (spread P d) x (asReal y) P.bill.stamp.mark Q) :
    Paid P b y Q := by
  intro S T a t w z l j
  have r := bigger h f.radius
  have e := SootLaw.carry (f := l.tape P.v.mask) r.toAdjusted r.full g
    (spark a w f) (spark t z f) (j.mono fun _ e => e _)
  exact e

lemma gleam (a : Amber P b S) (w : S.tag.width = y) (f : Floor P.F b d x y)
    (g : Gleam (spread P d) x (asReal y) P.bill.stamp.mark H Q) (u : Ticket P S) :
    u.wage H = u.wage Q := by
  have r := bigger h f.radius
  obtain ⟨l,j⟩ := SootLaw.glow r.toAdjusted r.full g (spark a w f) u.valid
  exact le_antisymm (u.coin h l) (u.coin h j)

lemma strict (sq : Squeeze (station P) y y H H) :
    Paid P false y H := by
  intro S T a t w z
  have f := Floor.strict (w ▸ a.loose.white : P.F.White y)
  exact cinder h f (SootLaw.earn (bigger h f.radius) sq) a t w z

public theorem forecast [LoanBank]
    (rc : ∀ {x y} {H Q : Fee P}, Renewal (station P) y H Q → P.F.White y →
      Cinder (spread P 1) x (asReal y) P.bill.stamp.mark Q)
    (rg : ∀ {y} {H Q : Fee P}, Renewal (station P) y H Q →
      Gleam (spread P 0) y (asReal y) P.bill.stamp.mark H Q) :
    Weather P where
  aboard := bigger h
  spark := spark
  cinder := cinder h
  gleam := gleam h
  strict := strict h
  exists_renewal sq := LoanBank.renew (bigger h (d := 0) le_rfl) sq
  loose {y _ _} r := by
    intro S T a t w z
    have n : P.F.White y := w ▸ a.loose.white
    obtain ⟨x,f⟩ := Floor.exists_gap n true one_pos
    exact cinder h f (rc r n) a t w z
  agrees a w r := gleam h a w (.strict (w ▸ a.loose.white)) (rg r)

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull
