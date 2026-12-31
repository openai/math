module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Matinee
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Resize
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Pawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Outlook
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.LatticeModifications.Gold.BrassLocale
import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Separate

/-! # From a unary price to generation at a bracket -/

@[expose] public section

noncomputable section
open Set

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open Clearance Mandate PIT Supply Ministry Clerk
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}
  {D : Domain S.clock} {ps : PriceSheet D} {tc : TariffCard}
  {I : Type} {M : Machine I}

variable [HaveLocale] {r : Cab M P} {q : Plot P} {x : Qty} {j : ℚ}
  {X : q.H.D.Rig} {e : (q.H.counter false X).E}

lemma salon (g : Silk P ps tc) (b : (r.floor q.e).Basic)
    (fits : q.H.D.Fits q.H.stamps) : Salon q.H ps tc r q.e where
  toSilk := g
  basic := b
  rent := rfl
  crown := rfl
  back :=
    { ord := fun _ => g.good.sane.ordinary
      fits := fits
      brass := brass_locale l }

lemma marquee (s : Salon q.H ps tc r q.e) (v : Velvet P tc x j)
    (p : Pawn q.H q.Ω X e) {d : ℚ} (hj : d ≤ j)
    (valid : q.e.P.O.Valid (levy q.H false X (d • e.val))) :
    Premiere (r.floor q.e) P.feather.paint x j (levy q.H false X (d • e.val)) := by
  obtain ⟨U,u,m,c,n,T,ap,⟨base,sp⟩,pr⟩ := p
  have sol := s.back.brass.solid_under u.coin.clopen u.coin.fixed u.small
  refine s.premier separate v ⟨base,m,c,ap,T,sp⟩ u.coin sol u.clear valid
    (Rat.cast_le.mpr hj) ?_
  have bill := levy_coupon (z := e.val) s.back.ord T pr
  intro z
  rw [levy_smul,bill]
  exact le_rfl

variable [Serre.Available.{0}] [r.wheel.U.CI]

theorem showtime (g : Silk P ps tc) (sp : Splendor (r.floor q.e) P.feather.paint)
    (fits : q.H.D.Fits q.H.stamps) (v : Velvet P tc x j)
    {b : Batch M.N} (a : Audience r.wheel x b) (p : Pawn q.H q.Ω X e)
    {d : ℚ} (hj : d ≤ j)
    (valid : q.e.P.O.Valid (levy q.H false X (d • e.val))) :
    Gleaming (par (r.floor q.e) x b)
      (row (r.floor q.e) x b false (levy q.H false X (d • e.val))) q.Ω j := by
  have s := salon g sp.basic fits
  obtain ⟨t⟩ := sp.theater a (v.broad g r s.basic.eagle s.rent)
  exact gleaming t l.geometry_OK J.Valid.co (marquee s v p hj valid)

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
