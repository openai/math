module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Gangway

/-!
# Pricing with an earlier probe

Complement to price estimates of Scale and the retention of probe columns (AUTH [C-W]).
Here is how, concretely, the fare used in
such an estimate — at an *earlier price*, after collapse — really is that of
the restriction to the earlier probe. Any paid object. Same fare description
on earlier sections themselves. It works even for any such positive tests pulled back:
any pencil under the given stencil criteria. We don't need retention in the price proof;
it matters rather that we can recognize the occurrence of the earlier probe.

`PIT.TillLink`: has covering pencil on earlier side, matching pencil later.
In arithmetic occurrence, look for stronger correspondence — the literal horizontal
probe packets surviving from the earlier tester. Here we just need the link, specifically
its two pencils and stencil route match, for the price assertion.

This file largely just allows reaching across the till-cone/bookkeeping to this
application of `Test.Pencil.softly`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Lab DG Probe

variable {ι σ : Type} {L : Lab ι}

/-- In particular, charge estimates using the mass component of Fare are through
ordinary probe-display price mass. -/
theorem Light.Pays.probe_mass [Fintype σ] [PricingAPI]
    {M : Metal} {d : σ → ℕ} {V : Venue L} {j : Light V.C M d} {z w}
    (h : Pays V j z w 1) (m : M.Good) (X) :
    (V.P.fare z X).m = (M.tariff m d w).mass (j.obj X) :=
  congrArg Fare.m ((h.fare m X).trans (one_smul _ _)).symm

open Wall Teller PIT
variable {R : Roster} {S : Wall.Shape R}
  {I D : Type} [Finite σ] [AddCommGroup D] {N : Machine I}
  {Q : Counter S σ} {b : Berth N D Q} {n : ℕ}

section Later

variable {κ : Type} [Fintype κ] {d : κ → ℕ}

private theorem recast {K K' : Lab ι} (e : K = K') {V : Venue K} {M : Metal}
    {j : Light V.C M d} {s} (h : Light.Softly V j s 1) :
    Light.Softly
      (L := K') { C := V.C, P := ⟨V.P.price, V.P.χ⟩ } j s 1 := by
  subst K'
  exact h

/-- Full paid issue. The till with *any* coefficients `M`: applies definitionally
to `b.till` and also to the same payment over a new mint.
Thus pays the probe display whenever w is upper with a neighborhood routed into the
**closed** tube. -/
theorem Teller.Berth.On.till_softly [RoofLaw] [PricingAPI] [Test.RFLaw]
    (v : b.On n) {s} (P : b.B.test.Pencil d s) (M : Metal) {k} :
    Light.Softly (Counter.Covenant.cash Q b.B.test b.relief M.price k).home
      (P.light M) s 1 :=
  recast (K := b.B.test.cone) v.bond.accord.cone
    (P.softly M v.polished.rich (h := k))

end Later

namespace PIT.TillLink

variable {J E : Type} [AddCommGroup E] {M : Machine J} {B : Playbill M E ι}

section
variable {κ : Type} {C : Playbill N D κ} {p : Route ι κ} {f r}
  (h : TillLink B C f L p r)

/-- The case needed in particular: any interior earlier price. -/
theorem covering_price {z} (hz : z ∈ L.tube) :
    ∃ w, h.s.Soft L w ∧ h.s.route w = z := by
  obtain ⟨w, hw, rfl⟩ := h.covers hz
  exact ⟨w, Stencil.soft hw hz, rfl⟩

variable [CanvasLaw] [Test.RFLaw]

/-- Earlier probe on earlier scene sections (displaying in any good mint). -/
theorem price_earlier [CastLaw] {l} (u : B.Polished L l) (m : Seal.Mode)
    {Y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint B.reader.heart} (y : Y.Good 1) {w} (hw : h.s.Soft L w) :
    Light.Pays ((B.scene L).sec m) (B.studio.lamp L m Y h.src.calibrated.pencil)
      (h.s.route w) w 1 :=
  u.toProduction.valid.softly m y h.src.calibrated.pencil hw

end

variable [CanvasLaw] [Test.RFLaw]
  {p : Route ι Q.ι} {f r} (h : TillLink B b.B f L p r)

/-- After collapse. At the very same w, with the corresponding pencil in the
later tester, this price calculation is available on the full paid till. -/
theorem price_later (v : b.On n) (safe : p.Safe L Q.cone) (T : Metal)
    {k} {w} (hw : h.s.Soft L w) :
    Light.Pays (Counter.Covenant.cash Q b.B.test b.relief T.price k).home
      (h.tgt.calibrated.pencil.light T) (p (h.s.route w)) w 1 := by
  rw [← h.route w]
  exact v.till_softly _ T (hw.map safe h.route)

end PIT.TillLink
end OAI.NumberTheory.Langlands.LatticeModifications
