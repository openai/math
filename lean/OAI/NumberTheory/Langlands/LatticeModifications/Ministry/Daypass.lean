module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Treasury
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Station.WordRadius
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Modulus

/-!
# Day passes

For issuances on struck words with markers in the starting
batch zero, admit all batches, even though regular ordinary
tests are restricted by the batch gate. Just run the economics
at batch gate zero: primary vetting data and economics are
invariant under this knob.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian
open scoped Ac _root_.Topology

section
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}
  {r : PIT.Station I}

abbrev openDay (r : PIT.Station I) : PIT.Station I := { r with batch := 0 }

namespace Daypass

lemma gates (g : Gates r) : Gates (openDay r) :=
  { g with }

lemma aboard (g : Gates r) (a : Aboard r L) : Aboard (openDay r) L :=
  ⟨{ (gates g).adjusted a.stock with
      furnished := a.furnished
      bound := a.bound
      positive := a.positive }, a.full⟩

lemma marked (a : Aboard r L) : (openDay r).wild.MarkBounded M := by
  -- as markBounded_of_bright
  intro x
  obtain ⟨_,v⟩ := a.positive
  obtain ⟨R,hR⟩ := (openDay r).wild.words x
  obtain ⟨C,_,hC⟩ := v.rank_bound R
  refine ⟨C, fun A m z => ?_⟩
  filter_upwards [hC, hR A m z.toMark] with i hi hz
  exact (div_le_iff₀ ((r.s i).unit_pos _)).mpr (hi _ _ hz)

variable {D : Deck r.U} {c : I → Vacuum.RateCard} {b : Books h.gears}
variable {X Y Z : Type*} {W : ℝ}

lemma printing (a : Printing r D c b) : Printing (openDay r) D c b :=
  { a with }

lemma imprint {z : Booklet h b X} (a : z.Imprint r D c W) :
    z.Imprint (openDay r) D c W :=
  { a with }

lemma print {v : Almanac h b X Y Z} (a : v.Print r D c) : v.Print (openDay r) D c :=
  ⟨printing a.press, { a.slots with }, imprint a.west, imprint a.east,
    imprint a.joint, a.square⟩

variable {σ : Type} {O : Pillar.Orchard σ}

abbrev period (q : Custodian.Period r h O) : Custodian.Period (openDay r) h O := { q with }

lemma good {q : Custodian.Period r h O} (g : q.Good) : (period q).Good :=
  ⟨g.sound, g.debit, g.free, g.sleeve, printing g.printing,
    imprint g.imprint, g.extensive, g.trusted⟩

end Daypass
end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}
variable {r : PIT.Station I}
namespace Floor
variable {Q : Floor r h e}

abbrev opened (Q : Floor r h e) : Floor (openDay r) h e := { Q with }

lemma Basic.opened (a : Q.Basic) : Q.opened.Basic where
  eagle := a.eagle
  printing := Daypass.printing a.printing
  imprint := Daypass.imprint a.imprint
  good d := Daypass.good (a.good d)
  deep := a.deep

lemma Operating.opened (a : Q.Operating) : Q.opened.Operating where
  basic := a.basic.opened
  scaled := { a.scaled with }
  slots := a.slots
  covers := a.covers
  gates := Daypass.gates a.gates
  stock Z := ⟨Daypass.aboard a.gates (a.stock Z).aboard,(a.stock Z).split⟩
  wingAboard d := Daypass.aboard (a.gates.wing_gates d) (a.wingAboard d)
  coupled d := by
    have p := a.coupled d
    exact ⟨p.valid, p.deep, p.sal, (Daypass.gates a.gates).slotted,
      { p.split with }, p.opens,
      Daypass.marked (a.wingAboard d), Daypass.marked (a.wingAboard (!d))⟩

variable {paint : Worth.Paint S r} {offers : e.O.Sale → Prop}
  {allows : Province l → Prop}

lemma Vetted.opened (a : Q.Vetted allows) : Q.opened.Vetted allows where
  operating := a.operating.opened
  paid := ⟨a.paid.toBasic.opened, a.paid.slots,
    fun d => Daypass.print (a.paid.print d), a.paid.same, a.paid.mixed⟩
  bonus := ⟨fun d => Daypass.print (a.bonus.print d), a.bonus.same,
    a.bonus.mixed, a.bonus.labels⟩
  warehouses d P hp := by
    obtain ⟨z,w⟩ := a.warehouses d P hp
    exact ⟨z, w.honest, w.inside, Daypass.good w.good, w.labels⟩

lemma economy_opened (a : Q.Economy paint offers allows) :
    Q.opened.Economy paint offers allows where
  cone := { a.cone with }
  ceiling := a.ceiling
  bite := a.bite
  detector hj f hf side g hg := (a.detector hj f hf side g hg).mono fun _ v z => by
    obtain ⟨τ,ok,x,y⟩ := v z
    exact ⟨τ, ok, { x with }, { y with }⟩
  bound := a.bound
  picker := a.picker

lemma Receives.opened [Serre.Available.{0}] [TreasuryKit]
    (a : Q.Receives paint offers allows) : Q.opened.Receives paint offers allows :=
  TreasuryKit.receives a.vetted.opened (economy_opened a.economy)

variable {R : Peak.Turret} {f : Frame Ω R} {k : R.Pick} {u : e.O.Sale}

lemma Permits.opened (v : Q.Permits paint f k u) : Q.opened.Permits paint f k u :=
  { v with }

end Floor

namespace Daypass

variable {σ τ : Type} {O : Pillar.Orchard σ} {P : Pillar.Orchard τ}
variable {H : Type} [AddCommGroup H]

open Pillar

abbrev year (a : Annual r L O H) : Annual (openDay r) L O H := { a with }

variable {a : Annual r L O H} {Y : I → Tokens} {x : Button M Y} {j : H}

omit [Field F] [NumberField F] in
lemma post {A m} (z : a.Post j A m) : (year a).Post j A m := by
  obtain ⟨x,t⟩ := z.mark
  refine ⟨z.ok,x,⟨t.white,?_,t.allowed,t.marked,?_,t.trim⟩,t.plain⟩
  · exact { t.width with }
  · exact .of_forall fun _ _ => Nat.zero_le _

omit [Field F] [NumberField F] in
lemma earns {b} (v : (year a).Earns x j b) : a.Earns x j b where
  rank := v.rank
  clears _ _ _ _ z t r := by
    have h := v.clears _ _ _ _ (post z) (post t) ⟨{ r.1 with },r.2⟩
    exact { h with }

omit [Field F] [NumberField F] in
lemma voucher {R : P.Road O} {δ b} (v : (year a).Voucher x R j δ b) :
    a.Voucher x R j δ b where
  earns := earns v.earns
  raises c hc l := (v.raises c hc l).imp fun _ h => ⟨h.1, earns h.2⟩

end Daypass
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
