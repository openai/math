module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Stage
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Relabel
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.BobbinSpecs
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.BobbinUse
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.ReadAlong
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.StoryProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Cord.Thrifty.Thrift

/-!
# Unary lot: billing at current
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open PIT Ministry Worth Custodian Supply Filter

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L} {r : PIT.Station I}
  {Q : Floor r h e}

variable {d : Bool} {F : Filament I}

/-- Book of one wing. -/
abbrev stall (Q : Floor r h e) (d : Bool) : Atlas (wing r s d) h :=
  (table Q).restrict {s.slot d}

/-- Floor pigment of a filament. -/
abbrev hue (Q : Floor r h e) (d : Bool) (x : Qty) :=
  Q.color d ((wing r s d).here x)

/-- Year-shown panel. -/
abbrev bill (Q : Floor r h e) (d : Bool) (F : Filament I)
    (a : e.P.O.Fee) : ((table Q).wire F).Cut :=
  ((Q.unary d).panel a).on F.a

abbrev ask (Q : Floor r h e) (d : Bool) (F : Filament I) :=
  (table Q).fee (Q.raw d) F

lemma hue_width {H : Qty} {u} {x : ℚ}
    (p : hue Q d H = u) (hx : F.x = x • H) :
    hue Q d F.x = (x : ℝ) • u := by
  rw [hx,← p]
  unfold hue
  rw [map_smul, ← Rat.cast_smul_eq_qsmul ℝ, map_smul]

namespace Current
variable {allows : Province l → Prop} (k : Current Q allows)

include k

lemma valid (d) : (stall Q d).Valid :=
  k.standing.valid.restrict _

variable [PrintingKit] (f : F.Red (Ministry.wing r s d))

omit [PrintingKit] in
lemma raw :
    (stall Q d).Imprint (Q.raw d) :=
  (k.bonus.print d).west

include f

lemma billed :
    (stall Q d).Readable (Q.uni d) ((table Q).bob F) ((Ministry.wing r s d).here F.x) :=
  (k.valid d).bob (k.paid.good d).imprint f

lemma quoted :
    (stall Q d).Readable (Q.raw d) ((table Q).bob F) ((Ministry.wing r s d).here F.x) :=
  (k.valid d).bob k.raw f

lemma plain : PlainPage (wing r s d) F.a :=
  (k.valid d).plain f

private lemma attained :
    (wing r s d).Attained (fun i => (F.a i).width) ((wing r s d).here F.x) :=
  ⟨(k.plain f).supports, f.here⟩

lemma steady : Period.Steady (wing r s d) F.a :=
  ⟨k.plain f, (k.attained f).temper_eq.symm ▸ k.attained f⟩

lemma color :
    (Q.unary d).z F.a = hue Q d F.x :=
  congrArg _ (k.attained f).temper_eq

lemma weighs : ((table Q).wire F).Weighs (e.P.O.gross (hue Q d F.x)) := by
  apply (k.billed f).weighs (g := fun i => e.P.O.gross ((Q.unary d).pigment (F.a i).pay))
  · obtain ⟨_,p⟩ := (k.paid.good d).trusted
    filter_upwards [p,(k.billed f).page] with _ p a
    exact (p.promising a).fiscal
  · exact (k.paid.good d).sound.gross_continuous.continuousAt.tendsto.comp <|
      (Q.color d).continuous_on_pi.continuousAt.tendsto.comp (k.billed f).width

variable {a : e.P.O.Fee}

set_option backward.isDefEq.respectTransparency.types false in
lemma pay_bill [PeriodKit] (ha : e.P.O.Live (hue Q d F.x) a) :
    ((table Q).wire F).loss ⊤ (bill Q d F a) =
      (table Q).d.bill (e.P.O.pay (hue Q d F.x) a) := by
  rw [← k.color f] at *
  refine ((k.billed f).loss_coin _ _).trans ?_
  exact (Bud.lot_eq_bill _).mpr <|
    (PeriodKit.sound (k.paid.good d)).cost (k.steady f) ha

lemma charges (ha : e.P.O.Valid a) :
    ((table Q).bob F).Charges (Q.raw d) Q.D.epoch (here s e.P a) (bill Q d F a) := by
  apply k.bonus.charges k.paid (k.plain f)
  have j := (k.billed f).pay id (small_valid k.paid.eagle.province ha)
  erw [straight_pay] at j
  exact j

lemma close (ha : e.P.O.Valid a) :
    ((table Q).wire F).Close ((ask Q d F).pay (here s e.P a)) (bill Q d F a) :=
  let j := k.quoted f
  j.close (j.pay id (k.charges f ha).small) (k.charges f ha)

lemma thrifty : ((table Q).wire F).Thrifty :=
  .of_weighs k.instruments.ready (k.weighs f)

set_option backward.isDefEq.respectTransparency.types false in
lemma pay [PeriodKit] (ha : e.P.O.Live (hue Q d F.x) a) :
    ((table Q).wire F).loss ⊤ ((ask Q d F).pay (here s e.P a)) =
      (table Q).d.bill (e.P.O.pay (hue Q d F.x) a) :=
  let g := k.thrifty f
  (g.congr (g.refl _) (k.close f ha.valid)).trans (k.pay_bill f ha)

lemma root [PeriodKit] {v : Vista e} {x : ℚ} (hx : 0 < x)
    (p : hue Q d F.x = (x : ℝ) • v.u) :
    (ask Q d F).Root v.g x where
  toGood := (k.quoted f).good id
  pos := Rat.cast_pos.mpr hx
  weighs := by rw [v.gross k.paid.eagle, ← p]; exact k.weighs f
  price _ t := by
    obtain ⟨a,h,rfl,rfl⟩ := t
    rw [← p] at h ⊢
    exact k.pay f h

end Current
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
