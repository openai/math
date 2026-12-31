module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Referee.Coverage
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Referee.Anchor
import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Cinder
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Select
import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Bridge
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.LooseBound

/-!
# Issuing wage coverage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Referee

open scoped Ac

open PIT FullTest Supply Filter

set_option autoImplicit false

variable {I : Type} {M : Machine I}

open Bursary Impeller FairCut EyeYear

variable {b : Bool} {F : Face} {y : Qty}

private lemma find_floor (b) (w : F.White y) :
    ∃ d x, Floor F b d x y ∧ (b = false → d = 0 ∧ x = y) := by
  cases b
  · exact ⟨_,_,.strict w,fun _ => ⟨rfl,rfl⟩⟩
  · obtain ⟨x,f⟩ := Floor.exists_gap w true (d := 1) zero_lt_one
    exact ⟨_,_,f,by simp⟩

private lemma twinkle_pad {s : Station I} {m : I → Marker}
    {y : Col → ℝ} {a : Batch M.N} (h : Twinkle s y m a) (d) :
    Twinkle {s with pad := d} y m a := { h with }

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {T : Theme I}
  {P : Bonus.Port K T} {S : RollSheet P} {u : Ticket P S}

private lemma amber_warm [WeatherLaw]
    (valid : P.Valid) (a : Amber P b S) (wy : S.tag.width = y) :
    Warm (station P) b y (mark P) S.box := by
  subst y
  obtain ⟨d,x,f,st⟩ := find_floor b a.loose.white
  have sp := (WeatherLaw.weather P valid).spark a rfl f
  refine ⟨twinkle_pad sp.toTwinkle 0,a.loose.white,sp.gate,sp.spare,?_⟩
  intro e
  simpa only [← (st e).2] using sp.le

private abbrev here (P : Bonus.Port K T) (F : Face) : Bonus.Port K T :=
  {P with F}

variable {Q A : Fee P} {w : Sb u.vault} {d : ℚ} {x : Qty}

private lemma floor_spark (f : Floor F b d x y)
    {a : Batch P.M.N} (h : Warm (atFace P F) b y (mark P) a) :
    Spark (atPad P F d) x (asReal y) (mark P) a := by
  refine ⟨twinkle_pad h.toTwinkle d,f.white,?_,fun c => Rat.cast_le.mpr (f.upper c),
    h.gate,h.spare⟩
  cases b
  · exact (h.strict rfl).mono fun i k j => f.lower.trans (k j)
  · exact loose_bound (twinkle_pad h.toTwinkle d) f

private lemma get_hearing [WeatherLaw] [FairLaw] [BrillLaw]
    (u : Ticket P S)
    (valid : Valid P F) (heat : Warm (atFace P F) b y (mark P) S.box)
    (sq : Squeeze (atFace P F) y y A A) (coupon : Coupon (atFace P F) b y A Q) :
    ∃ d x, Hearing u F b y Q d x := by
  obtain ⟨d,x,f,st⟩ := find_floor b heat.white
  have we := WeatherLaw.weather (here P F) valid
  have aboard : Aboard (atFace P F) P.v.lamp := we.aboard (d := 0) le_rfl
  have pad : Aboard (atPad P F d) P.v.lamp := we.aboard f.radius
  have bal : ∀ i, (P.v.lamp i).Balanced := by
    obtain ⟨_,_,_,age⟩ := valid
    exact age.lamp
  refine ⟨d,x,st,f,pad,bal,floor_spark f,
    BrillLaw.docket pad bal (floor_spark f heat) u.valid u.ok,?_⟩
  have len : CostsLength P.v.lamp := fun i => bill_len (bal i)
  cases b
  · obtain ⟨rfl,rfl⟩ := st rfl
    have : Q = A := coupon
    subst Q
    intro _ _ g
    exact FairLaw.fair aboard len heat.white sq g
  · have r : Renewal (atFace P F) y A Q := coupon
    intro _ _ g
    exact FairLaw.fair_padded aboard len heat.white sq f.radius f.lower
      (r.gleam (r := 0)) (r.cinder heat.white) g


omit [Serre.Available] in
private lemma eligible (st : b = false → d = 0 ∧ x = y) (white : F.White y)
    {Z : I → Tokens} {m : I → Marker}
    (fleck : Fleck (atPad P F d) x (asReal y) m Z)
    (plain : ∀ᶠ i in P.U.f, (Z i).Plain) :
    Eligible (atFace P F) b y Z m := by
  refine ⟨⟨gentle_of_fleck white fleck,plain⟩,fun e => ?_⟩
  obtain ⟨rfl,rfl⟩ := st e
  exact ⟨fleck.toMark, plain⟩

private lemma reply [PageLaw] [CatalystLaw]
    (r : Hearing u F b y Q d x)
    {a : Batch P.M.N} (heat : Warm (atFace P F) b y (mark P) a) (plain : Plain P.U a)
    {R} (trial : Trial (atFace P F) (mark P) a Q R) :
    Halo.Answers F u.ok R a (u.wage Q) where
  honors _ neutral :=
    PageLaw.honors r.aboard r.balanced r.docket.spark u.valid r.fair
      (r.spark heat) plain neutral trial u.ok
  ratifies _ _ normalized :=
    CatalystLaw.ratifies r.aboard r.balanced r.docket.spark u.valid r.fair
      (r.spark heat) plain normalized trial u.ok


private lemma equal (r : Hearing u F b y Q d x) (v : Ticket P S) :
    v.wage Q = u.wage Q := by
  have le (w z : Ticket P S) : w.wage Q ≤ z.wage Q := by
    let f := (MX.id P.M S.box).tape P.v.mask
    have sends := (r.fair f r.docket.spark r.docket.spark).1 _ _ w.valid z.valid
    have small : Filter.Tendsto
        (fun i => len _ ((Q.claim w.r i).defect (Q.claim z.r i))) P.U.f (nhds 0) := by
      exact sends.congr fun i => by
        have : f.map P.v.lamp i = aid _ := P.v.map_id _ i
        dsimp only
        rw [this, Mor.aid_push]
        exact bill_len (r.balanced i) _
    have t := ENNReal.tendsto_ofReal small
    rw [ENNReal.ofReal_zero] at t
    refine ((step P).sub_le_iff ..).mpr (t.congr ?_)
    intro i
    rw [Length.eGap, Length.rk, Mor.range_seq, Sb.range_incl]
    rfl
  exact le_antisymm (le _ _) (le _ _)

section
variable [BrillLaw] [WeatherLaw] [FairLaw] [PageLaw] [CatalystLaw]

private lemma activate (valid : Valid P F) (heat : Warm (atFace P F) b y (mark P) S.box)
    (sq : Squeeze (atFace P F) y y A A) (coupon : Coupon (atFace P F) b y A Q)
    (price : u.wage Q = w) :
    Audience u F b y Q w := by
  obtain ⟨d,x,r⟩ := get_hearing u valid heat sq coupon
  subst w
  refine ⟨heat,equal r,⟨d,x,r⟩,?_,?_,?_,fun h p => reply r h p⟩
  · intro z k
    have pm := (r.docket.branch k).ordinary
    have fl := r.docket.ordinary k
    exact eligible r.atStrict heat.white
      ⟨pm.toMark,fl.spare,fl.limit⟩ pm.plain
  · intro a h p Z k
    refine eligible r.atStrict heat.white ((r.spark h).select r.aboard.toAdjusted k) ?_
    filter_upwards [k,p] with i ⟨j,e⟩ hp
    rw [← e]; exact hp j
  · intro a h p
    apply reply r h p
    intro A k
    exact even_iff.mpr rfl

omit [BrillLaw] [WeatherLaw] [FairLaw] [PageLaw] [CatalystLaw] in
private lemma compare (e : Audience u F b y Q w)
    {R : Fee P}
    (same : ∀ m Z, Eligible (atFace P F) b y Z m →
      EvenBle (atFace P F) P.v.lamp m
        (fun i => Q.cut i (Z i)) (fun i => R.cut i (Z i))) :
    u.wage R = w := by
  obtain ⟨_,_,r⟩ := e.hearing
  refine Eq.trans (Eq.symm ?_) (e.price u)
  exact r.docket.eq
    ⟨fun _ k => (same _ _ (e.receipt k)).1, fun _ k => (same _ _ (e.receipt k)).2⟩

variable [OpenWater] [LoanBank]

private lemma issue (u : Ticket P S)
    (valid : P.Valid) (a : Amber P b S) (wy : S.tag.width = y)
    (sq : Squeeze (station P) y y A A) (coupon : Coupon (station P) b y A Q) :
    Covers u b y A Q := by
  have temp := amber_warm valid a wy
  have heat : Warm (station P) true y (mark P) S.box :=
    { temp with strict := by simp }
  have direct := activate (u := u) valid temp sq coupon rfl
  have we := WeatherLaw.weather P valid
  have aboard : Aboard (station P) P.v.lamp := we.aboard (d := 0) le_rfl
  have loose {R} (r : Renewal (station P) y A R) :
      Audience u P.F true y R (u.wage Q) := by
    apply activate valid heat sq r
    cases b
    · have : Q = A := coupon
      subst Q
      exact (we.agrees a wy r u).symm
    · have c : Renewal (station P) y A Q := coupon
      have agree := c.agrees aboard (r.borrows aboard)
      exact compare direct fun _ _ p => agree _ _ p.toGentle p.plain
  refine ⟨direct,we.exists_renewal sq,loose,
    fun {F _} h => (WeatherLaw.weather (here P F) h.valid).exists_renewal h.sq,?_,?_⟩
  · intro F B R h r
    apply activate h.valid (heat.widen h.sub h.slots (atFace P F).starts) h.sq r
    obtain ⟨_,c⟩ := we.exists_renewal sq
    have ag := agrees aboard h.le h.ge c
      (renewal_narrow (d := (atFace P F).starts) r h.sub h.slots)
    exact compare (loose c) fun _ _ p => ag _ _ p.toGentle p.plain
  · intro e F B h
    subst b
    have : Q = A := coupon
    subst Q
    apply activate h.valid (temp.widen h.sub h.slots (atFace P F).starts)
      h.sq (show B = B from rfl)
    exact compare direct fun _ _ p =>
      ⟨h.le _ _ (p.strict rfl),h.ge _ _ (p.strict rfl)⟩

end

omit [Serre.Available] in
theorem solves [OpenWater] [LoanBank] [WeatherLaw] [BrillLaw]
  [FairLaw] [PageLaw] [CatalystLaw] : CoverageLaw := ⟨fun u => issue u⟩

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Referee
