module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Studio.Record
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Studio.Socket

/-!
# Grill session

With one anchor passenger in a year, sing at request for all admissible
pearl pairs, using one mask session and budget.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

open Filter _root_.Topology Set PIT Custodian Supply Wall Pillar

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {s : Spire l}
  {u : EaglePath s} {Ω : Mask S}
  {K : LabelKit} {R : RateAtlas K}
  {I : Type} {M : Machine I} {lm : Lamps M} {h : Holders lm} {b : Books h.gears}
  {H : Fleet R p} {t : Terrain l y}

namespace Studio
variable [Vent]
  {σ : Summit u Ω} {k : Crown u.D}
  {P : Parade H t b} {r : PIT.Station I} {D : Deck r.U}
  {paint : Paint S r} {z : Booklet h b s.Pair}
  (st : Studio σ k P r D paint z)

structure Grill (st : Studio σ k P r D paint z) (i : I) where
  A : Badges
  x : Passenger P r D z i A
  m : σ.F.I
  G : (σ.hall m).Pic
  a : Mask S
  n : ℕ
  w : ℝ
  μ : ℝ
  weak : σ.WeakGrade m G
  late : u.fan.P ≤ n
  pos : 0 < w
  nonneg : 0 ≤ μ
  budget : σ.Budget m G (σ.one m) a μ

namespace Grill

open Summit
variable {st} {i : I} (g : Grill st i)

abbrev day := g.x.today
abbrev desk := σ.till g.m g.G

open Classical in
def act (x : s.Pair) : ℝ :=
  if u.air.holds g.n (Ω ⊓ g.a) x then 1 else 0

lemma range (x) : g.act x ∈ Icc 0 1 := by
  unfold act
  split
  · exact ⟨zero_le_one,le_rfl⟩
  exact ⟨le_rfl,zero_le_one⟩

include g in
lemma card : Fintype.card (S.Pegboard s.slots) = u.air.shape.duo.dim :=
  Campaign.card_pegboard (st.office g.x).views (st.office g.x).axis.seen

variable [Roofs]

structure Pairing (B : Badges) (fee : s.Pair → ℝ) (t : ℝ) where
  y : Passenger P r D z i B
  j : ℝ
  d : (σ.hall g.m).Fees
  f : σ.O.Fee
  high : σ.Pearl g.m g.n j d f
  pay : σ.Covers g.m g.G (paint (r.here B.width,j)) d t
  pos : 0 < t
  range : (reg D z i B).crate.Room fee
  room : (reg D z i B).crate.Room (fee + g.w • g.act)
  match_fee : fee + g.w • g.act = σ.ticket g.n j f g.a

def cue : Cue s.Pair where
  budget := g.μ * u.air.shape.duo.dim.factorial
  plays B fee t := Nonempty (g.Pairing B fee t)
  hits _ _ _ := False

lemma sound : g.cue.Sound (g.x.bus.ok s.slots) where
  budget_nonneg := mul_nonneg g.nonneg (Nat.cast_nonneg _)
  hit := False.elim
  ok_of := fun ⟨p⟩ => p.y.listed
  nonneg := fun ⟨p⟩ => p.range.1
  bounded := fun ⟨p⟩ =>
    let ⟨_,c,_,h⟩ := p.range
    ⟨c, by rintro _ ⟨_,rfl⟩; apply h⟩
  pos := fun ⟨p⟩ => p.pos

end Grill
end Studio
end OAI.NumberTheory.Langlands.LatticeModifications.Worth
