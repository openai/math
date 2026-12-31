module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Tape
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Shade

/-! # Scanner trial from tile flashes -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed

open Filter FieldSetup Pin Real
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}
    {s : Bool} {t : S.clock.Color} {m : Micro} {u : ℝ}

open scoped Classical
open Mesh ArchGrid Rates

variable {x : Chip} {L : Lathe S.clock x m} {g δ : ℝ} {n : ℕ}
  {τ : Type} {P : τ → SeedPatch q s}
  {B : Roller L P u δ}
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {D : Vox R p C} {f : Fleet R p}
variable {cost score : ℝ}
local notation "Q" => f.gears S.chassis

-- Calibration dial: ask for the mesh flash in *basic* coordinates.
-- Radius plays no role in rank calibration or price; transports here
-- use that `dial x` and `x` give the same weights (definitionally).
abbrev dial (x : Chip) : Chip := { x with radius := none }

/-- Local resources for the scanner. -/
structure Laser (f : Fleet R p) (L : Lathe S.clock x m) (q : l.Quake) (s : Bool)
    (u g : ℝ) (n : ℕ) (δ cost score : ℝ) (D : Vox R p C) where
  pass : Pass q s L.v m u g n L.t D x
  trades : D.choir.Trades D.tuner S.chassis m
  k : ℝ
  list : f.ListOK S (dial x) m m.seedTile L.o.μ k
  limit : k * (L.o.μ^2)⁻¹ ^ S.clock.totalDim = cost
  level : ℝ
  high : |score| ≤ level
  safe : level ≤ m.shoe
  det (y : q.Pair) : y.Tier n →
    (song s L.t (m := m) none y (.inr none)).Bounded level
  flash : f.Flash S (dial x) S.clock.Osc m m.seedTile δ L.o.μ L.o.a level D

abbrev Tape.scan {I : Type} (T : Tape B I) (i) := song s L.t (m := m) none (T.y i)

structure Engraved (A : Laser f L q s u g n δ cost score D) (T : Tape B (L.Lots Q)) :
    Prop where
  addr i : T.h i = sample Q (dial x) m m.seedTile L.o.μ S.chart S.chart i.2.1
  press i : L.o.Press u (B.table.focus i.1) i.2.2 (T.d i)


namespace Laser
variable (A : Laser f L q s u g n δ cost score D)

lemma card (_A : Laser f L q s u g n δ cost score D) :
    Fintype.card (L.Lots Q) ≤ cost * L.kick Q := by
  rw [← _A.limit]
  exact L.lots_card Q _A.list.card

lemma engrave (st : Stand B g n) : ∃ T : Tape B (L.Lots Q), Engraved A T := by
  choose y d mark press using fun i : B.Group × L.Lots Q =>
    Roller.etch st i.1 i.2.2 (inside S m (A.list.mem i.2.1))
  exact ⟨⟨y,_,d,mark,fun i => ⟨_,press i⟩⟩,fun _ => rfl,press⟩

end Laser

namespace Engraved

open CategoryTheory.Langlands

variable [HaveKinematics]
  {A : Laser f L q s u g n δ cost score D} {T : Tape B (L.Lots (f.gears S.chassis))}
  (h : Engraved A T) (st : Stand B g n)

include h st

lemma real (a : B.Group) :
    RealArray S (dial x) m.seedTile A.level
      (fun i => sample Q (dial x) m m.seedTile L.o.μ S.chart S.chart i.1)
      (fun i => T.scan (a,i)) := by
  refine ⟨fun i => A.list.mem _, fun i r _ => (st.clear T A.pass (a,i) none).2 r,
    fun i => A.det _ ((T.mark (a,i)).tier st),fun i j r _ => ?_⟩
  have e := (T.mark (a,i)).pair (T.mark (a,j))
  rw [h.addr,h.addr] at e
  exact st.chamber.see st.api (T.mark (a,i)).shell (T.mark (a,j)).shell e A.pass.ord none r

lemma trial [LocalCore C] (hr : D.RankLaw) (wrap : m.Wrap cost)
    (hd : m.Wrap δ) (δle : δ ≤ 1/2) :
    B.table.coupon.Trial (fun i => genRed (u * L.top) (D.leaf x (T.scan i) score))
      (m.leafTail score) ((1-δ)^2 * L.kick Q) (u * saleLeak m) := by
  have card := A.card.trans (mul_le_mul_of_nonneg_right
    (show cost ≤ m.lg by growth [L.hm,wrap]) (L.kick_pos Q).le)
  refine B.table.trial hr score (L.kick_pos Q) hd δle card T.scan fun a => ?_
  let G := st.set A.pass a.1
  obtain ⟨r⟩ := recital (A := G) L.o (fun _ => rfl) A.trades L.card
  have hf : u • B.table.focus a ∈ G.rows := Roller.focus_seats st.wg a
  have nle : (L.o.n : ℝ) ≤ m.M ^ 3 := by growth [L.hm,L.o.n_bounds]
  obtain ⟨b,bm',desk⟩ := A.flash (r.switch L.o (B.table.focus a))
    (fun _ => nle) (r.good L.o hf)
  have bm : (r.switch L.o (B.table.focus a)).Mount x b := ⟨bm'.norm,bm'.cash⟩
  have short := Recital.short hf bm
  obtain ⟨d,gain⟩ := desk A.high (B.table.sale short (A.high.trans A.safe))
    (B.table.rebate a (r.intercept L.o (B.table.focus a)))
  refine ⟨b,r.intercept L.o (B.table.focus a),⟨d.base,d.low⟩,short,
    r.intercept_le L.o hf,?_,?_⟩
  · intro j e
    have test := st.test T A.pass j
    rw [← e] at test
    exact Recital.price hf bm (h.press j) test (st.clear T A.pass j none)
  · have gain := @gain (fun i => T.scan (a,i)) (h.real st a)
      (fun i => (st.clear T A.pass (a,i) none).2)
      (fun i =>
        let p := r.fit hf (h.press (a,i)) (st.test T A.pass (a,i))
            (st.clear T A.pass (a,i) none)
        ⟨p.pos,p.neg⟩)
    intro _ he z hz hi _ ht
    rw [mul_assoc (1-δ)] at gain
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (L.kick_le Q) (by linarith)) (m.leafTail_pos score).le) hz)
      (gain he hz hi ht)

end Engraved
end OAI.NumberTheory.Langlands.LatticeModifications.Seed
