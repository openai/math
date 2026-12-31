module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Consulate.Shadows
import OAI.NumberTheory.Langlands.LatticeModifications.Hue

/-!
# CM Solver: the joint auction

Joint clearance from earnings fixed at the mints. The chosen portrait
is decided per-word by a conjunction of sale tests. Across an activated
tier, every participating donor is simulated at the very same deck,
so each finite offer is eligible within any fixed tolerance, by local
`Bonded`. Thus the optimum admits larger and larger required mint
prefixes as well as giving the accurate quote at our own donor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Supply KH _root_.Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {W : WireSys B.N} {Rows M : Type}

open PIT
open scoped _root_.Topology

namespace Consulate

open Auction

variable {s : Consulate S W Rows M}
  (p : s.Bank) (L : Filigree.Auction.Roll (M × Lift))

namespace Bank

omit [VelocityKit]

def schedule (X : Col → S.clock.Color) : Schedule S.clock := ⟨fun _ => false,X,0,0⟩

def quoteBid (r : Rows) (b : ℚ) (w : Sigils) : Bids (M × Lift) :=
  fun R ε =>
    rk (R.sup fun m => p.call r m b w) ≤
      ((s.floor r).rent ((schedule s.X).pigment w.forget) b + ε) *
        w.forget.unit B.gears (schedule s.X) Badge.chip w.micro

def offers (b : ℚ) (w : Sigils) : Bids (M × Lift) :=
  fun R ε => ∀ (r : Rows), s.Invite r b w.forget → p.quoteBid r b w R ε

def part (b : ℚ) (w : Sigils) : Finset (M × Lift) :=
  L.result w.serial (p.offers b w)

def portrait : B.Opals S W :=
  fun b w => if b = 0 then ⊥ else (p.part L b w).sup fun m => p.stamp m b w

variable {r : Rows} {w : Sigils} {y} {u : Terrain (s.l r) y}


lemma quoteBid_eq (h : s.Branded r w.forget.face u) (b) :
    p.quoteBid r b w = (s.floor r).bid u b (fun m => p.call r m b w) := by
  have eq : (schedule s.X).pigment w.forget = u.sched.pigment w.forget := by
    apply Finset.sum_congr rfl
    intro c hc
    have x : c.col ∈ w.forget.face := Finset.mem_image_of_mem _ hc
    have h1 : u.sched.color c.col = _ := (h.2 _ x).1
    have h2 : u.sched.side c.col = _ := (h.2 _ x).2
    rw [h1,h2]
    rfl
  let v := {u with colors := s.X, side := fun _ => false}
  have eq' : u.unit B.gears w = v.unit B.gears w :=
    Terrain.unit_congr (fun c a => (h.2 c a).1) _
  unfold quoteBid Filigree.District.bid
  rw [eq,eq']
  rfl

lemma visit_zero (r : Rows) (w) :
    (p.portrait L).visit (s.turn r) 0 w = ⊥ := by
  unfold Backdrop.Opals.visit portrait
  rw [ite_eq_left rfl]
  exact (s.turn r).app_bot

lemma visit_eq (r : Rows) {b} (hb : 0 < b) (w) :
    (p.portrait L).visit (s.turn r) b w =
      (p.part L b w).sup fun m => p.call r m b w := by
  classical
  unfold Backdrop.Opals.visit portrait
  rw [ite_eq_right (ne_of_gt hb)]
  induction (p.part L b w) using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty,Finset.sup_empty]
    exact (s.turn r).app_bot
  | insert _ _ _ ih =>
    rw [Finset.sup_insert,Finset.sup_insert,(s.turn r).app_sup,ih]
    rfl

end Bank

variable {p} {D : Daylight S}
  {H : (i : Rows) → Legend.Patch (s.l i)}

lemma Funded.prints (ready : s.Funded D H) : s.Prints := by
  intro r f ne hot
  obtain ⟨c₀,h₀⟩ := ne
  let u : Lift := ⟨3/2, by constructor <;> norm_num⟩
  let z := s.shop r f u
  let e (c) := if c ∈ f then c else c₀
  have hm c : e c ∈ f := by simp only [e]; split <;> assumption
  have col {c} (h : c ∈ f) : z.colors c = s.X c := ite_eq_left h
  refine ⟨{z with colors := z.colors ∘ e}, ⟨hot, ?_⟩, fun _ => rfl, ?_, ?_⟩
  · intro c h
    refine ⟨?_,rfl⟩
    change z.colors (e c) = _
    rw [show e c = c from ite_eq_left h,col h]
  · exact fun c => ⟨e c,hm _,(col (hm _)).symm⟩
  · intro g
    have hg := ready.fits _ _ u hot g
    have hf := ready.fits _ _ u hot f
    exact ⟨⟨hg.legal.legal,hg.legal.standard,
      fun c _ => hf.legal.chamber (e c) (hm c)⟩,
      hg.openQ,hg.dividedQ⟩

section Sale
variable (ready : s.Funded D H)
    (bond : ∀ i : Rows, Bonded (s.o i) D (H i))
    (e : Engraved p)

include ready bond e

lemma sold
    {I : Type} {U : UFrame I} {d : Deck U} {f F' : Face} {j : ℕ}
    (under : d.Under F') (sub : f ⊆ F') (cov : d.Covers f) (slots : f.slots = {j})
    {q b x A n} (h : Tier d f 3 x A n) (qp : 0 < q) (l : XP.Live f q x b) (bp : 0 < b) :
    Sold U.f (fun i => p.offers b (glyph d A i))
      (fun i => p.part L b (glyph d A i)) := by
  have op := openYear under.valid h.load qp.le l
  refine L.sold (op.serial bp) ?_
  intro R ε εp
  have := ready.finite
  apply eventually_all.mpr
  intro r
  by_cases iv : ∀ᶠ i in U.f, s.Invite r b (glyph d A i).forget
  case neg =>
    filter_upwards [Ultrafilter.eventually_not.mpr iv] with i hi
    exact fun g => (hi g).elim
  obtain ⟨u,C,cam,act,live⟩ :=
    shadow under sub cov slots h.load qp l bp ready.prints (ready.sound r) iv
  have bal := bond _ cam _ (ready.cut r) h live bp _ (e.years op bp slots cam.host.pins act) R ε εp
  filter_upwards [bal,act] with i bi ai
  rw [p.quoteBid_eq ai.2]
  exact fun _ => bi

theorem sale [Serre.Available.{0}] (ab : ∀ i, Abundant (s.o i) D (H i)) :
    s.Grant D H (p.portrait L) p.stamp where
  made b w := by
    unfold Bank.portrait
    split
    · exact ⟨∅,Finset.sup_empty.symm⟩
    · exact ⟨_,rfl⟩
  zero _ := ite_eq_left rfl
  paid r I U y d T F' f j C tint cam := by
    have qp := cam.sound.pos C
    let v : I → Ribbon (s.o r) S := fun _ => (p.portrait L).visit (s.turn r)
    let k (m) : I → Ribbon (s.o r) S := fun _ => p.call r m
    suffices full : ∀ {x b A n}, Tier d f 3 x A n → XP.Live f ((s.floor r).rate C) x b →
        0 < b → (s.floor r).Redeemed (H r) d T f j C v (s.coffer r) k b (glyph d A) by
      refine ⟨⟨fun _ => p.visit_zero L r,M,s.coffer r,k,ready.cut r,?_⟩, ?_⟩
      · intro x b A n h l bp
        have rd := full h l bp
        exact ⟨rd.enough.balanced, fun m => ⟨rd.enough.includes m,rd.wax m⟩⟩
      · intro _ _ sh u
        refine ⟨cam.morning (ready.cut _) qp (by linarith),?_⟩
        intro _ _ _ _ l bp h
        exact (full h l bp).secured sh u
    intro x b A n h l bp
    have op := openYear cam.under.valid h.load qp.le l
    have act := activated_of_host cam.host op tint
    have w := sold L ready bond e cam.under cam.sub cam.covers cam.host.slots h qp l bp
    have w' := Filigree.District.from_sale (a := s.floor r) (T := T) (b := b)
      (w := glyph d A)
      (k := fun i m => p.call r m b (glyph d A i))
      (v := fun i => (p.portrait L).visit (s.turn r) b (glyph d A i)) w
      (by
        filter_upwards [act] with i ai
        rw [← p.quoteBid_eq ai.2]
        exact fun _ _ b => b r ai.1)
      (Eventually.of_forall fun i => p.visit_eq L r bp _)
    have wax := e.years op bp cam.host.slots cam.host.pins act
    obtain ⟨lo,cap⟩ := ab _ cam _ (ready.cut r) h l bp _ wax
    exact ⟨⟨lo,w'.1,w'.2⟩, wax, cap v w'.2⟩

end Sale


end Consulate

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
