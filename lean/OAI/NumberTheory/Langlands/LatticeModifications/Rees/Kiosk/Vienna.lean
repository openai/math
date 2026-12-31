module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Assessment
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Vow
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Tender
public import OAI.NumberTheory.Langlands.LatticeModifications.Afterimage
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Austria
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Invoice
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.TesterTheorem
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Bureau
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Hinge

/-!
Rees enrolls the receipt
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees
open Peak PIT Supply Lab Wall
open _root_.CategoryTheory DG Limits Shuttle Filter

variable {r : Roster} {S : Shape r}
  {I : Type} {B : Machine I} {x y : Pod S B} {v : Arena S B}
  {p : Duo x y v} {w : Kiosk B}

namespace Kiosk

variable {s t : w.Seed}

lemma Ready.hinged (u : w.Ready p) : Hinged w.hedge w.viewer :=
  ⟨u.hinge_guard, u.hinge_bank, u.hinge_eye⟩

lemma catch_rep (σ : w.hedge.Arrow s.grain t.grain) :
    Represents σ (catchEdge s t σ) := by
  filter_upwards [yearCatch (a := s) (b := t) σ] with i hi
  rw [hi]
  rfl

lemma Ready.onto (u : w.Ready p) (h : s.Forward t) (f : s ⟶ t) :
    ∃ σ, Represents σ f := by
  obtain ⟨σ,rfl⟩ := u.hinged.onto h f
  exact ⟨σ,catch_rep _⟩


lemma Ready.echo (u : w.Ready p) : w.Echo := ⟨u.onto⟩


variable {H : Heart} {K : Type} {A : Mint H} {b : Bourse x y H K}
  {a : v.Bids} {P : High v} {R : Crown v} {N : Mint R.heart} {z : Stamp B}

theorem start [RoofLaw] [CoinLaw] [Upper.Theorem]
    (u : w.Ready p) (f : w.Sibling (v := v) z) (c : w.Credit (x := x) (y := y) a P R)
    (n : N.Good 1) : ∃ G, Nonempty (w.Origin p a R z N G) :=
  u.birth f c u.echo n fun s =>
    Upper.Theorem.verified c.basic c.rises (Ready.verified c) (u.joint_global f a s)


open Loop Transit Train

variable [Serre.Available.{0}] {e : Rally (turf A.metal) (turf N.metal)}
  {h : ℚ} {i : Peak.Side} {l : Deck (passive x y i)}

section
variable [A.up.Faithful]

/-- Team pairing applies uniformly to all tenders. -/
def Partners (w : Kiosk B) (u : b.Valid p P R) (A : Mint H) [A.up.Faithful]
    (N : Mint R.heart) (e : Rally (turf A.metal) (turf N.metal)) :=
  ∀ {h i l} (s : w.Source A b.base ((p.C+1)*h) i l) (t : Tender p P b s)
    (G : Window h → (w.stall p h i l).Pack N.metal.C),
    (∀ j : Window h, Nonempty (w.Receipt N (crest p R j) Witness
      (((w.stall p h i l).glance _).obj (G j)))) →
    e.Team (w.stall p h i l) (t.ripe u) G

variable {T₀ T : Type} {V : UFrame T₀} {U : UFrame T}
  {F : AF R.heart.C (stage U (stage V H.C))}
  {M : Mint (hop U (hop V H))}
  {e : Rally (turf A.metal) (turf M.metal)}
  {s : w.Source A b.base ((p.C+1)*h) i l}


omit [A.up.Faithful] in
private lemma partner_glance (t : Tender p P b s) (j : Window h)
    (Y : (w.stall p h i l).trip ⥤ M.metal.C.Obj)
    (r : w.Receipt (M.pull F) (crest p R j) Witness Y)
    (k : (((b.limit p P R h j).post F).pre t.run).Honest) :
    Nonempty (k.diagram ⋙ M.up ≅ Y) := by
  refine ⟨Iso.symm (NatIso.ofComponents r.iso ?_)⟩
  intro X Z f
  exact r.square _ _ _ _ (s.witness _ _ _ _ (s.hits X Z f).choose_spec)

lemma partners_span
    (u : b.Valid p P R) (g : e.Sound) (m : e.Span V U A.up M.up)
    (k : ∀ h, Carries V U (b.fiber p P h) (fun j => (b.limit p P R h j).post F)) :
    w.Partners u A (M.pull F) e := by
  intro h i l s t G r
  exact m.team g ((k h).pre t.run) (t.honest u)
    fun j => partner_glance t j _ (r j).some _


theorem partners [BUP.Law] [PileLaw] (y : A.Good 1) (u : b.Valid p P R) :
    ∃ (N : Mint R.heart) (e : Rally (turf A.metal) (turf N.metal)),
      N.Good 1 ∧ Rails _ e ∧ w.Partners u A N e := by
  obtain ⟨T₀,T,V,U,F,_,_,f,sz,k⟩ := u.bridges
  obtain ⟨M,e,m,r,d⟩ := Transit.chain (U := V) (V := U) y
  have scale : F.Scales 1 := ⟨f,fun X => (sz X).trans (one_mul _).symm,zero_le_one⟩
  exact ⟨M.pull F, e, m.pull_one scale, r, partners_span u r.sound d k⟩

end


def Couples (c : w.Facade p z a P R) (A : Mint H) (b : Bourse x y H K) (N : Mint R.heart)
    (G : Enh (cpx w.Seed) ((v.test a).Rep N.metal.C))
    (e : Rally (turf A.metal) (turf N.metal)) :=
  ∀ {h i} {l : Deck (passive x y i)}, l.Good →
  ∀ (j : Window h) (s : w.Source A b.base ((p.C+1)*h) i l), Pays b s →
    Nonempty (Oxygen A b j s) ∧
    ∃ D, (c.atoll j).Run l w _ G D ∧
      ∀ Y : Oxygen A b j s, e.Leads (r := w.stall p h i l) Y.pack D

variable {c : w.Facade p z a P R}
    {G : Enh (cpx w.Seed) ((v.test a).Rep N.metal.C)}
    [RoofLaw] (g : ProbeHighLaw)
include g

omit [Serre.Available] in
theorem Couples.available
    (k : Couples c A b N G e) :
    w.Available p.C A b :=
  fun _h _pos _ _ d =>
    ⟨c.ready.valid g c.credit _ _ d, fun j s h => (k d j s h).1⟩

variable [RallyLaw] [Test.PushLaw]

theorem Partners.couples [A.up.Faithful] (y : A.Good 1) {u : b.Valid p P R}
    (ok : e.Sound) (k : w.Partners u A N e) (o : w.Origin p a R z N G) :
    Couples c A b N G e := by
  intro h i l d j s ps
  have t : Tender p P b s := ⟨c.cover (j.prop.1.trans_le j.prop.2) d, ps⟩
  have valid := c.ready.valid g c.credit ((p.C+1)*h) i d
  choose D recpt run using fun j : Window h => backed o c j d valid
  have reach := RallyLaw.transfer valid ok (k s t D recpt) j
  refine ⟨t.breathe u valid ?_ j reach.1, D j, run j,
    fun Y => reach.2 _ ⟨t.glimpse u j Y⟩⟩
  have q X := inStock y.metal (A.lift X)
  exact fun X Y => ok.src_pos _ _ (q X) (q Y)

theorem couples [Upper.Theorem] [CoinLaw] [BUP.Law] [PileLaw]
    (c : w.Facade p z a P R) (y : A.Good 1) (u : b.Valid p P R) :
    ∃ (N : Mint R.heart) (e : Rally (turf A.metal) (turf N.metal)), ∃ G,
      N.Good 1 ∧ Rails _ e ∧ Nonempty (w.Origin p a R z N G) ∧ Couples c A b N G e := by
  let := y.escrows_up
  obtain ⟨N,e,n,r,k⟩ := partners (w := w) y u
  obtain ⟨G,o⟩ := start c.ready c.sibling c.credit n
  exact ⟨N,e,G,n,r,o,k.couples g y r.sound o.some⟩

end Kiosk
end OAI.NumberTheory.Langlands.LatticeModifications.Rees
