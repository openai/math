module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Wisp.Broad
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Wisp.Rule
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Roller
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Inclusion
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof

/-! # Full Roller -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Helix

open DG _root_.CategoryTheory Supply PIT Emission Bonus FullTest Pair.Illum Wisp
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

/-!
## Two testers as one family

Strict and Loose, with strict Bonus seeds.
The studio, roll and even the Lines we get through them at both Booleans
are definitionally the corresponding strict and loose ones.
-/

section Wings

variable {I : Type}

section

variable {M : Machine I} (S : FullTest.Stock M)

abbrev book (loose : Bool) : Program M S.U Idle S.F :=
  { S.book with ok := cond loose S.bookL.ok S.book.ok }

theorem uses {b : Bool} {p q} {f} (h : (book S b).Go false p q f) : f.Uses S.U S.w.region := by
  cases b with
  | false => exact (FullTest.Stock.goL_iff (S := S) |>.mp (FullTest.Stock.goL (S := S) |>.mp h)).1
  | true => exact (FullTest.Stock.goL_iff (S := S) |>.mp h).1

abbrev widen (loose : Bool) (p : S.Packet) : (book S loose).Packet :=
  ⟨p.val, by cases loose; exact p.ok; exact FullTest.Stock.okL p.ok⟩

end

section

variable {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
  (P : Bonus.Port K T) (π : (I → Tokens) → Prop) (loose : Bool)

local notation "bk" => book (stock P π) loose

abbrev lives (tag : PIT.Entry I Idle) (box) :=
  let v := P.bill.edict.head.Live tag
  cond loose (v ∧ YearNN (N := P.M.N) P.U box) v

@[implicit_reducible]
def rollB : Roll P.seed (bk).Packet P.heart.C where
  live i p := lives P loose (P.bill.plate (P.key i) p.val).tag
    (P.bill.plate (P.key i) p.val).box
  obj i p := P.bill.reader.obj (P.bill.plate (P.key i) p.val)
  map i {_ _} f := P.bill.reader.map _ _
    (((bk).rep f).wl (P.bill.context (P.key i)).sheet.box)
  stroke {i j} e p := P.bill.reader.map _ _
    (P.bill.stampMX (i := P.key i) (j := P.key j) e.shoot.mx p.val)

abbrev studioB : Studio P.F := ⟨(bk).test, P.heart, P.seed, rollB P π loose⟩

abbrev WatchB (s : ℕ → ℕ) (Y : Mint P.heart) {m} {e : P.Extension}
    (z : P.Sibling m e) :=
  Licence.Watch (S := (bk).test)
    (P.F.degrees s) Y.metal ((rollB P π loose).post Y.up) (P.A.sec m).P.price z.seeds

end

variable {U : UFrame I} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {F : Face} {c : Seal.Mode} {D₀ : Tale.Dress f U F c}
  {g : Pattern D₀}
  {s : ℕ → ℕ} (u : Supplies g s)
  {π : (I → Tokens) → Prop} (a : (stock (port g) π).Arsenal s)
  {e : (port g).Extension} (cert : e.Certified) {z : (port g).Sibling c e}
  {loose : Bool}

local notation "P" => port g
local notation "bk" => book (stock P π) loose
local notation "Y" => g.gauge.ink
local notation "R" => rollB P π loose

@[implicit_reducible]
def wing (w : WatchB P π loose s Y z) (p : (bk).Packet) : Line g where
  sheet := p.val
  rank := (bk).test.rank p
  live j := (R).live j p
  gear := (Gear.ofMap w.view).seq (.ofStrict ((bk).test.atPacket _ p))
  frame j h := w.iso j p h
  edge d h k := by
    obtain ⟨b,t,eq⟩ := u.enlarge cert z d
    rw [← eq, ← t]
    exact w.frame.naturality b p h k
  bound j h := by
    cases loose with
    | false => exact u.bounded a p j h
    | true => exact u.boundedL a p j h
  seat_live _ _ h := h

example (w : (P).Monitor s Y π z) p :
    wing (loose := false) u a cert w p = u.strict a cert w p := rfl

example (w : WhFull.LooseWatch P Y s π z) p :
    wing (loose := true) u a cert w p = u.loose a cert w p := rfl

end Wings

/-! ## The raw layer -/

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {F : Face} {c : Seal.Mode} {D₀ : Tale.Dress f U F c}
  {g : Pattern D₀} (d : Spool f U)
  {s : ℕ → ℕ} (u : Supplies g s)
  {π : (I → Tokens) → Prop} (a : (stock (port g) π).Arsenal s)
  {e : (port g).Extension} (cert : e.Certified) {z : (port g).Sibling c e}
  {loose : Bool} (w : WatchB (port g) π loose s g.gauge.ink z)

local notation "O" => D₀.O
local notation "P" => port g
local notation "Y" => g.gauge.ink
local notation "q" => D₀.prompt d g.bound g.ready
local notation "S" => stock P π
local notation "D" => studioB P π loose
local notation "T" => Studio.test D
local notation "line" => wing u a cert w

abbrev visit : Link q T := w.view

theorem to_key (g : Pattern D₀) (x : (O).fol.seeds.Obj) :
    x = (port g).key x.1 :=
  Prod.ext rfl (@Subsingleton.elim Idle _ _ _)


/-- Roller for Full. -/
@[implicit_reducible] def layer : Roller (visit d w) where
  live x p := (line p).live x.1
  wire x p h := (line p).wire x.1 h
  step x t p h _ := (line p).step x.1 h t
  rim x p := by
    rw [to_key g x]
    exact (line p).snap x.1

theorem rim_key (j p h) :
    (layer d u a cert w).rim ((P).key j) p h = (line p).snap j h := rfl

local notation "L" => layer d u a cert w

theorem high (v : (D).Valid (P).F.cone ((P).F.light s)) (x) :
    ∀ᶠ p in (T).high, (L).live x p :=
  v.tail x.1

theorem plus (x t p) (h : (L).live x p) :
    (L).live ((O).fol.plus x t) p := h

theorem ok (x p) (h : (L).live x p) :
    (Y).metal.ok (evalP q T p (peek (visit d w) ((O).fol.X _ _ x))) := by
  revert h; rw [to_key g x]; intro h
  exact Metal.ok.iso ((Y).lift ((rollB P π loose).obj x.1 p)).2 (w.iso x.1 p h)

/-- Changing packet along an arrow. -/
def castPacket {p p' : (T).Packet} (v : p ⟶ p') :
    AT (line p).Γ (line p').Γ :=
  AT.post (F := (line p).gear.ac) (G := (line p').gear.ac)
    ⟨fun _ => (((T).observe _).obj _).map v,
      fun h => (((T).observe _).map (w.view.h.map h)).naturality v |>.symm⟩
    (q).Y.H0

theorem ray_key (j) {p p' : (T).Packet} (v : p ⟶ p') (h k) :
    (L).ray ((P).key j) v h k =
      (line p).shift (line p') (castPacket d u a cert w v) j h k := rfl

theorem through (x t) {p p' : (T).Packet} (v : p ⟶ p') (h k h' k') :
    (q).c.active.wr ((L).ray x v h k) ((q).c.via t) ≫ₐ
        (q).c.F.map ((L).step x t _ k k').hom =
      (q).c.F.map ((L).step x t _ h h').hom ≫ₐ (L).ray _ v h' k' := by
  revert h k h' k'; rw [to_key g x]; intro h k h' k'
  exact Wisp.through d (line p) (line p') (castPacket d u a cert w v) x.1 h k t

/-! ## Support of rays in the test region -/

local notation "M" => Port.M P
local notation "R" => Bench.Binding.render (f.binding I) d.step
local notation "bk" => book S loose

abbrev matrix (j : (P).V) {p p' : (T).Packet} (v : p ⟶ p') :
    MX M (stamp g p.val j).box (stamp g p'.val j).box :=
  ((bk).rep v).wl _

theorem ray_fire (j) {p p' : (T).Packet} (v : p ⟶ p') (h k) :
    (L).ray ((P).key j) v h k =
      (R).showArr ((line p).fire (line p') h k (matrix j v)) := by
  apply ((L).rim _ p h).hom_isIso.cancel_left.mp
  rw [Roller.ray,IsoA.hom_inv_seq]
  exact (line p).stroke d (line p') h k _ (matrix j v)
    ((w.frame.vertex j).naturality v h k)

attribute [local instance] Rollout.tools

theorem spare {p₀ k₀} (age : D₀.y.Age U p₀ s k₀ F D₀.m)
    (x) {p p' : (T).Packet} (v : p ⟶ p') (h k) :
    (q).c.vault.holds (O).fol.baseᶜ ((L).ray x v h k) := by
  revert h k; rw [to_key g x]; intro h k
  erw [ray_fire]
  refine ((f.binding I).clear d.step).holds (r := fun _ => f.regionSeedᶜ) ?_
  filter_upwards [age.scenery.region_disjoint,uses S ((bk).go_rep v)] with i dis supp
  exact (Rollout.Tools.facts M i _).ray_support _ (((bk).rep v).val i ())
    (fun _ _ => (supp _ _ _).mono dis.le_compl_left)

theorem raw {p₀ k₀} (age : D₀.y.Age U p₀ s k₀ F D₀.m)
    (v : (D).Valid (P).F.cone ((P).F.light s)) : (L).Raw where
  high := high d u a cert w v
  ok := ok d u a cert w
  plus := plus d u a cert w
  spare := spare d u a cert w age
  through := through d u a cert w

end OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Helix
