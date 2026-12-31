module
public import OAI.NumberTheory.Langlands.PorcelainReprise

/-!
# Parlor song
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bulk
open Filter
variable {I : Type} {U : UFrame I} {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  (m : Bulk U C) [Serre.Available.{0}]
  {X Y X' Y' : ∀ i, C i}

lemma iris_square {q : ∀ i, Sq (X i) (Y i)} {r : ∀ i, Sq (X' i) (Y' i)}
    {f : ∀ i, Mor (X i) (X' i)} {g : ∀ i, Mor (Y i) (Y' i)}
    (h : ∀ᶠ i in U.f, (q i).Square (r i) (f i) (g i)) :
    (m.iris q).Square (m.iris r) (m.thread f) (m.thread g) := by
  classical
  rw [m.thread_ae (g := fun i => if (q i).Square (r i) (f i) (g i) then f i else 0)
        (h.mono fun _ hi => (ite_eq_left hi).symm),
      m.thread_ae (g := fun i => if (q i).Square (r i) (f i) (g i) then g i else 0)
        (h.mono fun _ hi => (ite_eq_left hi).symm)]
  apply m.plan.sq_square
  intro i
  split
  · assumption
  · exact Sq.square_zero _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Bulk

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
open Filter LatticeModifications Place Supply PIT
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable {D ι : Type}
variable {a : Arena x t s U f D ι}

namespace Trail
variable (c : a.Trail)

abbrev parlor (p : Batch a.engine.N) (i : Σ _ : I, x.cabin.J) :
    (c.office.lamp i).H.C :=
  (c.foam i.1).av _ (c.ash i.1 (p i.1)).X i.2

def stoop (p : Batch a.engine.N) (i : Σ _ : I, x.cabin.J) :
    Sq (c.parlor p i) (c.office.obj (c.parrot p) i) :=
  (c.ash i.1 (p i.1)).chartA i.2

abbrev arcade (p : Batch a.engine.N) := c.cistern.obj (c.parlor p)

def arch (p : Batch a.engine.N) :
    Sq (c.arcade p) (c.nacre (c.parrot p)) :=
  c.cistern.iris (c.stoop p)

variable {p q : Batch a.engine.N}

def lintel (d : Option D) (b : Bool) (p : Batch a.engine.N) (i) :
    Sb (c.parlor p i) :=
  (c.stoop p i).pull
    (c.office.quotePacket d b i (c.parrot p i))

def stock (f : ∀ i, Sb (c.parlor p i)) (i) :
    Sb (c.loft i (p i)) :=
  (c.foam i).ship _ (c.ash i (p i)).X (fun j => f ⟨i,j⟩)

lemma stock_lintel (d) (b) (p) :
    c.furnace.shard (c.stock (c.lintel d b p)) = c.coatA d b p :=
  rfl

abbrev Roller (p q) := ∀ i, Mor (c.parlor p i) (c.parlor q i)

abbrev Act (p q : Batch a.engine.N) (i : I) :=
  ∀ j, Mor (c.parlor p ⟨i,j⟩) (c.parlor q ⟨i,j⟩)

def act (i) (f : c.Act p q i) :
    Mor (c.loft i (p i)) (c.loft i (q i)) :=
  (c.foam i).load (a.j.level i) (c.ash i (p i)).X (c.ash i (q i)).X f

def drum (f : c.Roller p q) : Mor (c.kiln p) (c.kiln q) :=
  c.roll fun i => c.act i fun j => f ⟨i,j⟩

abbrev glide (f : c.Roller p q) : Mor (c.arcade p) (c.arcade q) :=
  c.cistern.thread f

variable {c}

lemma SpindleA.arch {g : MX c.engine (c.parrot p) (c.parrot q)} {u}
    (h : c.SpindleA g u) :
    ∃ f : c.Roller p q, c.drum f = c.roll u ∧
      (c.arch p).Square (c.arch q) (c.glide f) (c.nacreMap g) := by
  have yearly : ∀ᶠ i in U.f, ∃ f : c.Act p q i, c.act i f = u i ∧
      ∀ j, (c.stoop p ⟨i,j⟩).Square (c.stoop q ⟨i,j⟩) (f j) (c.office.map g ⟨i,j⟩) := by
    refine h.mono ?_
    rintro i ⟨g,gh,gk⟩
    exact ⟨fun j => ((c.foam i).A.eye (a.j.level i)).map (g j), gh.eq,gk⟩
  obtain ⟨f,hf⟩ := pick yearly
  refine ⟨fun i => f i.1 i.2,c.furnace.thread_ae (hf.mono fun _ hi => hi.1),?_⟩
  apply c.cistern.iris_square
  exact U.eventually_bind.mpr (hf.mono fun _ hi => .of_forall hi.2)

variable (c)

abbrev Veneer (d) (p : Batch a.engine.N) (Z : c.cistern.plan.cat) :=
  c.office.Sticker (x.burst U) d (c.parrot p) Z

variable {c} {d e : Option D} {X Y : c.cistern.plan.cat}

def above (v : c.Veneer d p X) : Sq (c.arcade p) X :=
  (c.arch p).seq v.face

lemma above_rim (v : c.Veneer d p X) (b) :
    (above v).rim b = c.cistern.shard (c.lintel d b p) := by
  rw [above, Sq.rim_seq, v.rim]
  exact c.cistern.iris_pull (c.stoop p) _

def Sends (v : c.Veneer d p X) (w : c.Veneer e q Y)
    (f : Mor (c.kiln p) (c.kiln q)) (g : Mor X Y) :=
  ∃ t : c.Roller p q, c.drum t = f ∧ (above v).Square (above w) (c.glide t) g

lemma sends {v : c.Veneer d p X} {w : c.Veneer e q Y} {f u g}
    (h : c.SpindleA f u) (k : v.Moves w f g) :
    Sends v w (c.roll u) g := by
  obtain ⟨t,e,r⟩ := h.arch
  exact ⟨t,e,r.horiz k⟩

variable (c)

/-- Blank on exact parrot. -/
def egg (p) : c.Veneer none p (c.nacre (c.parrot p)) :=
  c.office.blank _ _

variable {c}

lemma SpindleA.egg {g : MX c.engine (c.parrot p) (c.parrot q)} {u}
    (h : c.SpindleA g u) :
    Sends (c.egg p) (c.egg q) (c.roll u) (c.nacreMap g) :=
  sends h (Office.moves_blank g)

variable (c)

structure Sold (x : Sheet a.engine.N D) (x' : Sheet c.engine.N D) : Prop where
  wrapped : c.passer.Wrapped x.box x'.box
  yaw : x.tag.yaw = x'.tag.yaw
  left : Glint a.old.st a.old.head x
  right : Valuable c.edict.st c.edict.head x'

abbrev Shop := c.office.Retail c.edict c.reader
abbrev aLease := (c.office.lease c.edict.st).pass false

variable {c}
variable {x y : Sheet a.engine.N D} {x' y' : Sheet c.engine.N D}

lemma sold (v : a.Vitrified) (h : c.passer.Pair x x')
    (hx : Lit a.old.st a.old.head x) (hx' : Lit c.edict.st c.edict.head x') :
    c.Sold x x' :=
  ⟨h.wrapped, h.yaw, v.glint hx, (v.right c).valuable hx'⟩

variable (s : c.Shop)

def Sold.chick (h : c.Sold x x') :
    c.Veneer (some x.tag.yaw) x.box (s.cabinet (c.reader.obj x')) :=
  (s.paid x' h.right).alter (congrArg some h.yaw) (parrots h.wrapped)

lemma sends_chick (h : c.Sold x x') (k : c.Sold y y')
    {g : MX c.engine x'.box y'.box} {u}
    (w : c.SpindleA (g.resized (c.parrot x.box) (c.parrot y.box)) u)
    (l : c.aLease x' y' g) :
    Sends (h.chick s) (k.chick s) (c.roll u) (s.cabinet.map (c.reader.map x' y' g)) :=
  sends w (s.moves_paid l).alter

end Trail

abbrev dLease (a : Arena x t s U f D ι) := (a.office.lease a.old.st).pass false

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
