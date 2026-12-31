module
public import OAI.NumberTheory.Langlands.Seat
public import OAI.NumberTheory.Langlands.Passer
public import OAI.NumberTheory.Langlands.PorcelainWheel

/-!
# Parrot gears and mixed clearance
-/

@[expose] public section
noncomputable section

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

variable {p q : Batch a.engine.N}

def ScriptedA (g : MX c.engine (c.parrot p) (c.parrot q)) (m : c.Scripts p q) : Prop :=
  ∀ᶠ i in U.f, (c.foam i).LiftAM (a.j.level i) (c.reprise g i) (m i)

def SpindleA (g : MX c.engine (c.parrot p) (c.parrot q)) (u : c.Wheel p q) : Prop :=
  ∀ᶠ i in U.f, (c.ash i (p i)).ReadsA (c.ash i (q i))
    (fun j => c.office.map g ⟨i,j⟩) (u i)

universe v

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] in
lemma pick {R : I → Type v} {P : ∀ i, R i → Prop} [∀ i, Zero (R i)]
    (h : ∀ᶠ i in U.f, ∃ x, P i x) : ∃ f : ∀ i, R i, ∀ᶠ i in U.f, P i (f i) := by
  classical
  refine ⟨fun i => if w : ∃ x, P i x then w.choose else 0, ?_⟩
  filter_upwards [h] with i hi
  rw [dite_eq_left hi]
  exact hi.choose_spec

variable {c}

lemma ScriptedA.spindleA {g : MX c.engine (c.parrot p) (c.parrot q)} {m : c.Scripts p q}
    (h : c.ScriptedA g m) : c.SpindleA g (c.mech m) :=
  h.mono fun _ hi => hi.reads

lemma find_scriptedA (g : MX c.engine (c.parrot p) (c.parrot q)) :
    ∃ m, c.ScriptedA g m := by
  apply pick
  exact .of_forall fun _ => Yard.Fleet.hasAM _ _ _ _ _

lemma find_scripted {f : MX a.engine p q}
    (h : ∀ᶠ i in U.f, (c.foam i).Clean (a.j.level i) (f.val i ())) :
    ∃ m, c.Scripted f m := by
  apply pick
  exact h.mono fun _ hi => hi.exists_lift

lemma matched_wheels {f : MX a.engine p q} {g : MX c.engine (c.parrot p) (c.parrot q)}
    (h : c.passer.Matched f g) :
    ∃ u v, c.Spindle f u ∧ c.SpindleA g v ∧ c.Filings (c.roll u) (c.roll v) := by
  rw [passer, crossing_matched] at h
  obtain ⟨m,hm⟩ := find_scripted (h.mono fun _ hi => hi.clean)
  obtain ⟨n,hn⟩ := find_scriptedA g
  refine ⟨_,_,hm.spindle,hn.spindleA,c.near_filings ?_⟩
  filter_upwards [h,hm,hn] with i hi hmi hni
  exact hi.near hmi hni

variable {r s : Batch a.engine.N}

lemma cleared_wheels {f : MX a.engine p q} {g : MX c.engine (c.parrot q) (c.parrot s)}
    {j : MX c.engine (c.parrot p) (c.parrot r)} {k : MX a.engine r s}
    (h : c.passer.Cleared f g j k) :
    ∃ u v w t, c.Spindle f u ∧ c.SpindleA g v ∧ c.SpindleA j w ∧ c.Spindle k t ∧
      c.Filings (c.roll u ≫ₐ c.roll v) (c.roll w ≫ₐ c.roll t) := by
  rw [passer, crossing_cleared] at h
  unfold Yard.Fleet.Square at h
  obtain ⟨u,h⟩ := pick h
  obtain ⟨v,h⟩ := pick h
  obtain ⟨w,h⟩ := pick h
  obtain ⟨t,h⟩ := pick h
  have hu : c.Scripted f u := h.mono fun _ hi => hi.1
  have hv : c.ScriptedA g v := h.mono fun _ hi => hi.2.1
  have hw : c.ScriptedA j w := h.mono fun _ hi => hi.2.2.1
  have ht : c.Scripted k t := h.mono fun _ hi => hi.2.2.2.1
  refine ⟨_,_,_,_,hu.spindle,hv.spindleA,hw.spindleA,ht.spindle,?_⟩
  change c.Filings (c.turntable u ≫ₐ c.turntable v) (c.turntable w ≫ₐ c.turntable t)
  rw [turntable_seq, turntable_seq]
  exact c.near_filings (h.mono fun _ hi => hi.2.2.2.2)

end Trail
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Office

open Filter
open scoped Ac
variable {I D : Type} {M : Machine I}
variable (o : Office M D)

abbrev bit (i : I) (p : Pkt (M.N i) Grade) :=
  (o.lamp i).eval.obj (M.wire i p)

def tapBit (i : I) {p q} (f : M.TileArrow i p q) :
    Mor (o.bit i p) (o.bit i q) :=
  (o.lamp i).eye.map (M.fire i f)

lemma bit_alter {i : I} {p q p' q'} (f : M.TileArrow i p q)
    (hp : p' = p) (hq : q' = q) :
    o.tapBit i (M.rebill i p' q' f) ≫ₐ ifSame _ (o.bit i q) =
      ifSame _ _ ≫ₐ o.tapBit i f := by
  subst p'
  subst q'
  simp [Machine.rebill_self]

lemma bit_pull (d : Option D) (b) {i : I} {p q : Pkt (M.N i) Grade} (h : p = q) :
    (ifSame (o.bit i p) _).pull (o.quotePacket d b i q) = o.quotePacket d b i p := by
  subst q
  simp

variable [Serre.Available.{0}]
variable (U : UFrame I)

/-- Sticker in the vendor's cistern; either for gear or charge. -/
structure Sticker (d : Option D) (p : Batch M.N) (Z : (ridge U o.ink).plan.cat) where
  face : Sq ((ridge U o.ink).obj (o.obj p)) Z
  rim (b) : face.rim b = (ridge U o.ink).shard (fun i => o.quotePacket d b i (p i))

def blank (p : Batch M.N) :
    o.Sticker U none p ((ridge U o.ink).obj (o.obj p)) where
  face := .refl _
  rim
    | false => (Sq.refl_hi _).trans ((ridge U o.ink).plan.sub_top _).symm
    | true => (Sq.refl_lo _).trans ((ridge U o.ink).plan.sub_bot _).symm

variable {o U}
variable {d d' : Option D} {p q p' q' : Batch M.N} {X Y : (ridge U o.ink).plan.cat}

def Sticker.alter (s : o.Sticker U d p X)
    (hd : d' = d) (hp : ∀ᶠ i in U.f, p' i = p i) :
    o.Sticker U d' p' X where
  face := (ridge U o.ink).seat (hp.mono fun i => congrArg (o.bit i)) s.face
  rim b := by
    subst d'
    exact (ridge U o.ink).seat_rim (s.rim b) (hp.mono fun _ => o.bit_pull d b)

def Sticker.Moves (s : o.Sticker U d p X) (t : o.Sticker U d' q Y)
    (f : MX M p q) (g : Mor X Y) :=
  s.face.Square t.face ((ridge U o.ink).thread (o.map f)) g

lemma Sticker.Moves.alter {s : o.Sticker U d p X} {t : o.Sticker U d' q Y}
    {f : MX M p q} {g : Mor X Y} (h : s.Moves t f g)
    {e e' hd hd' hp hq} :
    (s.alter (d' := e) hd hp).Moves (t.alter (d' := e') hd' hq) (f.resized p' q') g := by
  apply (ridge U o.ink).seat_square h
  filter_upwards [hp,hq] with i hi ki
  exact o.bit_alter (f.val i _) hi ki

lemma moves_blank (f : MX M p q) :
    (o.blank U p).Moves (o.blank U q) f ((ridge U o.ink).thread (o.map f)) :=
  Sq.square_refl _

variable {ι : Type} {e : Edict M D ι} {r : Reader M D} (s : o.Retail e r)

def Retail.paid (x : Sheet M.N D) (hx : Valuable e.st e.head x) :
    o.Sticker e.st.U (some x.tag.yaw) x.box (s.cabinet (r.obj x)) where
  face := s.priceTag x hx
  rim := s.rim hx

lemma Retail.moves_paid {x y : Sheet M.N D} {hx hy} {f : MX M x.box y.box}
    (h : (o.lease e.st).pass false x y f) :
    (s.paid x hx).Moves (s.paid y hy) f (s.cabinet.map (r.map x y f)) :=
  s.square hx hy f h

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Office
