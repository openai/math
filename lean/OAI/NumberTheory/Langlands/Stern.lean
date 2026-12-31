module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Mainsail
public import OAI.NumberTheory.Langlands.LatticeModifications.GalleyLatch
import OAI.NumberTheory.Langlands.LatticeModifications.LensLimits

/-! # Palm calculus: inverses and latches -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications PIT Emission Filter
open scoped Ac

variable {K : Ac} [Tensor K] {I J : Type} [Serre.Available.{0}]
    {x : Cruise K I} {y : Cruise K J} {b : x.U.Branch y.U}

namespace Stereo
variable {H : Helm x y b} {α : Slat} {D : Console H α} (P Q : Stereo D)

/-- Reformat left or right data at a matched context. -/
theorem lift_row {d} (p : ∀ u, P.tone d u → Q.tone d u → Prop)
    {u v} {a : P.tone d u} {a' : P.tone d v} {c : Q.tone d v}
    (h : u = v) (ha : a ≍ a') (hc : p _ a' c) :
    ∃ c₀, p _ a c₀ ∧ c₀ ≍ c := by
  subst h ha
  exact ⟨_, hc, HEq.rfl⟩

/-- Conditional variant of `pan` (possibly solving for the output). -/
theorem recover {p : P.Left} {p' : P.Right} (hp : P.Plays p p')
    {q : Q.Left} {q' : Q.Right}
    (ne : ∀ d u, Nonempty (Q.tone d u))
    (l r : ∀ d u, P.tone d u → Q.tone d u → Prop)
    (hl : ∀ᶠ i in x.U.f, l _ _ (p i) (q i))
    (hr : ∀ᶠ j in y.U.f, r _ _ (p' j) (q' j))
    (hf : ∀ {i h a b' c e}, P.rel i h a b' → l _ _ a c →
      (∀ᶠ j in (b.over i).f, r _ _ (b' j) (e j)) → Q.rel i h c e) :
    Q.Plays q q' := by
  filter_upwards [hp, D.hit, hl, b.eventually_iff.mp hr] with i k m s t
  intro h
  obtain ⟨a, b', e, f, g⟩ := k h
  obtain ⟨c, c₁, c₂⟩ := lift_row P Q (l _) (m h).1 f s
  have v : ∀ᶠ j in (b.over i).f, ∃ u, r _ _ (b' j) u ∧ u ≍ q' j := by
    filter_upwards [g, (m h).2, t] with _ z mz tz
    exact lift_row P Q (r _) mz z tz
  obtain ⟨q₀, hq⟩ := eventually_iff_exists_mem.mp v
  choose! u hu ku using hq.2
  exact ⟨c, u, hf e c₁ (eventually_iff_exists_mem.mpr ⟨q₀, hq.1, hu⟩), c₂,
    eventually_iff_exists_mem.mpr ⟨q₀, hq.1, ku⟩⟩

end Stereo

open Heart.Clasp

section
variable {B : Bench} {C : Heart} {B' : I → Bench} {C' : I → Heart} {U : UFrame I}
    {e : B.Eye C} {e' : ∀ i, (B' i).Eye (C' i)}
    {X Y : B.N} {X' Y' : ∀ i, (B' i).N}
    {L : Lens e U e'} {u : L.Cross X X'} {v : L.Cross Y Y'}

theorem _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lens.Rel.back {f f' g g'} (hf : L.Rel u v f f')
    (l : g ≫ₐ f = aid _) (r : ∀ᶠ i in U.f, f' i ≫ₐ g' i = aid _) :
    L.Rel v u g g' := by
  have h : (L.clasp v).lift (L.clasp u) (e.map g) ≫ₐ
      (L.clasp u).lift (L.clasp v) (e.map f) = aid _ := by
    rw [← lift_seq, ← e.map_seq, l, e.map_aid, lift_aid]
  rw [← hf.clasp] at h
  have k : (L.clasp u).map (L.clasp v) (fun i => (e' i).map (f' i)) ≫ₐ
      (L.clasp v).map (L.clasp u) (fun i => (e' i).map (g' i)) = aid _ := by
    rw [← map_seq, ← map_aid]
    exact map_congr _ _ (r.mono fun _ hr => by rw [← Bench.Eye.map_seq, hr, Bench.Eye.map_aid])
  rw [Lens.rel_iff, Heart.Clasp.Rel]
  rw [← Mor.aid_seq ((L.clasp v).map ..), ← h, Mor.seq_assoc, k, Mor.seq_aid]

end

namespace Palm

variable {H : Helm x y b} {X Y : x.Cables} {X' Y' : y.Cables}
    {r : Palm H X X'} {s : Palm H Y Y'}

theorem Rel.back {f f'} {g : x.Active Y X} {g' : y.Active Y' X'}
    (hf : r.Rel s f f')
    (l : ∀ᶠ i in x.U.f, g i ≫ₐ f i = aid _) (h : ∀ᶠ j in y.U.f, f' j ≫ₐ g' j = aid _) :
    s.Rel r g g' :=
  (r.channel s).recover
    ((r.console.zip s.console).patch (fun _ u => (u.2, u.1)) (s.channel r))
    hf (fun _ _ => ⟨0⟩)
    (fun _ _ f g => g ≫ₐ f = aid _)
    (fun _ _ f g => f ≫ₐ g = aid _)
    l h (fun r => Lens.Rel.back r)

theorem Pas.back {f f'} {g : x.Thin Y X} {g' : y.Thin Y' X'}
    (hf : r.Pas s f f')
    (l : ∀ᶠ i in x.U.f, g i ≫ₐ f i = aid _) (h : ∀ᶠ j in y.U.f, f' j ≫ₐ g' j = aid _) :
    s.Pas r g g' :=
  hf.rel.back
    (l.mono fun _ hl => by simp only [Cruise.act, ← AF.map_seq, hl, AF.map_aid])
    (h.mono fun _ hh => by simp only [Cruise.act, ← AF.map_seq, hh, AF.map_aid])

theorem Pas.inv {f : ∀ i, IsoA (X i) (Y i)} {g : ∀ j, IsoA (X' j) (Y' j)}
    (hf : r.Pas s (fun i => (f i).hom) (fun j => (g j).hom)) :
    s.Pas r (fun i => (f i).inv) (fun j => (g j).inv) :=
  hf.back (.of_forall fun _ => IsoA.inv_hom _) (.of_forall fun _ => IsoA.hom_inv _)

end Palm

namespace Day
variable (d : Day) {a c : Atom d.N Grade}

def snip (f : d.bench.Arr a.aux c.aux) : Ent d.R d.bench.A a c := by
  classical exact if h : a.g = c.g then Ent.ofEq _ _ h f else 0

omit [Serre.Available] in
theorem snip_eq (f : d.bench.Arr a.aux c.aux) (e : a.g = c.g) :
    d.snip f = Ent.ofEq _ _ e f :=
  dite_eq_left e

end Day

theorem _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lens.Grade.snip
    {d : Day} {e : I → Day} {C : Heart} {C' : I → Heart} {U : UFrame I}
    {z : d.bench.Eye C} {z' : ∀ i, (e i).bench.Eye (C' i)}
    {L : Lens z U z'} (M : L.Grade d.R (fun i => (e i).R))
    (p q : L.Atom PIT.Grade) {f g} (h : L.Rel p.cross q.cross f g) :
    M.EntRel p q (d.snip f) (fun i => (e i).snip (g i)) := by
  by_cases k : p.g = q.g
  · rw [d.snip_eq _ k, funext (fun i => (e i).snip_eq (a := p.right i) (c := q.right i) (g i) k)]
    exact M.ent_ofEq _ _ k h
  · simp only [Day.snip, Lens.Atom.left, Lens.Atom.right, k, dite_false]
    exact M.ent_zero ..

variable {H : Helm x y b}

namespace Folio

variable {p q u : Batch x.M.N} {p' q' u' : Batch y.M.N}
    (r : Folio H p p') (s : Folio H q q') (t : Folio H u u')

/-- Both directions of a latch read. -/
structure Wing (k : Latch x.M p q) (l : Latch y.M p' q') : Prop where
  hom : r.Trades s k.hom l.hom
  inv : s.Trades r k.inv l.inv

namespace Wing

variable {r s t} {k : Latch x.M p q} {l : Latch y.M p' q'}
    (h : r.Wing s k l)
include h

theorem symm : s.Wing r k.symm l.symm := ⟨h.inv, h.hom⟩

theorem trans {v w} (e : s.Wing t v w) :
    r.Wing t (k.trans v) (l.trans w) :=
  ⟨h.hom.seq e.hom, e.inv.seq h.inv⟩

theorem cast {p₂ p₂'} {r₂ : Folio H p₂ p₂'} {k₂ l₂} (e : r₂.Wing t k₂ l₂)
    {f g} (z : s.Trades t f g) :
    r.Trades r₂ (k.cast k₂ f) (l.cast l₂ g) :=
  h.hom.seq (z.seq e.inv)

variable (t)
theorem wl : (t.mul r).Wing (t.mul s) (k.wl _) (l.wl _) :=
  ⟨h.hom.wl t, h.inv.wl t⟩
theorem wr : (r.mul t).Wing (s.mul t) (k.wr _) (l.wr _) :=
  ⟨h.hom.wr t, h.inv.wr t⟩

end Wing
end Folio

namespace Bud

variable {a c v : Grain x.M.N} {a' c' v' : Grain y.M.N}
    (r : Bud H a a') (s : Bud H c c') (t : Bud H v v')

theorem snip {f g} (hf : r.aux.Rel s.aux f g) :
    r.Trades s (fun i => (x.day i).snip (f i)) (fun j => (y.day j).snip (g j)) :=
  ((r.console.zip s.console).patch (fun _ u => (u.1.aux, u.2.aux))
    (r.aux.channel s.aux)).pan (r.channel s) hf (fun d _ => d.snip)
      (fun {i k _ _} h => Lens.Grade.snip (d := x.day i) (e := y.day)
        (H.foot i k).grade (r.row i k) (s.row i k) h)

theorem fromWire (l : a.w = c.w) (k : a'.w = c'.w) {f g}
    (hf : r.aux.Rel s.aux f g) :
    r.Trades s (Shoot.fromWire _ _ _ l f) (Shoot.fromWire _ _ _ k g) :=
  (r.snip s hf).congr
    (.of_forall fun i => (x.day i).snip_eq (a := a.atom i) (c := c.atom i)
      (f i) (congrArg deg (congrFun l i)))
    (.of_forall fun j => (y.day j).snip_eq (a := a'.atom j) (c := c'.atom j)
      (g j) (congrArg deg (congrFun k j)))

theorem changeAux (f : ∀ i, IsoA (a.aux i) (c.aux i))
    (g : ∀ j, IsoA (a'.aux j) (c'.aux j))
    (h : r.aux.Pas s.aux (fun i => (f i).hom) (fun j => (g j).hom)) :
    r.box.Wing s.box (Latch.changeAux _ _ f) (Latch.changeAux _ _ g) :=
  ⟨(r.snip s h.rel).tape, (s.snip r h.inv.rel).tape⟩

theorem unpack
    (f : ∀ i, IsoA (v.aux i) (a.aux i ⊗ₒ c.aux i))
    (g : ∀ j, IsoA (v'.aux j) (a'.aux j ⊗ₒ c'.aux j))
    (h : t.aux.Pas (r.aux.zip s.aux) (fun i => (f i).hom) (fun j => (g j).hom)) :
    t.box.Wing (r.box.mul s.box)
      (Latch.unpack _ _ _ f) (Latch.unpack _ _ _ g) := by
  let D := t.console.zip (r.console.zip s.console)
  constructor
  · exact Stereo.pan
      (D.patch (fun _ u => (u.1.aux, u.2.1.aux ⊗ₒ u.2.2.aux))
        (t.aux.channel (r.aux.zip s.aux)))
      (D.patch (fun _ u => (Pkt.single u.1, (Pkt.single u.2.1).mul (Pkt.single u.2.2)))
        (t.box.channel (r.box.mul s.box)))
      h.rel (fun d _ f _ _ => d.snip f)
      (fun {i k _ _} e _ _ => Lens.Grade.snip (d := x.day i) (e := y.day)
        (H.foot i k).grade (t.row i k) ((r.row i k).mul (s.row i k)) e)
  · exact Stereo.pan
      (D.patch (fun _ u => (u.2.1.aux ⊗ₒ u.2.2.aux, u.1.aux))
        ((r.aux.zip s.aux).channel t.aux))
      (D.patch (fun _ u => ((Pkt.single u.2.1).mul (Pkt.single u.2.2), Pkt.single u.1))
        ((r.box.mul s.box).channel t.box))
      h.inv.rel (fun d _ f _ _ => d.snip f)
      (fun {i k _ _} e _ _ => Lens.Grade.snip (d := x.day i) (e := y.day)
        (H.foot i k).grade ((r.row i k).mul (s.row i k)) (t.row i k) e)

abbrev one (H : Helm x y b) : Bud H 1 1 :=
  repeated _ _ H.unit rfl

@[instance_reducible] def _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Helm.foil (H : Helm x y b) :
    Folio H (Batch.unit _) (Batch.unit _) :=
  (one H).box

theorem void
    (f : ∀ i, IsoA (a.aux i) (tUnit _))
    (g : ∀ j, IsoA (a'.aux j) (tUnit _))
    (h : r.aux.Pas H.unit (fun i => (f i).hom) (fun j => (g j).hom)) :
    r.box.Wing H.foil (Latch.void _ f) (Latch.void _ g) :=
  r.changeAux (one H) f g h

variable {r s} {f : Shoot x.M a c} {g : Shoot y.M a' c'}

open Lens.Grade

theorem Trades.wr (h : r.Trades s f g) {X X'} (p : Palm H X X') :
    (r.wr p).Trades (s.wr p)
      (fun i => Car.whiskR (A := (x.day i).bench.A) (f.val i) (X i))
      (fun j => Car.whiskR (A := (y.day j).bench.A) (g.val j) (X' j)) := by
  let D := (r.console.zip s.console).zip p.console
  exact Stereo.pan (D.patch (fun _ u => u.1) (r.channel s))
    (D.patch (fun d u =>
      ((⟨u.1.1.g, u.1.1.aux ⊗ₒ u.2⟩ : Atom d.N Grade),
        (⟨u.1.2.g, u.1.2.aux ⊗ₒ u.2⟩ : Atom d.N Grade)))
      ((r.wr p).channel (s.wr p))) h
    (fun d u k => Car.whiskR (A := d.bench.A) k u.2)
    (fun {i k _ _} e => (EntRel.car e).whiskR (p.row i k).cross)

theorem Trades.wl (h : r.Trades s f g) {X X'} (p : Palm H X X') :
    (r.wl p).Trades (s.wl p)
      (fun i => Car.whiskL (A := (x.day i).bench.A) (X i) (f.val i))
      (fun j => Car.whiskL (A := (y.day j).bench.A) (X' j) (g.val j)) := by
  let D := (r.console.zip s.console).zip p.console
  exact Stereo.pan (D.patch (fun _ u => u.1) (r.channel s))
    (D.patch (fun d u =>
      ((⟨u.1.1.g, u.2 ⊗ₒ u.1.1.aux⟩ : Atom d.N Grade),
        (⟨u.1.2.g, u.2 ⊗ₒ u.1.2.aux⟩ : Atom d.N Grade)))
      ((r.wl p).channel (s.wl p))) h
    (fun d u k => Car.whiskL (A := d.bench.A) u.2 k)
    (fun {i k _ _} e => (EntRel.car e).whiskL (p.row i k).cross)

end Bud
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
