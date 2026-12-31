module

public import OAI.NumberTheory.Langlands.AFSq
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Viewport
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Relay

/-! # Readers represented on air -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac
open Cube

variable {I D ι : Type} {M : Machine I} [Serre.Available.{0}]

abbrev AirRelay (s : Station I) (p : Lamps M) :=
  Relay s.U (fun i => (p i).film) s.U (fun i => (p i).film)

/-- Subquotient realization of a reader (on a locus of the sheets).
Not necessarily all arrows are legible; the hypothesis applies to
every arrow that carries both cuts. Also asks that rescaling can be lifted. -/
structure Filmback (s : Station I) (v : Viewer M) (P : Sheet M.N D → Prop) (r : Reader M D) where
  af : AF r.heart.C (air s v.lamp).world
  sat : af.SaturatedEmbedding
  sq {p} : P p → Sq (v.airObj s p.box) (af (r.obj p))
  square {p q} (hp : P p) (hq : P q) (f : MX M p.box q.box) :
    (sq hp).Carries (sq hq) (v.airMap s f) →
    (sq hp).Square (sq hq) (v.airMap s f) (af.map (r.map p q f))
  scale (R : AirRelay s v.lamp) {a} : R.Scales a →
    ∃ F : AF r.heart.C r.heart.C,
      F.Scales a ∧ Nonempty (AI (F.seq af) (af.seq R.af))


omit [Serre.Available] in
theorem carries_cuts {C : Ac} [Abel C] {X Y X' Y' : C}
    (q : Sq X Y) (q' : Sq X' Y') (f : Mor X X') :
    q.Carries q' f ↔ f.push q.lo ≤ q'.lo ∧ f.push q.hi ≤ q'.hi :=
  ⟨fun h => ⟨h.lo,h.hi⟩, fun h => ⟨h.1,h.2⟩⟩

variable {P : Sheet M.N D → Prop} {s : Station I}

namespace Office
variable (s) (o : Office M D) (r : ∀ {p}, P p → o.Rules s p)

theorem monitor_carries {p q} (hp : P p) (hq : P q) (f : MX M p.box q.box) :
    ((o.monitor s r).sq hp).Carries ((o.monitor s r).sq hq) (o.airMap s f) ↔
      (o.lease s).pass false p q f := by
  rw [carries_cuts,(o.monitor s r).hi,(o.monitor s r).hi,
    (o.monitor s r).lo,(o.monitor s r).lo,(r hp).pass_false_iff (r hq)]
  exact ⟨fun h k => by cases k; exact h.2; exact h.1,fun h => ⟨h true,h false⟩⟩

def filmback : Filmback s o.toViewer P (o.reader s.U) where
  af := (o.monitor s r).af
  sq := (o.monitor s r).sq
  sat := (amberPath _).beam_sat _
  square hp hq f h := (o.monitor s r).square hp hq ((o.monitor_carries s r hp hq f).mp h)
  scale R _ h := ⟨R.step (amberPath _) (amberPath _), R.step_scales _ _ h, ⟨R.compare _ _⟩⟩

end Office

namespace Viewer.ClearGlass
variable {v : Viewer M} (g : v.ClearGlass)
variable (s) (b : ∀ {p}, P p → v.Bounded s p.box)


def filmback : Filmback s v P (v.reader s.U) where
  af := g.af s
  sat := g.path.beam_sat _
  sq hp := g.sq s _ (b hp)
  square _ _ _ _ := g.square s _ _ _
  scale R _ h := ⟨R.step g.path g.path, R.step_scales _ _ h, ⟨R.compare _ _⟩⟩

end Viewer.ClearGlass

namespace Filmback

variable {v : Viewer M} {r r' : Reader M D} (k : Filmback s v P r)

def rename (h : r' = r) : Filmback s v P r' := h.symm ▸ k

@[simp] theorem rename_hi (h : r' = r) {p} (hp : P p) :
    ((k.rename h).sq hp).hi = (k.sq hp).hi := by cases h; rfl

@[simp] theorem rename_lo (h : r' = r) {p} (hp : P p) :
    ((k.rename h).sq hp).lo = (k.sq hp).lo := by cases h; rfl


/-- Legible arrows between valuable plates, by their cuts. -/
def Reads {p q} (hp : P p) (hq : P q) (f : MX M p.box q.box) :=
  (k.sq hp).Carries (k.sq hq) (v.airMap s f)

variable {R : AirRelay s v.lamp} {p q t u : Sheet M.N D}

abbrev Across (v : Viewer M) (R : AirRelay s v.lamp) (p q : Batch M.N) :=
  IsoA (R.af (v.airObj s p)) (v.airObj s q)

/-- A crossing carrying both cuts onto their new positions. -/
structure Exposes (hp : P p) (hq : P q) (e : Across v R p.box q.box) : Prop where
  lo : e.hom.push (R.af.sub (k.sq hp).lo) = (k.sq hq).lo
  hi : e.hom.push (R.af.sub (k.sq hp).hi) = (k.sq hq).hi

namespace Exposes

variable {k} {hp : P p} {hq : P q}
  {e : Across v R p.box q.box} (x : k.Exposes hp hq e)
include x

theorem sq_lo : e.hom.push (R.exact.sq (k.sq hp)).lo = (k.sq hq).lo := by
  rw [R.exact.sq_lo, x.lo]

theorem sq_hi : e.hom.push (R.exact.sq (k.sq hp)).hi = (k.sq hq).hi := by
  rw [R.exact.sq_hi, x.hi]

variable {F : AF r.heart.C r.heart.C} (i : AI (F.seq k.af) (k.af.seq R.af))


abbrev conn (p : Sheet M.N D) : IsoA (k.af (F (r.obj p))) (R.af (k.af (r.obj p))) :=
  i.app _

theorem exists_iso :
    ∃ a : IsoA (F (r.obj p)) (r.obj q),
      (R.exact.sq (k.sq hp)).Square (k.sq hq) e.hom
        ((conn i p).inv ≫ₐ k.af.map a.hom) := by
  let b := (R.exact.sq (k.sq hp)).iso (k.sq hq) e x.sq_lo x.sq_hi
  obtain ⟨a,ha⟩ := k.sat.full ((conn i p).hom ≫ₐ b.hom)
  have j : a.IsIso := k.sat.faithful.of_map_isIso
    (ha.symm ▸ (conn i p).hom_isIso.seq b.hom_isIso)
  refine ⟨j.iso, ?_⟩
  change Sq.Square _ _ _ (_ ≫ₐ k.af.map a)
  rw [ha]
  simp
  exact Sq.square_iso ..

def iso : IsoA (F (r.obj p)) (r.obj q) := (x.exists_iso i).choose

theorem square :
    (R.exact.sq (k.sq hp)).Square (k.sq hq) e.hom
      ((conn i p).inv ≫ₐ k.af.map (x.iso i).hom) := (x.exists_iso i).choose_spec

variable {ht : P t} {hu : P u} {d : Across v R t.box u.box} (y : k.Exposes ht hu d)
  {f : MX M p.box t.box} {g : MX M q.box u.box} (a : k.Reads hp ht f)
  (w : R.af.map (v.airMap s f) ≫ₐ d.hom = e.hom ≫ₐ v.airMap s g)
include y a w

theorem reads : k.Reads hq hu g := by
  have h := (R.exact.square (k.square hp ht f a)).carries
  constructor
  · rw [← x.sq_lo, ← y.sq_lo, ← Mor.seq_push, ← w, Mor.seq_push]
    exact d.hom.push_mono h.lo
  · rw [← x.sq_hi, ← y.sq_hi, ← Mor.seq_push, ← w, Mor.seq_push]
    exact d.hom.push_mono h.hi

theorem natural :
    F.map (r.map _ _ f) ≫ₐ (y.iso i).hom =
      (x.iso i).hom ≫ₐ r.map _ _ g := by
  have l := (R.exact.square (k.square hp ht f a)).seq (y.square i)
  rw [w] at l
  have m := l.unique ((x.square i).seq (k.square hq hu g (x.reads y a w)))
  have c : R.af.map (k.af.map (r.map _ _ f)) ≫ₐ (conn i t).inv =
      (conn i p).inv ≫ₐ k.af.map (F.map (r.map _ _ f)) :=
    i.symm.natural _
  rw [← Mor.seq_assoc,c,Mor.seq_assoc,Mor.seq_assoc,(conn i p).inv_epic.cancel] at m
  apply k.sat.faithful
  rwa [AF.map_seq,AF.map_seq]

end Exposes



def identity : AI ((AF.id r.heart.C).seq k.af)
    (k.af.seq (Relay.id s.U (fun i => (v.lamp i).film)).af) :=
  AI.refl k.af

theorem Exposes.square_id {k : Filmback s v P r} {hp : P p} {hq : P q}
    {e : Across v (Relay.id s.U (fun i => (v.lamp i).film)) p.box q.box}
    (x : k.Exposes hp hq e) :
    (k.sq hp).Square (k.sq hq) e.hom (k.af.map (x.iso k.identity).hom) := by
  have h := x.square k.identity
  change ((AF.Exact.id _).sq (k.sq hp)).Square _ _ (aid _ ≫ₐ _) at h
  rwa [AF.Exact.id_sq,Mor.aid_seq] at h

end Filmback

theorem rename_reads {v : Viewer M} {r r' : Reader M D} (k : Filmback s v P r)
    (h : r' = r) {p q} (hp : P p) (hq : P q) (f : MX M p.box q.box) :
    (k.rename h).Reads hp hq f ↔ k.Reads hp hq f := by cases h; rfl

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
