module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Viewport
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Relay

/-!
# The observation as a subobject

In the clear-glass setting with bounded evaluation and vanishing low cut.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

variable {I D : Type} [Serre.Available.{0}] {M : Machine I}
  {s : Station I} {o : Office M D} {r : Reader M D} {P : Sheet M.N D → Prop}

abbrev Viewer.display (v : Viewer M) (s : Station I) :=
  tray s.U (fun i => (v.lamp i).H)

/-- Data for observing a monitored reader monomorphically. -/
structure Observation (m : Monitor (o.screen s) r (o.lease s) P) where
  clear : o.ClearGlass
  low {p} : P p → o.airRoom s p true = ⊥
  bounded {p} : P p → o.Bounded s p.box
  see : AF r.heart.C (o.display s).cat
  scales : see.Scales 1
  compare : AI (see.seq (clear.af s)) m.af

namespace Observation

variable {m : Monitor (o.screen s) r (o.lease s) P} (a : Observation m)
  {p q : Sheet M.N D}

include a in
theorem ok (h : P p) : (o.display s).ok (o.obj p.box) :=
  a.clear.ok s (a.bounded h)

abbrev target (h : P p) : (o.display s).cat :=
  ⟨o.obj p.box, a.ok h⟩

include a in
theorem carries (h : P p) :
    (m.sq h).Carries (.refl _) (aid _) where
  lo := by rw [m.lo, show (o.screen s).cut p true = ⊥ from a.low h]; simp
  hi := by simp

abbrev airIncl (h : P p) : Mor (m.af (r.obj p)) (o.airObj s p.box) :=
  (a.carries h).map

abbrev beam := a.clear.af s

theorem sat : a.beam.SaturatedEmbedding :=
  a.clear.path.beam_sat _

theorem exists_ι (h : P p) :
    ∃ i : Mor (a.see (r.obj p)) (a.target h),
      a.beam.map i = (a.compare.app (r.obj p)).hom ≫ₐ a.airIncl h :=
  a.sat.full _

def ι (h : P p) : Mor (a.see (r.obj p)) (a.target h) :=
  (a.exists_ι h).choose

theorem map_ι (h : P p) :
    a.beam.map (a.ι h) = (a.compare.app (r.obj p)).hom ≫ₐ a.airIncl h :=
  (a.exists_ι h).choose_spec

theorem monic (h : P p) : (a.ι h).Monic := by
  rw [Mor.monic_iff_ker]
  apply a.sat.faithful.sub_injective
  rw [a.sat.exact.sub_ker, a.map_ι, AF.sub_bot, ← Mor.monic_iff_ker]
  refine (IsoA.hom_monic _).seq ((a.carries h).square.monic ?_)
  rw [m.lo, show (o.screen s).cut p true = ⊥ from a.low h]; simp

theorem range (h : P p) :
    a.beam.sub (a.ι h).range = o.airRoom s p false := by
  rw [a.sat.exact.sub_range, a.map_ι, (IsoA.hom_epic _).range_seq, ← Mor.push_top]
  rw [(a.carries h).square.push, Mor.aid_push, Sq.refl_push, Sq.pull_top, m.hi]
  rfl

theorem isIso (h : P p) (f : o.airRoom s p false = ⊤) : (a.ι h).IsIso := by
  apply (a.monic h).isIso
  rw [Mor.epic_iff_range]
  apply a.sat.faithful.sub_injective
  rw [a.range, f, AF.sub_top]

theorem range_eq (h : P p) (S : ∀ i, Sb (o.obj p.box i))
    (e : (air s o.lamp).fuse.cut S = o.airRoom s p false) :
    (a.ι h).range = (o.display s).sub (a.target h) S := by
  apply a.sat.faithful.sub_injective
  rw [a.range]
  refine Eq.symm ((a.clear.path.beam_sub _ _ _).trans ?_)
  change (air s o.lamp).fuse.cut (fun i => (AF.id _).sub (S i)) = _
  simpa only [AF.id_sub]

abbrev wire (hp : P p) (hq : P q) (f : MX M p.box q.box) :=
  (o.display s).map (a.target hp) (a.target hq) (o.map f)

theorem map_wire (hp : P p) (hq : P q) (f : MX M p.box q.box) :
    a.beam.map (a.wire hp hq f) = o.airMap s f :=
  a.clear.path.beam_map s.U (a.target hp) (a.target hq) _

theorem pass_iff (hp : P p) (hq : P q) (f : MX M p.box q.box)
    (h : o.Rules s p) (k : o.Rules s q) :
    (o.lease s).pass false p q f ↔
      (a.wire hp hq f).push (a.ι hp).range ≤ (a.ι hq).range := by
  rw [h.pass_false_iff k, ← a.sat.faithful.sub_le_sub, a.sat.exact.sub_push, a.range, a.range,
    a.map_wire]
  refine ⟨fun h => h false, fun e => ?_⟩
  rintro (_|_)
  · exact e
  · rw [a.low hp]; simp

theorem natural (hp : P p) (hq : P q) {f} (e : (o.lease s).pass false p q f) :
    a.see.map (r.map p q f) ≫ₐ a.ι hq = a.ι hp ≫ₐ a.wire hp hq f := by
  have n : a.beam.map (a.see.map (r.map p q f)) ≫ₐ (a.compare.app (r.obj q)).hom =
      (a.compare.app (r.obj p)).hom ≫ₐ m.af.map (r.map p q f) :=
    a.compare.natural _
  have k : m.af.map (r.map p q f) ≫ₐ a.airIncl hq = a.airIncl hp ≫ₐ o.airMap s f := by
    apply ((m.square hp hq e).seq (a.carries hq).square).unique
    simpa using! (a.carries hp).square.seq (Sq.square_refl (o.airMap s f))
  apply a.sat.faithful
  rw [AF.map_seq, AF.map_seq, a.map_wire, a.map_ι, a.map_ι, ← Mor.seq_assoc, n,
    Mor.seq_assoc, k, Mor.seq_assoc]

end Observation

namespace Office

variable (o s) (g : o.ClearGlass) (h : ∀ {p}, P p → o.Rules s p)

@[instance_reducible]
def observation (l : ∀ {p}, P p → o.airRoom s p true = ⊥)
    (b : ∀ {p}, P p → o.Bounded s p.box) : Observation (o.monitor s h) where
  clear := g
  low := l
  bounded := b
  see := (Relay.id _ _).step (amberPath _) g.path
  scales := (Relay.id _ _).step_scales _ _ Relay.id_scales
  compare := (Relay.id _ _).compare (amberPath _) g.path

@[instance_reducible]
def glassObservation (f : ∀ {p}, P p → o.FullWindow s p) :
    Observation (o.glassMonitor s g h f) where
  clear := g
  low x := (f x).lo
  bounded x := (h x).bounded_glass (f x)
  see := AF.id _
  scales := AF.scales_id _
  compare := AI.refl (g.af s)

end Office

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
