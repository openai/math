module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Helm
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fond
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Hearing
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Helm.Pilot
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Paired

/-!
# Selector and arrival through shipping ports in the Wall proof

Using the stronger recut-realization route.
Supplemental wrappers. Through one such recut:

* start with any chosen badge reading the source sheet;
  get a badge through the lens, reading the same label on target;
* valuation arrivals go through the port too, with actual corresponding
  framed solution (iterable in this direction).
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape Portico
variable {R : Roster} {S S' : Shape R} {F : FieldOver R.toGround} {t : unitBall F.K}
  {g : Setting R} {d : g.Stone} {n : ℕ}
  {V : Space R.k} {L : Layer S}

section
variable {T : Trait S} {T' : Trait S'} {O : Layer S} {O' : Layer S'}
  {M : Model O T} {N : Model O' T'} {U : Space R.k} {src : U ⟶ M.space}
  {H : Model L T} {v : V ⟶ H.space}
  {P : Arch M (.plain S' n) T' src}
  {s : Shift H v M src} {Q : Portico H N v} {dot : Bows S S'}

lemma Helm.land_badge {p : Scan g L.reed} {q : Scan g O'.reed}
    (h : Helm P Q s dot p q) {c : Current S S'} (r : Runs c P) (w : Paired c dot)
    ⦃K : Type⦄ [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    (u : H.port v (CommAlgCat.of R.k K)) (b : Badge S (CommAlgCat.of R.k K))
    (hit : H.special.map.app ((H.gate v).app u) = p.pick b.inspector d) :
    ∃ b', dot b' b ∧ c.star b.inspector b'.inspector ∧
      faces P.recipient (P.sp.app (s.sp.app u)) b'.inspector ∧
      Q.top.app u = q.pick b'.inspector d := by
  obtain ⟨j, z, k⟩ := (r.pre s).special u _ ((congrArg L.spBase.app hit).trans (p.base _ d))
  obtain ⟨b', bb', rfl⟩ := w.with_badge b z
  rw [pre_sp] at k
  exact ⟨_, bb', z, k, h.bows u _ _ _ (.inl ⟨_, _, bb', rfl, rfl⟩) hit k⟩

lemma lift_arrival (Q : Portico H N v) {p : Reading g L} {i} {x}
    (hx : H.Arrived p t i d x) :
    ∃ z, v.app z = x := by
  apply Q.cover.local_lift
  intro u
  have a : F.red (H.param.val x) = 0 := by
    have eq := congrArg (fun q => q.hom (H.flexBase.app x)) (core.map_proj R.p F.red)
    change core.proj R.p _ (R.line.map F.red (H.flexBase.app x)) = _ at eq
    refine eq.symm.trans ?_
    rw [← H.flexBase.naturality, hx.specialize]
    exact map_zero (core.proj R.p _).hom
  exact (u.map F.red.hom).ne_zero a

private lemma finish {p : Reading g L} {q : Reading g O'}
    (h : Helm P Q s dot p.scan q.scan)
    {i} {z} (hx : H.Arrived p t i d (v.app z)) {i'}
    (hy : projects P.recipient ((P.pre s).tgt.app z) i'.data)
    (hh : dot i'.badge i.badge) :
    N.Arrived q t i' d (Q.tgt.app z) := by
  refine ⟨(congrArg (core.proj R.p _) (Q.base z)).trans (Reading.Arrived.param hx),
    h.image hy, ?_⟩
  let a : H.port v R.home :=
    ⟨(hx.root.pt, V.map F.red z), (v.naturality ..).symm⟩
  have eq := h.down hy F.red a i.badge.inspector i'.badge.inspector d rfl
    (.inl ⟨_, _, hh, rfl, rfl⟩) rfl i'.red
  change _ = q.pick i'.badge.inspector d at eq
  rw [← N.map.naturality, ← Q.tgt.naturality, ← eq]
  rfl

end

variable {A : Ordnance S}
  {H : Model L A.T} {v : V ⟶ H.space} {p : Reading g L}
  {C : Scene S F} {x : C.Framed} {z : V F.ring}

lemma Helm.exchange_arrival [ChartedAPI R.k] {r : S.Rattle}
    {B : Ordnance r.dst} {O' : Layer r.dst}
    {N : Model O' B.T} {Q : Portico H N v} {q : Reading g O'}
    {m} {o : r.Spark A} {b : Rattle.Beacon o} {mb : r.Match A B}
    {pos : 1 ≤ n} {le : n+3 ≤ m}
    (ex : r.Exact A.N)
    {s} (h : Helm (b.roll mb pos le).arch Q s (fun b' b => b'.g = b.g) p.scan q.scan)
    (hc : A.Active C t) {D : Scene r.dst F} (a : r.Agrees C D)
    (hx : H.Arrived p t x.pilot d (v.app z)) :
    ∃ y : D.Framed, r.BridgePlay hc x y ∧
      projects (b.roll mb pos le).arch.recipient ((b.roll mb pos le).arch.tgt.app (s.via.app z)) y.pilot.data ∧
      N.Arrived q t y.pilot d (Q.tgt.app z) := by
  let P := b.roll mb pos le
  have vis : P.spool.RattleVisit t x.pilot (P.src.app (s.via.app z)) := by
    rw [← comp_app, s.comm]
    exact hx.rattleVisit.post s.map s.unit
  -- Use the full Frame data in the proof of Beacon.floats (Fond).
  let hm : 1 ≤ m := by omega
  let c := b.air hm
  have g : c.Good o := b.good hm
  let u := s.via.app z
  have j := g.inlet_joins u
  have ht : c.coax.t.app u = F.coord t := vis.flexBase
  rw [ht] at j
  replace j := j.congr (q₂ := hc.q) fun i v s =>
    ⟨hc.q_none _ (ex i v s).1, hc.q_none _ (ex i v s).2⟩
  have l : n+1 ≤ m := by omega
  obtain ⟨y, k, w⟩ := Rattle.play b.sound.valid hc a x pos l j ((g.inlet_x u).trans vis.data)
  have ans : projects P.arch.recipient (P.arch.tgt.app u) y.pilot.data := by
    have lm : (n:ℕ∞) ≤ m := by exact_mod_cast (show n ≤ m by omega)
    exact (c.target lm u).trans w
  exact ⟨_, k, ans, finish h hx ans k.badge⟩

open Shape.Rotor

lemma Helm.rotation_arrival {r : S.Rotor} {B : Ordnance r.dst} {O' : Layer r.dst}
    {N : Model O' B.T} {Q : Portico H N v} {q : Reading g O'}
    {O : Layer S} {M : Model O A.T}
    {hAB : r.Match A B} {le : (n : ℕ∞) ≤ O.level}
    {s} (h : Helm (hAB.aspect M le) Q s r.Halo p.scan q.scan)
    {D : Scene r.dst F} (a : r.Agrees C D)
    (hx : H.Arrived p t x.pilot d (v.app z)) :
    ∃ y : D.Framed, r.Gyrates x.strings y.strings ∧
      y.pilot.data = (r.matrix ⊤).app x.pilot.data ∧ r.Halo y.pilot.badge x.pilot.badge ∧
      N.Arrived q t y.pilot d (Q.tgt.app z) := by
  obtain ⟨y, b⟩ : ∃ y : D.Framed, ∀ i, r.Beckons (x i) (y i) :=
    Classical.skolem.mp fun i => beckons_exists a (x i)
  refine ⟨_, beckons_gyrates a b, beckons_pilot b, beckons_halo b,
    finish h hx ?_ (beckons_halo b)⟩
  have e := (show projects H _ _ from hx.rattleVisit.data).shift s
  change O.base.app (M.map.app (s.via.app z)) = _ at e
  change (r.matrix n).app ((S.forget le).app (O.base.app (M.map.app (s.via.app z)))) = _
  rw [e, S.forget_forget, r.matrix_forget, beckons_pilot b]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
