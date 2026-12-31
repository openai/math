module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareEcho

/-!
# Checkout across widening of visibility
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

open Supply Lab

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {F G : Face} {m : S.Records} {n : T.Records} {r : ℝ}

variable {c : Seal.Mode}

def Years.castKey {m'} (u : (x.stage U).Includes F m G m') :
    ((x.stage U).cast c F m G m').pre ((x.lot U F m).take F.plainHead.eff) ≅
    ((x.screen U G m').key c).pre ((widerCore (R := .same x) u).box (.id _)) := by
  rw [(x.stage U).cast_eq c u]
  exact eqToIso (congrArg ((x.scene U G m').gen c).pre
    (Lot.take_box (widerCore (R := .same x) u) u.graph rfl (.id _)))

theorem Bell.checkEmit (d : Bell K c) {m' n' r' p' q' s'}
    (h : k.Air p q s F m n r) (h' : k.Air p' q' s' G m' n' r')
    (u : (x.stage U).Includes F m G m')
    (v : (y.stage V).Includes F n G n')
    (e : ∀ᶠ i in U.f, (m' i).Enlarges (m i))
    (f : ∀ᶠ i in V.f, (n' i).Enlarges (n i)) :
    (x.scene U F m).CheckAcross c ((x.stage U).cast c F m G m')
      (y.scene V F n) c ((y.stage V).cast c F n G n')
      ((bareDepot K c).emit k F m n) ((bareDepot K c).emit k G m' n') :=
  (d.emits h).audit (d.detects h.src h.ignited.wide) (d.emits h')
    ((h.matches_calendar.relay h.ignited.stable.calendar (R := .same x) (S' := .same y)
      u v e f _ _).meld _) (Years.castKey u) (Years.castKey v)

variable [SealLaw]

omit [Serre.Available] in
theorem Staged.check {ι : Type} {L : Lab ι} {A B : Scene L} {p e f}
    {C D : DGCat.{0}} {F : C ⟶ D} {X : A.seed.Rep C.Obj} {Y : B.seed.Rep D.Obj}
    (u : Staged A c B p e r f) (a : A.Ready)
    (i : X.post F.h ≅ Y.pre e) :
    A.CheckAcross c X B c Y f F := by
  intro V h k j
  exact a.check_of_match ((A.gen c).postIso (f.hComp k) ≪≫
    Graph.Rep.isoPost u.gen.some k.h ≪≫ Graph.Rep.isoPre j e ≪≫
    Graph.Rep.isoPost i.symm h.h ≪≫ (X.postIso (F.hComp h)).symm)

theorem Drift.checkEcho [DayLaw] (d : Drift K c)
    {f : V.Reindex U} {m' p' s'}
    (h : x.Again f p s F m) (h' : x.Again f p' s' G m')
    (u : (x.stage U).Includes F m G m')
    (v : ((x.pull f).stage V).Includes F (m.pull f) G (m'.pull f)) :
    (x.scene U F m).CheckAcross c ((x.stage U).cast c F m G m')
      ((x.pull f).scene V F (m.pull f)) c (((x.pull f).stage V).cast c F (m.pull f) G (m'.pull f))
      ((bareDepot K c).echo x f F m) ((bareDepot K c).echo x f G m') := by
  rw [(x.stage U).cast_eq c u, ((x.pull f).stage V).cast_eq c v]
  apply (d.echo h).check h.src.ready
  let i := (u.seeds F.plainHead.eff).comp ((x.reprise f G m').seeds _)
  let j := ((x.reprise f F m).seeds _).comp (v.seeds F.plainHead.eff)
  refine Graph.Rep.isoPre (d.echo h').gen.some (u.seeds _) ≪≫
    eqToIso (congrArg (((x.pull f).scene V G (m'.pull f)).gen c).pre (show i = j from ?_))
  unfold i j
  unfold Hedge.Includes.seeds Hedge.Reprise.seeds
  erw [Graph.Map.box_comp,Graph.Map.box_comp]
  rfl

omit [Serre.Available] in
theorem checkIncl [BookLaw] {w : S.Show U} {m' n n' r'}
    (h : w.Admission c F m F n r)
    (h' : w.Admission c G m' G n' r')
    (u : w.Includes F m G m') (v : w.Includes F n G n') :
    (w.scene F m).CheckAcross c (w.cast c F m G m')
      (w.scene F n) c (w.cast c F n G n')
      (w.next c F m F n) (w.next c G m' G n') := by
  rw [w.cast_eq c u]
  have a : Staged (w.scene F m) c (w.scene F n) (F.route F)
      (h.includes.seeds _) r (w.next c F m F n) := ⟨h.points.toPassport,h.gen⟩
  apply a.check h.source.ready
  exact (Graph.Rep.isoPre h'.points.gen.some _ ≪≫
    (h'.target.cast_pre u h'.includes).some ≪≫
    (h'.target.cast_pre h.includes v).some.symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
