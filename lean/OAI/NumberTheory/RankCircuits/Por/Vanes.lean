/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.ColdLaw
public import OAI.NumberTheory.RankCircuits.Por.Tempo
public import OAI.NumberTheory.RankCircuits.Por.Uniform
public import OAI.NumberTheory.RankCircuits.Por.Concert

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

namespace Take
variable (t : Take F ξ ε) (S : Stage F ξ ε r)
    {a : Slot} {i : ℤ} {h : ℝˢ}

lemma ambient (ha : r.Tag ε i a) (H : Size h ε) :
    Proportional (S.dye a h) :=
  ⟨(S.choir (S.sector ha)).volume, (S.bar ha H).volume,
    _,z.main.barDye_homothetic S.has (S.pos H).le (S.below H) .canon⟩

include t

lemma concert : S.Concert := fun W H => t.rect_ready S W H

variable (ha : r.Tag ε i a) (H : Size h ε)

abbrev flute := (S.bar ha H).car (Stage.Concert.bar (t.concert S) ha H)

lemma flute_law : (t.flute S ha H).law = S.hall.law :=
  ((S.bar ha H).law_eq _).symm.trans (Stage.Concert.bar_law (t.concert S) ha H)

lemma dry_seen : (t.flute S ha H).Seen 0 ((S.dye a h).map (t.cold a)) := by
  rw [S.dye_base ha H]
  exact (S.bar ha H).base_seen _

lemma wet_seen {x u} (l : HasSt x u) :
    (t.flute S ha H).Seen (fun v => u * axis (r.θ z) i v) ((S.dye a h).map (t.wave a x)) := by
  rw [← lin_ray, ← (has_sts l.bdd).unique l,S.dye_wave ha H l.bdd]
  exact (S.bar ha H).motion _ (Token.tap i x l.bdd)


lemma moment (i : ℤ) :
    ∫ v, axis (r.θ z) i v ^ 2 ∂S.hall.law = 2 := by
  have l : HasSt (1:ℝˢ) 1 := HasSt.one
  let k := Token.tap i 1 l.bdd
  have e := S.hall.speed_st (Stage.Concert.hall (t.concert S)) k
  have p := e.unique ((t.cruise S).rect_fin l.bdd i S.radius S.radius).st
  rw [t.rect_pace S _ _ _ _] at p
  change (∫ v, lin (ray (r.θ z) i (sts (1:ℝˢ))) v ^ 2 ∂S.hall.law) = _ at p
  rw [(has_sts l.bdd).unique l,lin_ray] at p
  simpa using p

lemma projects (i : ℤ) : MeasurePreserving (axis (r.θ z) i) S.hall.law Window.gauss := by
  obtain ⟨a,ha,_⟩ := S.zone.slot i S.radius
  have y := t.first (S.sector ha)
  have v := t.wet_seen S ha S.radius HasSt.one
  simp only [one_mul] at v
  have m : HasSt ((t.wave a 1).nd (t.cold a)^2) 2 := by
    simpa [t.wave_zero (S.sector ha)] using! t.chord (S.sector ha) HasSt.one HasSt.zero
  have e := (y.nd_sq (t.center _)).unique m
  refine ⟨axis_measurable ..,?_⟩
  rw [← t.flute_law S ha S.radius,
    ← (ambient S ha S.radius).marginal (t.center _) (t.dry_seen S ha S.radius) y v]
  · exact (Car.gauss y (t.center _) (t.first_tail (S.sector ha))).map_eq
  · rw [t.flute_law,t.moment]; simpa using e


lemma relabel {f A} (p : (t.base (S.sector ha)).Seen f A) :
    (t.flute S ha H).Seen (fun v => f (axis (r.θ z) i v,0))
      (z.main.barDy a r.p .canon (z.main.G.res h) A) := by
  let d (v : Phase) : Phase := (axis (r.θ z) i v,0)
  rw [S.dye_eq]
  refine (ambient S ha H).relabel (φ := d) _ _ ?_ ?_ ?_ p
  · intro g k
    have l := pl_lin (ray (r.θ z) i 1)
    rw [lin_ray] at l; simp only [one_mul] at l
    exact pl_comp (φ := d) l (PL.const _) k
  · refine ⟨(axis_measurable ..).prodMk measurable_const,?_⟩
    rw [t.flute_law,t.law,coldLaw, ← (t.projects S i).map_eq,
      Measure.map_map (by fun_prop) (axis_measurable ..)]
    rfl
  · rintro ⟨x,y⟩
    refine ⟨_, t.runs _ (.of_std x) y,?_⟩
    rw [show lin (x,y) ∘ d = fun v => x * axis (r.θ z) i v by
      funext v; simp [d,lin]]
    exact t.wet_seen S ha H (.of_std x)
