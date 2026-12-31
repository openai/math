module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.Lift
public import OAI.NumberTheory.Langlands.AF.Covers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Arrows on lifted slots

A criterion to lift an ambient arrow of slots: it commutes with a radix
shift to higher widths and the corresponding arrow at those widths
is induced by a map on the tape bundle, with the shifted source a
quotient of the tape. The stages, tapes, profiles and primes are allowed
to be arbitrary as long as the square takes place on the same stage.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.HStage

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} [R.NeutralTensor] {W : WireClass R} (S : HStage R W)

theorem faithful : S.realize.c.Faithful := by
  apply S.realize.exactC.faithful_iff.mpr
  intro X h
  have z := R.rank_eq_zero.mpr (R.η.map_isZero h)
  have e := R.rank_iso (S.realize.fiber.app X)
  have : IsTorsion X :=
    S.H.rk_eq_zero.mp ((S.realize.rank_eq _).symm.trans (e.symm.trans z))
  exact S.H.deg_eq_zero.mp ((S.realize.deg_eq _).symm.trans (R.deg_eq_zero_of h))

theorem covers_wire {X Y : W.N} (u : Mor X Y) :
    S.realize.c.Covers (S.realize.ciso X).hom (S.realize.ciso Y).hom
      (S.H.obj.map (S.F.map u)) (W.obj.map u) :=
  ⟨(S.realize.ciso X).hom_isIso, (S.realize.ciso Y).hom_isIso,
    S.realize.iso.natural u⟩

variable {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] (l : t.Label G)

namespace HasSlots

variable {S l} {w : ℝ} {f : Profile G}

theorem covers_eval (h : S.HasSlots l) (hf : (S.slots l).OK w f)
    (hw : 0 ≤ w) (n : W.OK (t.T w)) :
    S.realize.c.Covers (S.realize.ciso n.inN).hom (S.realizeSlot l w f)
      (S.eval l w f n) (l.eval w f) :=
  ⟨(S.realize.ciso _).hom_isIso, h.valid.compare_iso hf, h.valid.compare_eval n hf hw⟩

theorem covers_rad (h : S.HasSlots l) (hf : (S.slots l).OK w f)
    {p} (hp : p ∈ t.uses) {v} (hv : w ≤ v) :
    S.realize.c.Covers (S.realizeSlot l w f) (S.realizeSlot l v f)
      ((S.slots l).rad p w v f) (l.slots.rad p w v f) :=
  ⟨h.valid.compare_iso hf, h.valid.compare_iso (h.valid.mono hf hv),
    h.valid.compare_rad hp hf hv⟩

theorem covers_res (h : S.HasSlots l) {a b} (hg : (S.slots l).GOK w a b) :
    S.realize.c.Covers (S.realizeSlot l w b) (S.realizeSlot l w a)
      ((S.slots l).res w b a) (l.slots.res w b a) :=
  ⟨h.valid.compare_iso hg.right, h.valid.compare_iso hg.left, h.valid.compare_res hg⟩

theorem eval_epic (h : S.HasSlots l) (ha : l.HasSlots)
    (hf : (S.slots l).OK w f) (hb : f.mass < w) (n : W.OK (t.T w)) :
    (S.eval l w f n).Epic :=
  (h.covers_eval hf (f.mass_nonneg.trans hb.le) n).epic S.faithful
    (ha.valid.eval_epic (S.slotOK_ambient l hf) hb)

theorem eval_res (h : S.HasSlots l) (ha : l.HasSlots)
    {a b} (hg : (S.slots l).GOK w a b) (hw : 0 ≤ w) (n : W.OK (t.T w)) :
    S.eval l w b n ≫ₐ (S.slots l).res w b a = S.eval l w a n :=
  ((h.covers_eval hg.right hw n).seq (h.covers_res hg)).congr
    (h.covers_eval hg.left hw n) S.faithful (ha.valid.eval_res (S.gok_ambient l hg) hw)

theorem eval_rad (h : S.HasSlots l) (ha : l.HasSlots)
    (hf : (S.slots l).OK w f) {p} (hp : p ∈ t.uses)
    (hw : 0 ≤ w) {v} (hv : w ≤ v) (n : W.OK (t.T w)) (n' : W.OK (t.T v)) :
    S.eval l w f n ≫ₐ (S.slots l).rad p w v f =
      S.H.obj.map (S.F.map (show Mor n.inN n'.inN from t.radT p w v)) ≫ₐ S.eval l v f n' :=
  ((h.covers_eval hf hw n).seq (h.covers_rad hf hp hv)).congr
    ((S.covers_wire _).seq (h.covers_eval (h.valid.mono hf hv) (hw.trans hv) n'))
    S.faithful (ha.valid.eval_rad hp (S.slotOK_ambient l hf) hw hv)

end HasSlots

variable {P' : PrimePlaces R} {L' : ℝ} {t' : Tape P' L'}
  {G' : Type} [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [BorelSpace G']
  [IsTopologicalGroup G'] [CompactSpace G'] {l' : t'.Label G'}
variable {S l} {w w' : ℝ} {f : Profile G} {f' : Profile G'}
variable {u : Mor (l.slots.slot w f).obj (l'.slots.slot w' f').obj}

/-- Lift an evaluation-induced map, at broad width. -/
theorem liftable_of_eval (ha : l.HasSlots) (h : S.HasSlots l) (h' : S.HasSlots l')
    (hf : (S.slots l).OK w f) (hf' : (S.slots l').OK w' f')
    (hb : f.mass < w) (hw' : 0 ≤ w')
    (n : W.OK (t.T w)) (n' : W.OK (t'.T w'))
    (i : Mor (t.T w).obj (t'.T w').obj)
    (sq : l.eval w f ≫ₐ u = i ≫ₐ l'.eval w' f') :
    S.realize.c.Liftable (S.realizeSlot l w f) (S.realizeSlot l' w' f') u := by
  have c := h.covers_eval hf (f.mass_nonneg.trans hb.le) n
  refine AF.Liftable.of_pre ?_ c.liftable S.faithful
    (ha.valid.eval_epic (S.slotOK_ambient l hf) hb)
  rw [sq]
  exact ((S.covers_wire (show Mor n.inN n'.inN from i)).seq
    (h'.covers_eval hf' hw' n')).liftable

/-- Liftability from a shift. Combine with `liftable_of_eval`. -/
theorem liftable_of_rad (ha' : l'.HasSlots) (h : S.HasSlots l) (h' : S.HasSlots l')
    (hf : (S.slots l).OK w f) (hf' : (S.slots l').OK w' f')
    {p p'} (hp : p ∈ t.uses) (hp' : p' ∈ t'.uses)
    {v v'} (hv : w ≤ v) (hv' : w' ≤ v')
    {g : Mor (l.slots.slot v f).obj (l'.slots.slot v' f').obj}
    (sq : u ≫ₐ l'.slots.rad p' w' v' f' = l.slots.rad p w v f ≫ₐ g)
    (lift : S.realize.c.Liftable (S.realizeSlot l v f) (S.realizeSlot l' v' f') g) :
    S.realize.c.Liftable (S.realizeSlot l w f) (S.realizeSlot l' w' f') u := by
  refine AF.Liftable.of_post ?_ (h'.covers_rad hf' hp' hv').liftable S.faithful
    (ha'.valid.rad_monic hp' (S.slotOK_ambient l' hf') hv')
  rw [sq]
  exact (h.covers_rad hf hp hv).liftable.seq lift

end OAI.NumberTheory.Langlands.FundamentalCurve.HStage
