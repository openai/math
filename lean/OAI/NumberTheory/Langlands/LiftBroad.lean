module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.LiftArrows
public import OAI.NumberTheory.Langlands.SlotsSetup
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.GradeColumn
import OAI.NumberTheory.Langlands.ColumnLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Broad-width lift implies a coherent system of lifted slots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.HStage

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} [R.NeutralTensor] {W : WireClass R} {S T : HStage R W}
  {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G}

variable (S l)

/-- Lifted bundles. -/
structure Family where
  b : ℝ → Profile G → S.H.Bundle
  i (w f) : Mor (S.realize.c (b w f).obj) (l.slots.slot w f).obj

variable {S l}

theorem SlotOK.up (ha : l.HasSlots) {u w f} (hf : S.SlotOK l u f) (le : u ≤ w) :
    S.SlotOK l w f :=
  ⟨ha.valid.mono hf.toSlotOK le,hf.scope⟩

namespace Family

variable (D : S.Family l)

structure Broad : Prop where
  eval {w f} : S.SlotOK l w f → f.mass < w → ∀ n : W.OK (t.T w),
    S.realize.c.Liftable (S.realize.ciso n.inN).hom (D.i w f) (l.eval w f)

structure Complete : Prop where
  iso {w f} : S.SlotOK l w f → (D.i w f).IsIso
  eval {w f} : S.SlotOK l w f → 0 ≤ w → ∀ n : W.OK (t.T w),
    S.realize.c.Liftable (S.realize.ciso n.inN).hom (D.i w f) (l.eval w f)
  rad {u w f p} : S.SlotOK l u f → u ≤ w → p ∈ t.uses →
    S.realize.c.Liftable (D.i u f) (D.i w f) (l.slots.rad p u w f)
  res {w f g} : S.SlotOK l w f → S.SlotOK l w g → g ≤ f →
    S.realize.c.Liftable (D.i w f) (D.i w g) (l.slots.res w f g)

variable {D}

private theorem high (f : Profile G) (u : ℝ) : ∃ w, f.mass < w ∧ u ≤ w :=
  ⟨max (f.mass + 1) u,lt_max_of_lt_left (lt_add_one _),le_max_right ..⟩

theorem Broad.complete (h : D.Broad) (ha : l.HasSlots) (ht : W.HasTape t) :
    ∃ E : S.Family l, E.Complete := by
  have a := ha.valid
  obtain ⟨p,hp⟩ := a.infinite.nonempty
  obtain ⟨q,hq,n⟩ := a.infinite.exists_notMem_finset {p}
  have ex (u f) (hf : S.SlotOK l u f) :
      ∃ (B : S.H.Bundle) (i : Mor (S.realize.c B.obj) (l.slots.slot u f).obj), i.IsIso ∧
        ∀ ⦃r w⦄, f.mass < w → u ≤ w → r ∈ t.uses →
        S.realize.c.Liftable i (D.i w f) (l.slots.rad r u w f) := by
    obtain ⟨X,j,hX,hj,e⟩ := (a.regular f).lift
      (fun _ _ hx => a.mono hx) S.realize.exactC S.faithful hp hq (by simpa [eq_comm] using n)
      (K := IsBundle) (fun hX f => by infer_instance)
      (X := fun w => (D.b w f).obj) (fun w => D.i w f) f.mass
      (fun _ _ _ => by infer_instance)
      (by
        intro v w r hv bv le hr
        have hw := a.mono hv le
        have nv := f.mass_nonneg.trans bv.le
        refine AF.Liftable.of_pre ?_ (h.eval ⟨hv,hf.scope⟩ bv (ht nv)) S.faithful (a.eval_epic hv bv)
        change S.realize.c.Liftable _ _ (l.eval v f ≫ₐ l.slots.rad r v w f)
        rw [a.eval_rad hr hv nv le]
        exact (S.covers_wire (X := (ht nv).inN) (Y := (ht (nv.trans le)).inN)
          (t.radT r v w)).liftable.seq (h.eval ⟨hw,hf.scope⟩ (bv.trans_le le) _))
      hf.toSlotOK
    exact ⟨.of X,j,hj,@e⟩
  let : Nonempty S.H.Bundle := ⟨0⟩
  choose! b i hi e using ex
  refine ⟨⟨b,i⟩,fun hf => hi _ _ hf,?_,?_,?_⟩
  · intro u f hf hu n
    obtain ⟨w,bw,le⟩ := high f u
    refine AF.Liftable.of_post ?_ (e _ _ hf bw le hp) S.faithful (a.rad_monic hp hf.toSlotOK le)
    rw [a.eval_rad hp hf.toSlotOK hu le]
    exact (S.covers_wire (X := n.inN) (Y := (ht (hu.trans le)).inN) (t.radT p u w)).liftable.seq
      (h.eval (hf.up ha le) bw _)
  · intro u v f r hf huv hr
    obtain ⟨w,bw,le⟩ := high f v
    have hg := hf.up ha huv
    refine AF.Liftable.of_post ?_ (e _ _ hg bw le hr) S.faithful (a.rad_monic hr hg.toSlotOK le)
    rw [a.rad_trans hr hf.toSlotOK huv le]
    exact e _ _ hf bw (huv.trans le) hr
  · intro u f g hf hg hle
    obtain ⟨w,bw,le⟩ := high f u
    have nw := f.mass_nonneg.trans bw.le
    have bg := (Profile.mass_le_mass hle).trans_lt bw
    have f' := hf.up ha le
    have g' := hg.up ha le
    refine AF.Liftable.of_post ?_ (e _ _ hg bg le hp) S.faithful (a.rad_monic hp hg.toSlotOK le)
    rw [← a.rad_res hp ⟨hg.toSlotOK,hf.toSlotOK,hle⟩ le]
    refine (e _ _ hf bw le hp).seq (AF.Liftable.of_pre ?_
      (h.eval f' bw (ht nw)) S.faithful (a.eval_epic f'.toSlotOK bw))
    rw [a.eval_res ⟨g'.toSlotOK,f'.toSlotOK,hle⟩ nw]
    exact h.eval g' bg _

def data (D : S.Family l) : S.SlotData l where
  raw := ⟨S.SlotOK l,t.mult,t.uses,D.b,
    fun w f g => S.realize.c.liftArrow (D.i w f) (D.i w g) (l.slots.res w f g),
    fun p u w f => S.realize.c.liftArrow (D.i u f) (D.i w f) (l.slots.rad p u w f)⟩
  eval w f n := S.realize.c.liftArrow (S.realize.ciso n.inN).hom (D.i w f) (l.eval w f)
  compare := D.i

theorem Complete.valid (h : D.Complete) (ha : l.HasSlots) (hz : S.SlotScope l 0) :
    D.data.Valid := by
  have a := ha.valid
  have lift_rad {u w f p} (hf : S.SlotOK l u f) (le : u ≤ w) (hp : p ∈ t.uses) :
      S.realize.c.Covers (D.i u f) (D.i w f) (D.data.slots.rad p u w f)
        (l.slots.rad p u w f) := (h.rad hf le hp).covers
  have deg {w f} (hf : S.SlotOK l w f) : (D.b w f).deg = (l.slots.slot w f).deg :=
    (S.realize.deg_eq _).symm.trans (R.deg_iso (h.iso hf).iso)
  refine ⟨?_, fun hf => h.iso hf, fun n hf hw => (h.eval hf hw n).covers.eq,
    fun hg => (h.res hg.right hg.left hg.le).covers.eq,
    fun hp hf le => (lift_rad hf le hp).eq⟩
  constructor <;> dsimp only [data,SlotData.slots]
  · exact a.mult_pos
  · exact a.infinite
  · exact fun hf => hf.up ha
  · exact fun w => ⟨a.zero w,hz⟩
  · intro w f hf
    rw [Bundle.rank_eq_rk]
    exact (S.realize.rank_eq _).symm.trans ((R.rank_iso (S.realize.fiber.app _)).symm.trans
      ((R.rk_iso (h.iso hf).iso).trans
        (((l.slots.slot _ _).rank_eq_rk).symm.trans (a.rank hf.toSlotOK))))
  · intro u w f hf le
    rw [deg hf, deg (hf.up ha le)]
    exact a.deg hf.toSlotOK le
  · exact fun hf => (h.res hf hf le_rfl).covers.congr (.refl (h.iso hf)) S.faithful
      (a.res_self hf.toSlotOK)
  · rintro w x y z ⟨hx,hy,p⟩ ⟨-,hz,q⟩
    dsimp only at hx hy hz
    exact ((h.res hz hy q).covers.seq (h.res hy hx p).covers).congr
      (h.res hz hx (p.trans q)).covers S.faithful
      (a.res_trans ⟨hx.toSlotOK,hy.toSlotOK,p⟩ ⟨hy.toSlotOK,hz.toSlotOK,q⟩)
  · rintro w x y ⟨hx,hy,p⟩
    dsimp only at hx hy
    exact (h.res hy hx p).covers.epic S.faithful (a.res_epic ⟨hx.toSlotOK,hy.toSlotOK,p⟩)
  · exact fun hp hf => (lift_rad hf le_rfl hp).congr (.refl (h.iso hf)) S.faithful
      (a.rad_self hp hf.toSlotOK)
  · exact fun hp hf le g =>
      ((lift_rad hf le hp).seq (lift_rad (hf.up ha le) g hp)).congr
        (lift_rad hf (le.trans g) hp) S.faithful (a.rad_trans hp hf.toSlotOK le g)
  · intro p q u v v' w f hp hq hf x y e
    exact ((lift_rad hf x hp).seq (lift_rad (hf.up ha x) (by linarith) hq)).congr
      ((lift_rad hf y hq).seq (lift_rad (hf.up ha y) (by linarith) hp))
      S.faithful (a.rad_comm hp hq hf.toSlotOK x y e)
  · exact fun hp hf le => (lift_rad hf le hp).monic S.faithful (a.rad_monic hp hf.toSlotOK le)
  · rintro p u w x y hp ⟨hx,hy,q⟩ le
    dsimp only at hx hy
    exact ((lift_rad hy le hp).seq (h.res (hy.up ha le) (hx.up ha le) q).covers).congr
      ((h.res hy hx q).covers.seq (lift_rad hx le hp)) S.faithful
      (a.rad_res hp ⟨hx.toSlotOK,hy.toSlotOK,q⟩ le)
  · intro p q u v v' w f hp hq n hf x y e
    exact ((lift_rad hf x hp).bip_lift (lift_rad hf y hq)).short
      ((lift_rad (hf.up ha x) (by linarith) hq).bip_desc (lift_rad (hf.up ha y)
        (by linarith) hp).neg)
      S.faithful (a.square hp hq n hf.toSlotOK x y e)

end Family
end OAI.NumberTheory.Langlands.FundamentalCurve.HStage

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedAddMap
open scoped Ac

variable {C : Ac} {R R' : Arith} {F : AF C R.B} {F' : AF C R'.B}
    (m : BasedAddMap F F') {X : C} {Y : R.C} {Y' : R'.C}
    {p : Mor (F.bundle X).obj Y} {q : Mor (F'.bundle X).obj Y'}

theorem kernel_image {i} (h : m.c.Covers (m.ciso X).hom i p q) :
    m.sub p.ker = q.ker := by
  rw [sub, m.exactC.sub_ker, ← h.tgt.monic.ker_seq, h.eq,
    Mor.ker_seq,(m.ciso X).hom_epic.push_pull]

theorem covers_quotient (hp : p.Epic) (hq : q.Epic) (k : m.sub p.ker = q.ker) :
    ∃ i, m.c.Covers (m.ciso X).hom i p q := by
  have e : (m.c.map p).ker = ((m.ciso X).hom ≫ₐ q).ker := by
    rw [Mor.ker_seq,← k,sub,(m.ciso X).hom_monic.pull_push,m.exactC.sub_ker]
  let i := (m.exactC.map_epic hp).iso ((m.ciso X).hom_epic.seq hq) e
  exact ⟨i.hom,(m.ciso X).hom_isIso,i.hom_isIso,Mor.Epic.iso_hom ..⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedAddMap

namespace OAI.NumberTheory.Langlands.FundamentalCurve.HStage
open ArithmeticIntersections Arith
open scoped Ac
variable {R : Arith} [R.NeutralTensor] {W : WireClass R} {S T : HStage R W}
  {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G}

/-- Obtain the slot lift assuming descent of evaluation kernels on the nose. -/
theorem liftSlots (ha : l.HasSlots) (ht : W.HasTape t) (hz : S.SlotScope l 0)
    (desc : ∀ w f, S.SlotOK l w f → f.mass < w → ∀ n : W.OK (t.T w),
      ∃ U : Sb (S.F.bundle n.inN).obj, IsBundle U.quot ∧ S.realize.sub U = (l.eval w f).ker) :
    S.HasSlots l := by
  have ex (w f) (hf : S.SlotOK l w f) (bw : f.mass < w) :
      ∃ (B : S.H.Bundle) (i : Mor (S.realize.c B.obj) (l.slots.slot w f).obj),
        ∀ n : W.OK (t.T w), S.realize.c.Liftable (S.realize.ciso n.inN).hom i (l.eval w f) := by
    have n := ht (f.mass_nonneg.trans bw.le)
    obtain ⟨U,hU,e⟩ := desc w f hf bw n
    obtain ⟨i,hi⟩ := S.realize.covers_quotient U.proj_epic (ha.valid.eval_epic hf.toSlotOK bw)
      (by rw [U.ker_proj]; exact e)
    exact ⟨.of U.quot,i,fun _ => hi.liftable⟩
  let : Nonempty S.H.Bundle := ⟨0⟩
  choose! b i h using ex
  have h' : Family.Broad (S := S) (l := l) ⟨b,i⟩ := ⟨fun hf => h _ _ hf⟩
  obtain ⟨D,hD⟩ := h'.complete ha ht
  exact ⟨D.data,hD.valid ha hz⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.HStage
