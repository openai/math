module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.JetMap
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
public import OAI.NumberTheory.Langlands.FundamentalCurve.DescendGrade
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.JetCompat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UniqueContinuous
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedSeq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Comparing jet functors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Jet
open scoped Ac

variable [BasedUniqueAPI]

section
variable {R S : Arith} {C : Ac.{0}} {F : AF C R.B} {G : AF C S.B}
    (m n : BasedAddMap F G) {c : Bool} (hf : F.FormGenerates c)
include hf

private theorem cmp_one (hm : m.ContinuousForms) (hn : n.ContinuousForms)
    (eq : ∀ ⦃X⦄ (p : (F.bundle X).Cut), m.cut p = n.cut p) :
    ∃ a : AT m.c n.c, ∀ X, a.app (F.bundle X).obj ≫ₐ (n.ciso X).hom = (m.ciso X).hom := by
  have h : m.Compatible n (AT.id G) := by
    intro X p
    simp [eq]
  obtain ⟨a,_,_,e⟩ := BasedUniqueAPI.additive m n _ hf (fun _ => hm) (fun _ => hn) h
  exact ⟨a, fun X => by rw [e X, AT.id_app, AF.map_aid]; exact Mor.seq_aid _⟩

private theorem cmp_comp {a : AT m.c n.c} {b : AT n.c m.c}
    (e : ∀ X, a.app (F.bundle X).obj ≫ₐ (n.ciso X).hom = (m.ciso X).hom)
    (e' : ∀ X, b.app (F.bundle X).obj ≫ₐ (m.ciso X).hom = (n.ciso X).hom)
    (Y) : a.app Y ≫ₐ b.app Y = aid _ := by
  have k : a.seq b = AT.id _ := by
    refine BasedUniqueAPI.at_ext m.toAddMap m.toAddMap hf (fun X => ?_)
    apply (m.ciso X).hom_monic.cancel.mp
    rw [AT.seq_app, Mor.seq_assoc, e', e, AT.id_app, Mor.aid_seq]
  exact congrArg (fun u => u.app Y) k

theorem compare_ai (hm : m.ContinuousForms) (hn : n.ContinuousForms)
    (eq : ∀ ⦃X⦄ (p : (F.bundle X).Cut), m.cut p = n.cut p) :
    ∃ a : AI m.c n.c, ∀ X, (a.app (F.bundle X).obj).hom ≫ₐ (n.ciso X).hom = (m.ciso X).hom := by
  obtain ⟨a,e⟩ := cmp_one m n hf hm hn eq
  obtain ⟨b,e'⟩ := cmp_one n m hf hn hm (fun _ p => (eq p).symm)
  exact ⟨⟨fun X => ⟨a.app X,b.app X,cmp_comp m n hf e e' X,cmp_comp n m hf e' e X⟩,
    a.natural⟩,e⟩

end


omit [BasedUniqueAPI] in
theorem seq_continuous {R S T : Arith} {m : AddMap R S} {n : AddMap S T} {a b u v r}
    (hm : m.Affine a b) (hn : n.Affine u v)
    (hr : ∀ X, S.rank (m.g X) = r * R.rank X) : (m.seq n).ContinuousForms := by
  apply AddMap.Affine.continuousForms (a := u * a) (b := u * b + v * r)
  intro X
  have e : S.rk (m.c X) = r * R.rk X := (S.rank_iso (m.fiber.app X)).trans (hr _)
  change T.deg (n.c (m.c X)) = _
  rw [hn _, hm _, e]
  ring

namespace HStage

variable {R : Arith} [R.NeutralTensor] {W : WireClass R} {S T : HStage R W}
  {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G}
variable {S' T' : HStage R W} {s : Sample P G} {w : ℝ} {a b a' b' : Profile G} {c : Bool}

theorem HasJet.pre (j : S.HasJet T l s w a b) (j' : S'.HasJet T l s w a b)
    (g : S.F.FormGenerates c) (ts : T.HasSlots l) (ok : (T.slots l).GOK w a b)
    {m : BasedMap S.F S'.F} (hm : S.Over S' m.toBasedTMap) :
    S.JetPre T S' l s m.toBasedTMap w a b := by
  have ma : m.Affine 1 0 := by intro; rw [m.deg_eq]; ring
  have mr : ∀ X, S'.H.rank (m.g X) = 1 * S.H.rank X := fun X => (m.rank_eq X).trans (one_mul _).symm

  obtain ⟨u,e⟩ := compare_ai j.based (m.toBasedAddMap.seq j'.based) g
    j.valid.affine.continuousForms (seq_continuous ma j'.valid.affine mr) (by
      intro X p
      rw [BasedAddMap.seq_cut, j'.based_cut, j.based_cut]
      apply (ts.isometry_realizeGradeCut ok).injective
      rw [j.realize_cut, j'.realize_cut]
      exact congrArg _ (hm p).symm)
  refine ⟨u, fun X => ?_⟩
  specialize e X
  rw [BasedAddMap.seq_ciso] at e
  exact e

def extendCoeff (m : BasedTMap T.F T'.F) {D E} (x : m.Plate D E) :
    BasedAddMap (T.coeff D) (T'.coeff E) where
  toAddMap := m.toAddMap
  iso := {
    app X := isoObj ((m.frame X).tensor x).i
    natural f := ((m.frame_arrow f).tensor x.id).c
  }

omit [BasedUniqueAPI] in
theorem extendCoeff_cut (m : BasedTMap T.F T'.F) {D E} (x : m.Plate D E) {X : W.N}
    (p : ((T.F.bundle X).tensor D).Cut) :
    (extendCoeff m x).cut p = ((m.frame X).tensor x).cut p := rfl


theorem HasJet.post [R.Coherent] (j : S.HasJet T l s w a b) (j' : S.HasJet T' l s w a' b')
    (h : SlotEstimates l s) (sec : (jetSource l).SectionLaws s)
    (hs : S.Horizontal s c) (mc : T.MoveContext T' l)
    (ok : (T.slots l).GOK w a b) (ok' : (T'.slots l).GOK w a' b')
    {m : BasedTMap T.F T'.F} (rank : ∀ X, T'.H.rank (m.g X) = T.H.rank X)
    (aff : ∃ r, m.Affine r 0)
    (ha : T.Moves T' l m a a') (hb : T.Moves T' l m b b') :
    S.JetPost T T' l s m w a b a' b' := by
  let k := extendCoeff m (ha.plate hb mc ok ok')
  obtain ⟨_,ma⟩ := aff
  obtain ⟨u,e⟩ := compare_ai (j.based.seq k) j'.based hs.generates
    (seq_continuous j.valid.affine ma j.valid.rank)
    j'.valid.affine.continuousForms (by
      intro X p
      rw [BasedAddMap.seq_cut, j.based_cut, j'.based_cut]
      exact h.move_cut sec ha hb mc ok ok' rank (hs.core p)
        (j.realize_cut p) (j'.realize_cut p))
  refine ⟨u, fun X => ?_⟩
  specialize e X
  rw [BasedAddMap.seq_ciso] at e
  exact e


def coeffTransform {D E : T.H.Bundle} (f : Mor D.obj E.obj) :
    AT (T.coeff D) (T.coeff E) where
  app X := (T.F.bundle X).obj ◁ₐ f
  natural g :=
    (wr_seq_wl (T.H.obj.map (T.F.map g)) f).trans (wl_seq_wr _ _).symm

variable {v : ℝ}

theorem HasJet.map_of_pull (j : S.HasJet T l s w a b) (j' : S.HasJet T l s v a' b')
    (g : S.F.FormGenerates c)
    (f : Mor ((T.slots l).grade w a b).obj ((T.slots l).grade v a' b').obj)
    (hf : ∀ ⦃X : W.N⦄ (p : (S.F.bundle X).Cut), S.jetCut T l s w a b p ≤
      ((T.F.bundle X).gen ◁ₐ ((T.slots l).grade w a b).map _ f).pull
        (S.jetCut T l s v a' b' p)) :
    S.IsJetMap T l s f (S.jetMap T l s f) := by
  obtain ⟨u,_,_,eq⟩ := BasedUniqueAPI.additive j.based j'.based (coeffTransform f) g
    (fun _ => j.valid.affine.continuousForms) (fun _ => j'.valid.affine.continuousForms) (by
      intro X p
      have h := hf p
      rw [← fiberLeft] at h
      exact Mor.push_le_iff.mpr h)
  exact IsJetMap.jetMap (α := u) eq


theorem HasJet.res (j : S.HasJet T l s w a b) (j' : S.HasJet T l s w a' b')
    (h : SlotEstimates l s) (hs : S.Horizontal s c) (st : T.HasSlots l)
    (ok : (T.slots l).GOK w a b) (ok' : (T.slots l).GOK w a' b') (x : a' ≤ a) (y : b' ≤ b) :
    S.IsJetMap T l s ((T.slots l).gres w a b a' b') (S.jetRes T l s w a b a' b') := by
  apply j.map_of_pull j' hs.generates
  intro X p
  have k : (st.plate ok).Arrow (st.plate ok') ((T.slots l).gres w a b a' b')
      (l.slots.gres w a b a' b') := (st.covers_gres h.ambient ok ok' x y).eq
  rw [← ((T.realize.frame X).tensor (st.plate ok)).le_iff T.realize.rank_eq, k.lpull,
    st.plate_cut, st.plate_cut, j.realize_cut, j'.realize_cut]
  exact h.grade_res (T.gok_ambient l ok) (hs.core p) (T.gok_ambient l ok') x y


theorem HasJet.rad (j : S.HasJet T l s w a b) (j' : S.HasJet T l s v a b)
    (h : SlotEstimates l s) (hs : S.Horizontal s c) (st : T.HasSlots l)
    (ok : (T.slots l).GOK w a b) {p} (hp : p ∈ t.uses) (le : w ≤ v) :
    S.IsJetMap T l s ((T.slots l).grad p w v a b) (S.jetRad T l s p w v a b) := by
  apply j.map_of_pull j' hs.generates
  intro X q
  have ok' := st.valid.toValid.gmono ok le
  have k : (st.plate ok).Arrow (st.plate ok') ((T.slots l).grad p w v a b)
      (l.slots.grad p w v a b) := (st.covers_grad h.ambient hp ok le).eq
  rw [← ((T.realize.frame X).tensor (st.plate ok)).le_iff T.realize.rank_eq, k.lpull,
    st.plate_cut, st.plate_cut, j.realize_cut, j'.realize_cut]
  exact (h.grade_rad (T.gok_ambient l ok) (hs.core q) hp le).ge

omit [BasedUniqueAPI] in
theorem HasJet.cut_same (j : S.HasJet T l s w a b) (j' : S.HasJet T l s w a' b)
    (h : SlotEstimates l s) (st : T.HasSlots l)
    (ok : (T.slots l).GOK w a b) (ok' : (T.slots l).GOK w a' b) (x : a' ≤ a)
    {X : W.N} (p : (S.F.bundle X).Cut) :
    ((T.F.bundle X).gen ◁ₐ ((T.slots l).grade w a b).map _
      ((T.slots l).gres w a b a' b)).pull (S.jetCut T l s w a' b p) =
      S.jetCut T l s w a b p := by
  have k : (st.plate ok).Arrow (st.plate ok') ((T.slots l).gres w a b a' b)
      (l.slots.gres w a b a' b) := (st.covers_gres h.ambient ok ok' x le_rfl).eq
  apply (((T.realize.frame X).tensor (st.plate ok)).isometry T.realize.rank_eq).injective
  rw [k.lpull, st.plate_cut, st.plate_cut, j.realize_cut, j'.realize_cut]
  exact h.grade_same (T.gok_ambient l ok) (T.gok_ambient l ok') x

end HStage
end OAI.NumberTheory.Langlands.FundamentalCurve
