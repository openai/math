module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Roof.Common
public import OAI.NumberTheory.Langlands.Transverse.StableScope
public import OAI.NumberTheory.Langlands.AFSq
public import OAI.NumberTheory.Langlands.Mor.SatMono
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.WireSquare.ModelTI
import OAI.NumberTheory.Langlands.SegmentSat

/-! Supply the common categories. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Roof

open ArithmeticIntersections Arith FundamentalCurve Tower Vertical WireSys
open scoped Ac

/-- Segment means this very interval presentation arises from a saturated
span of bundles. Refines the interval criterion from
`../../ArithmeticIntersections/Arith/Bundle/IntervalBundle`. -/
public theorem segment_criterion {R : Arith} (A B : R.Bundle) (q : Sq A.gen B.gen) :
    A.form.Segment B.form q ↔
      ∃ (C : R.Bundle) (i : Mor C.obj A.obj) (p : Mor C.obj B.obj),
        i.SatMono ∧ p.Epic ∧
          ∃ hi hp, Sq.span (C.map A i) (C.map B p) hi hp = q := by
  constructor
  · intro h
    have hr := (A.rational_form _).mp (Form.d_ne_bot.mp h.hi)
    obtain ⟨i,ei,hi⟩ := (Bundle.segment_mono_iff ..).mp hr.segment_incl
    obtain ⟨p,ep,hp⟩ := (Bundle.segment_epi_iff hr.subbundle B q.proj_epic).mp
      (hr.segment_incl.seq_iff.mp (by rw [Sq.mono_seq_epi, q.span_proj]; exact h))
    refine ⟨hr.subbundle,i,p,hi,hp,?_⟩
    rw [ei,ep]
    exact ⟨_,_,q.span_proj⟩
  · rintro ⟨C,i,p,s,e,hi,hp,rfl⟩
    rw [← Sq.mono_seq_epi]
    exact ((C.segment_map_mono A i hi).mpr s).seq ((C.segment_map_epi B p hp).mpr e)

/-- Interval compatibility: a saturated bundle-interval presentation
gives a presentation in the rational category with exactly that
generic presentation. -/
public theorem segment_fraction {R : Arith} (A B : R.Bundle) {q : Sq A.gen B.gen}
    (h : A.form.Segment B.form q) :
    ∃ r : Sq A.inRat B.inRat, rat_exact.sq r = q := by
  obtain ⟨C,i,p,-,-,hi,hp,rfl⟩ := (segment_criterion ..).mp h
  refine ⟨Sq.span (C.rat_map A i).arrow (C.rat_map B p).arrow
    (rat_faithful.of_map_monic hi) (rat_faithful.of_map_epic hp), ?_⟩
  rw [rat_exact.sq_span]; rfl

theorem fraction_density {N : Ac.{0}} [Tensor N] {R : Arith} {F : TFun N R.B}
    (h : F.FormGenerates false) : (fractions F).wire.SubquotDense := by
  intro A
  let b : R.Bundle := A
  obtain ⟨X,q,k⟩ := h.interval b.form
  obtain ⟨r,-⟩ := segment_fraction _ _ k
  exact ⟨X,_,r.hi.incl,r.proj,r.hi.incl_monic,r.proj_epic⟩

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {D : Family T}
  {J : Type} [Finite J] {o : J} {L : T.Level}

/-- Identify generic scenes. -/
theorem ambient [HasWireExtensions.{0}] (d : D.Good) (i : J) :
    Nonempty (Listen D o L i) := by
  let e := (V D i L).emb
  let g := (V D o L).emb
  have same {X} (p : (T.prod J).pred X) : (∃ a, e a = p) ↔ (∃ b, g b = p) :=
    ((d.scene i L .bare).good.shows p).trans ((d.scene o L .bare).good.shows p).symm
  have le : e.range ≤ g.range := fun _ p => (same p).mp
  have dense (j : J) : (world (V D j L).F).wire.SubquotDense :=
    (d.scene j L .bare).good.generates.generic
  obtain ⟨s,k⟩ := WireSquare.exists_cut (dense i) (a := (world (V D o L).F).wire)
    (e.liftThrough g le)
  have read {X} (p : ((V D i L).bundle X).Cut) : g (s.cut p) = e p := by
    rw [k]
    exact e.app_liftThrough _ _ _
  have onto : s.cut.Surjective := by
    intro X p
    obtain ⟨q,hq⟩ := (same _).mpr ⟨p,rfl⟩
    exact ⟨q,g.injective ((read q).trans hq)⟩
  exact ⟨s,read,onto,WireSquare.isEquiv (dense _) (dense _) onto⟩

open Transverse

theorem stable [T.ProductLaws] (t : StableScope (len B.R.N))
    {l : ∀ i, Listen D o L i} (P : Venue l) (U : P.C) :
    ∃ W, len B.R.N W = 1 ∧ ∃ X, Nonempty (IsoA (U ⊗ₒ P.wire W) (P.wire X)) := by
  have h := Request.complement P.wire (Venue.length P) (P.dense U)
    (aid U) (Mor.IsIso.aid _).epic
  obtain ⟨W,hW,k⟩ := t Unit (fun _ => _) (fun _ => h)
  exact ⟨W,hW,(k ()).2⟩

public theorem common [HasWireExtensions.{0}] [HasWireRealizations.{0}] [T.ProductLaws]
    (t : StableScope (len B.R.N)) (u : ∀ L : T.Level, (H L).Valid false) (d : D.Good) :
    Common D := by
  intro J _ o L
  refine ⟨ambient d, fun _ => plaza_nonempty _, stable t, ?_⟩
  intro l P j f h access
  let s i := deposit (f i) (h i)
  have square (i) : (l i).way.cut.comp (s i).cut = (l o).way.cut.comp (s o).cut := by
    apply Emb.ext
    intro X p
    simp only [Listen.way, WireSquare.seq_cut, s, Emb.comp_app, deposit_cut]
    apply (V D o L).emb.injective
    obtain ⟨q,e⟩ := (u L).full ((forget _).cut p)
    rw [← e]
    exact ((l i).read _).trans ((access i q).trans (((l o).read _).trans (access o q)).symm)
  obtain ⟨g,-,k⟩ := P.lift (fraction_density (u L).generates) s _ square
  exact ⟨g,k⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Roof
