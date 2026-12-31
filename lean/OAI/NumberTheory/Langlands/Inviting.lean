module

public import OAI.NumberTheory.Langlands.WireSys.Sub.IsInclusion.Inclusion
public import OAI.NumberTheory.Langlands.EquivDefs
import OAI.NumberTheory.Langlands.ResolutionLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Forms
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SquareProof
import OAI.NumberTheory.Langlands.AF.DensityFull
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful

/-! # From a resolution into another resolution over identical wires -/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open ArithmeticIntersections Arith

private lemma sq_all {A B : Ac} [Abel A] [Abel B] {F : AF A B} (e : F.IsEquiv)
    (h : F.Exact) {X Y : A} (q : Sq (F X) (F Y)) :
    ∃ s, h.sq s = q := by
  obtain ⟨Z,⟨u⟩⟩ := e.essSurj q.hi.obj
  obtain ⟨i,hi⟩ := e.full (u.hom ≫ₐ q.hi.incl)
  obtain ⟨p,hp⟩ := e.full (u.hom ≫ₐ q.proj)
  have mi := e.faithful.of_map_monic (f := i)
    (by rw [hi]; exact u.hom_monic.seq q.hi.incl_monic)
  have ep := e.faithful.of_map_epic (f := p)
    (by rw [hp]; exact u.hom_epic.seq q.proj_epic)
  refine ⟨.span i p mi ep, ?_⟩
  rw [h.sq_span]
  refine Eq.trans ?_ q.span_proj
  rw [← Sq.rel_inj]
  change (bip.lift _ _).range = (bip.lift _ _).range
  rw [hi,hp, ← bip.seq_lift, u.hom_epic.range_seq]

namespace ArithmeticIntersections.Arith.Map

variable {R S : Arith} {m : Map R S}

lemma CutExact.interval_back (v : m.CutExact) (e : m.g.IsEquiv)
    {X Y : R.G} {L : Form X} {M : Form (m.g Y)}
    (h : (m.form L).Interval M) : ∃ N, m.form N = M := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨s,rfl⟩ := sq_all e m.exactG q
  have ed U : (m.form L).d (m.g.sub U) = L.d U := by
    rw [AddMap.form,Bundle.d_form,v,← Bundle.d_form,L.form_rep]
  obtain ⟨N,h⟩ := L.exists_segment s
    (by rw [← ed,← m.exactG.sq_lo]; exact hq.lo)
    (by rw [← ed,← m.exactG.sq_hi]; exact hq.hi)
  exact ⟨N,(m.segment h).unique hq⟩

end ArithmeticIntersections.Arith.Map

namespace WireSys.Sub.IsInclusion

variable {R : Arith} [R.NeutralTensor] {U : R.wires.Sub} {c d : Bool}
variable {m : BasedMap (U.horiz c).F (U.horiz d).F}
variable (h : U.IsInclusion U m) (v : (U.horiz c).Valid c) (w : (U.horiz d).Valid d)
include h v w

lemma equiv : m.g.IsEquiv := by
  refine v.generates.generic.isEquiv m.exactG (fun X => ⟨?_,?_⟩)
    (w.generates.generic.of_iso m.gAI.symm)
  · exact m.faithfulG.sub_injective
  · intro S
    obtain ⟨p,hp⟩ := w.full ((m.giso X).hom.push S)
    refine ⟨(U.horiz c).cut p,(m.giso X).hom_monic.push_injective ?_⟩
    exact (h.cut p).trans hp

lemma dense_forms (me : m.CutExact) (Y) :
    DenseRange (fun L : Form Y => m.form L) := by
  apply (w.generates.dense (m.g Y)).mono
  rintro M ⟨X,hX⟩
  exact me.interval_back (h.equiv v w)
    (L := ((U.horiz c).bundle X).form)
    (by
      rw [m.form_bundle]
      refine (Form.interval_reframe _ (m.giso X)).trans ?_
      rwa [m.reframe_giso])

end WireSys.Sub.IsInclusion
end OAI.NumberTheory.Langlands
