module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.SegmentBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
public import OAI.NumberTheory.Langlands.ProtoSaturation
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Saturated subquotients in the arithmetic category
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace Sq

variable {C : Ac} [Abel C] {X Y Z : C}

theorem mono_seq_epi {f : Mor Y X} {g : Mor Y Z} (hf : f.Monic) (hg : g.Epic) :
    (mono f hf).seq (epi g hg) = span f g hf hg := by
  ext
  simp [seq_has, span_has]

theorem epi_seq_epi {f : Mor X Y} {g : Mor Y Z} (hf : f.Epic) (hg : g.Epic) :
    (epi f hf).seq (epi g hg) = epi _ (hf.seq hg) := by
  ext
  simp [seq_has]

theorem epi_eq {f g : Mor X Y} (hf : f.Epic) (hg : g.Epic) (h : f = g) :
    epi f hf = epi g hg := by cases h; rfl

theorem mono_eq {f g : Mor X Y} (hf : f.Monic) (hg : g.Monic) (h : f = g) :
    mono f hf = mono g hg := by cases h; rfl

end Sq

namespace ArithmeticIntersections.Arith

variable {R : Arith}

namespace Bundle

variable (A B C : R.Bundle)

theorem strict_form_iff (f : Mor A.obj B.obj) :
    R.protoAdd.Strict A.form B.form (A.map B f) ↔
      IsBundle f.range.quot := by
  have he : A.deg = R.deg f.range.obj + R.deg f.ker.obj :=
    (R.deg_exact f.short_factor).trans (add_comm ..)
  have hr := A.rational_range B f
  have hu := A.fiber_range B f
  constructor

  · intro h
    have hd : A.form.d ⊤ = B.form.d (A.map B f).range + A.form.d (A.map B f).ker :=
      h.total
    rw [d_form, d_form, d_form, d_top, (A.isSat_ker B f).d_eq, he, hr.d_eq,
      ← EReal.coe_add, EReal.coe_eq_coe_iff] at hd
    have heq : f.range = B.sat (A.map B f).range :=
      B.eq_sat_of_d_le hu (by rw [hr.d_eq, add_right_cancel hd])
    rw [heq]
    exact hr.isSat.2
  · intro h
    have hs : B.IsSat (A.map B f).range f.range := ⟨hu,h⟩
    refine ⟨?_, ?_⟩
    · rw [Form.intg, integral_form]; exact integral_map ..
    · change A.form.d ⊤ = B.form.d _ + A.form.d _
      rw [d_form, d_form, d_form, d_top, hs.d_eq, (A.isSat_ker B f).d_eq, he, EReal.coe_add]

theorem segment_map_mono (f : Mor A.obj B.obj) (hf : (A.map B f).Monic) :
    B.form.Segment A.form (.mono _ hf) ↔ f.SatMono := by
  rw [Form.segment_iff_sat, ProtoAdd.sat_mono, A.strict_form_iff]
  exact ⟨fun h => ⟨(A.monic_map_iff B f).mp hf,h⟩, fun h => h.bundle⟩

theorem segment_map_epi (f : Mor A.obj B.obj) (hf : (A.map B f).Epic) :
    A.form.Segment B.form (.epi _ hf) ↔ f.Epic := by
  rw [Form.segment_iff_sat, ProtoAdd.sat_epi, A.strict_form_iff]
  constructor

  · intro h
    have hs : B.IsSat ⊤ f.range := ⟨(A.fiber_range B f).trans hf.range,h⟩
    exact Mor.epic_iff_range.mpr (hs.sat_eq.symm.trans B.sat_top)
  · intro h
    rw [h.range, ← B.sat_top]
    exact B.rational_top.isSat.2

theorem segment_mono_iff {i : Mor A.gen B.gen} (hi : i.Monic) :
    B.form.Segment A.form (.mono i hi) ↔ ∃ f, A.map B f = i ∧ f.SatMono := by
  constructor
  · intro h
    have hs := (R.protoAdd.sat_mono _ _ hi).mp h.sat
    obtain ⟨f, rfl⟩ := (integral_form ..).mp ((Form.intg ..).mp hs.intg)
    exact ⟨f,rfl,(segment_map_mono ..).mp h⟩
  · rintro ⟨f,rfl,h⟩; exact (segment_map_mono ..).mpr h

theorem segment_epi_iff {p : Mor A.gen B.gen} (hp : p.Epic) :
    A.form.Segment B.form (.epi p hp) ↔ ∃ g, A.map B g = p ∧ g.Epic := by
  constructor
  · intro h
    have hs := (R.protoAdd.sat_epi _ _ hp).mp h.sat
    obtain ⟨g, rfl⟩ := (integral_form ..).mp ((Form.intg ..).mp hs.intg)
    exact ⟨g,rfl,(segment_map_epi ..).mp h⟩
  · rintro ⟨g,rfl,h⟩; exact (segment_map_epi ..).mpr h

theorem short_iff_segment (f : Mor A.obj B.obj) (g : Mor B.obj C.obj)
    (h : ShortExactA (A.map B f) (B.map C g)) :
    ShortExactA f g ↔ B.form.Segment A.form (.mono _ h.monic) ∧

      B.form.Segment C.form (.epi _ h.epic) := by
  rw [segment_map_mono, segment_map_epi]
  refine ⟨fun H => ⟨A.satMono_of_short B C H,H.epic⟩, ?_⟩
  rintro ⟨hf,hg⟩
  refine ⟨hf.monic, ExactA.iff_range.mpr ?_, hg⟩
  rw [← (A.isSat_range B hf).sat_eq, h.exact.range, B.sat_ker]

theorem ses_iff_segment {i : Mor A.gen B.gen} {p : Mor B.gen C.gen}
    (h : ShortExactA i p) :
    SES A B C i p ↔ B.form.Segment A.form (.mono _ h.monic) ∧
      B.form.Segment C.form (.epi _ h.epic) := by
  constructor
  · rintro ⟨f,g,rfl,rfl,H⟩
    exact (short_iff_segment A B C f g h).mp H
  · intro H
    obtain ⟨f,rfl,-⟩ := (segment_mono_iff ..).mp H.1
    obtain ⟨g,rfl,-⟩ := (segment_epi_iff ..).mp H.2
    exact ⟨f,g,rfl,rfl,(short_iff_segment A B C f g h).mpr H⟩

variable {A} {U : A.Cut}

theorem Rational.segment_incl (h : A.Rational U) :
    A.form.Segment h.subbundle.form (.mono U.incl U.incl_monic) :=
  ((ses_iff_segment _ _ _ U.short).mp h.ses).1

theorem Rational.segment_proj (h : A.Rational U) :
    A.form.Segment h.quotBundle.form (.epi U.proj U.proj_epic) :=
  ((ses_iff_segment _ _ _ U.short).mp h.ses).2

theorem exists_epi_segment {Y : R.G} (p : Mor A.gen Y) (hp : p.Epic)
    (hr : A.Rational p.ker) :
    ∃ M, A.form.Segment M (.epi p hp) := by
  let e := p.ker.proj_epic.iso hp p.ker.ker_proj
  have h := hr.segment_proj.seq (hr.quotBundle.form.segment_reframe e)
  rw [Sq.epi_seq_epi, Sq.epi_eq _ hp (Mor.Epic.iso_hom ..)] at h
  exact ⟨_, h⟩

end Bundle

theorem Form.exists_segment {X Y : R.G} (L : Form X) (q : Sq X Y)
    (hl : L.d q.lo ≠ ⊥) (hh : L.d q.hi ≠ ⊥) :
    ∃ M, L.Segment M q := by
  have hr := L.rep.d_ne_bot.mp hh
  have ht : hr.subbundle.Rational q.proj.ker := by
    rw [q.ker_proj, ← hr.subbundle_map]
    exact (L.rep.d_ne_bot.mp hl).pull _ _
  obtain ⟨M,h⟩ := Bundle.exists_epi_segment (A := hr.subbundle) q.proj q.proj_epic ht
  have hs := hr.segment_incl.seq h
  rw [Sq.mono_seq_epi, q.span_proj, L.form_rep] at hs
  exact ⟨_, hs⟩

theorem saturated_protoAdd (R : Arith) : R.protoAdd.Saturated := by
  intro X Y L q hl hh
  obtain ⟨M,h⟩ := Form.exists_segment L q hl hh
  exact ⟨M,h.sat⟩

end ArithmeticIntersections.Arith
end OAI.NumberTheory.Langlands
