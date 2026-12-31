module

public import OAI.NumberTheory.Langlands.CellPressure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
The mask space in fact queries sections of the corresponding input.
This turns mesh pressure candidates into masks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open CategoryTheory.Langlands

open ArithmeticIntersections Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R]

open Arith

variable {B E : R.Bundle} {X C : B.Cut} {J : E.Cut}

omit [Arith.Compatible R] in
lemma exists_projection (hB : B.Neutral) (hC : B.Clear C) :
    ∃ D : R.Bundle, D.Neutral ∧ ∃ f : Mor B.gen D.gen, f.Epic ∧ f.ker = C ∧ B.Integral D f := by
  change B.d C = 0 at hC
  have hr : B.Rational C := Bundle.d_ne_bot.mp (by rw [hC]; simp)
  rw [hr.d_eq] at hC
  have h := hB.obj.quot (B.sat C) (by exact_mod_cast hC)
  let := h.isBundle
  let D := Bundle.of (B.sat C).quot
  refine ⟨D, Bundle.neutral_iff.mpr h, _, B.epic_map D (B.sat C).proj_epic, ?_, B.integral_map ..⟩
  rw [← Bundle.fiber_ker, Sb.ker_proj, hr.fiber_sat]

omit [Arith.Compatible R] in
lemma boxPlus_ker {U V W : R.G} {f : Mor U V} (hf : f.Epic) (Z : Sb W) :
    f.ker.boxPlus Z = (f ▷ₐ W).pull ((tLeft V).sub Z) := by
  have e : (f ▷ₐ W).push ((tLeft U).sub Z) = (tLeft V).sub Z := by
    rw [← Sb.top_tensor, Sb.push_tensor, Mor.push_top, hf.range, Mor.aid_push, Sb.top_tensor]
  rw [Sb.boxPlus, ← e, Mor.pull_push, (tRight_exact _).sub_ker, sup_comm]
  rfl

namespace Valid

variable {t : VTape R G} (h : t.Valid)
include h

lemma core_boxPlus (hB : B.Neutral) (hE : E.Neutral) (hX : t.s.Core B X) (hJ : t.s.Core E J) :
    t.s.Core (B.tensor E) (X.boxPlus J) :=
  h.act.core_sup (h.act.core_tRight hX hE) (h.act.core_tLeft hJ hB)

variable {w : ℝ}

lemma sections_boxPlus (hw : 0 ≤ w) (hB : B.Neutral) (hE : E.Neutral) (hC : B.Clear C)
    (hJ : t.s.Core E J) :
    t.k.sections t.s w (B.tensor E) (C.boxPlus J) =
      (tAssoc ..).hom.pull (C.boxPlus (t.k.sections t.s w E J)) := by
  obtain ⟨D, hD, f, hf, rfl, hi⟩ := exists_projection hB hC
  rw [boxPlus_ker hf, boxPlus_ker hf,
    h.sect.sections_pull hw (h.act.core_tLeft hJ hD) (hB.tensor hE) (hi.tensor E.integral_aid),
    h.sect.sections_tLeft hw hJ hD, ← Mor.seq_pull, tAssoc_nat, tMap_aid, Mor.seq_pull]

open Ctx

lemma locus_sections (hw : 0 ≤ w) (m : Mask t w) (hn : m.aux.Neutral)
    (hc : ∀ a b, t.s.Core m.aux (m.seed a b))
    (hB : B.Neutral) (hX : t.s.Core B X)
    {I : List (MaskJob B)} (hi : ∀ p ∈ I, B.Clear p.target) :
    t.s.Core (B.tensor m.aux) (m.input B X I) ∧
      m.locus B X I = t.k.sections t.s w (B.tensor m.aux) (m.input B X I) := by
  have hz := hB.tensor hn
  have hh (p : MaskJob B) (hp : p ∈ I) :=
    h.core_boxPlus hB hn (h.act.core_clear hB (hi p hp)) (hc p.lo p.hi)
  have hh' := fun p => h.act.core_iInf hz (hh p)
  have hh'' := h.act.core_iInf hz hh'
  have h₀ := h.act.core_tRight hX hn
  refine ⟨h.act.core_inf h₀ hh'', ?_⟩
  rw [Mask.input, h.sect.sections_inf hw h₀ hh'', h.sect.sections_iInf hw hz hh']
  unfold Mask.locus Mask.sample Mask.rule Mask.keep
  refine congrArg₂ (· ⊓ ·) ?_ (iInf_congr fun p => ?_)
  · have e := h.sections_insert (Emb.inl (.leaf B) (.leaf m.aux))
      (.pair (fun _ => hB) (fun _ => hn)) hX hw
    rw [Emb.insertA_inl] at e
    exact e.symm
  · rw [h.sect.sections_iInf hw hz (hh p)]
    exact iInf_congr fun hp => (h.sections_boxPlus hw hB hn (hi p hp) (hc ..)).symm

omit h in
lemma pressure_single_bot (hB : B.Neutral) {a b : ℝ} (hab : a ≤ b) (hw : b - a ≤ w) :
    MaskJob.pressure (B := B) [⟨a,b,⊥⟩] ⊤ w = (w - (b - a)) * B.rank := by
  have e (U : B.Cut) :
      (B.degree + (MaskJob.fees [⟨a,b,⊥⟩]).charges).reward w U =
        B.d U + ↑((w - (b - a)) * rk U) := by
    rw [Mesh.reward, Degree.reward, Bundle.degree_apply, add_assoc, ← EReal.coe_add]
    congr 2
    simp [MaskJob.fees, max_eq_left (sub_nonneg.mpr hab), gap]
    ring
  unfold MaskJob.pressure
  apply le_antisymm
  · apply Degree.capacity_le
    intro U hU
    rw [e]
    refine le_trans ?_ (zero_add _).le
    exact add_le_add (hB.nonpos _) (EReal.coe_le_coe_iff.mpr
      (mul_le_mul_of_nonneg_left ((rk_mono hU).trans (Sb.rk_top _).le) (by linarith)))
  · rw [← EReal.coe_le_coe_iff]
    refine le_trans ?_ (Degree.reward_le_capacity _ _ le_rfl)
    rw [e, Bundle.d_top, hB.deg, EReal.coe_zero, zero_add, Sb.rk_top]
    exact le_rfl

lemma maskLaws {m : Mask t w} {ε : ℝ} (hw : 0 ≤ w) (hm : Mesh.Candidate m ε) : m.Laws ε where
  neutral := hm.neutral
  rank := hm.rank
  core := hm.core
  clear a b := h.sect.clear_sections hw (hm.core a b)
  keep_self a := by rw [Mask.keep, hm.self, h.sect.sections_top hw hm.neutral]
  keep_split hab hbc := by
    unfold Mask.keep
    rw [← h.sect.sections_inf hw (hm.core ..) (hm.core ..), hm.split hab hbc]
  locus_eq {_} hB {_} hX {_} hi := (h.locus_sections hw m hm.neutral hm.core hB hX hi).2
  estimate {_} hB {_} hX {_} hi := by
    obtain ⟨hc,hl⟩ := h.locus_sections hw m hm.neutral hm.core hB hX
      (fun p hp => (hi.1 p hp).2.2.2)
    rw [hl, h.sect.rk_sections hw hc, mul_div_cancel_left₀ _ h.mult_pos.ne']
    exact hm.est hB _ hi
  keep_rank {a b} ha hab hb := by
    have hn : R.unit.Neutral := NeutralTensor.unit
    have e : (R.unit.tensor m.aux).degree.capacity (m.input R.unit ⊤ [⟨a,b,⊥⟩]) w =
        m.aux.degree.capacity (m.seed a b) w := by
      have he : (Iso.lunit (.leaf m.aux)).symm.emb = Emb.inr .. := Emb.ext (fun _ => rfl)
      have hz := (Iso.lunit (.leaf m.aux)).symm.capacity_insert (m.seed a b) w
      rw [he, Emb.insertA_inr] at hz
      simpa [Mask.input, Sb.boxPlus] using hz
    have hi : MaskJob.ValidList (B := R.unit) [⟨a,b,⊥⟩] w := by
      refine ⟨?_, by simp⟩
      intro p hp
      obtain rfl := List.mem_singleton.mp hp
      exact ⟨ha,hab,hb,R.unit.degree.bot⟩
    have g := hm.est hn ⊤ hi
    have hr : R.unit.rank = 1 := R.rank_unit
    rw [e, pressure_single_bot hn hab (by linarith), hr, mul_one, mul_one] at g
    rw [Mask.keep, h.sect.rk_sections hw (hm.core ..), mul_div_cancel_left₀ _ h.mult_pos.ne']
    refine g.trans ?_
    simp
    linarith

lemma hasMasks (hs : Mesh.HasSteps t) : HasMasks t := by
  intro w hw ε he
  obtain ⟨m,hm⟩ := hs.exists_candidate h hw he
  exact ⟨m,h.maskLaws hw hm⟩

end Valid

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape
