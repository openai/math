module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.FrameAPI
import OAI.NumberTheory.Langlands.AcProjectors
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenTensor
import OAI.NumberTheory.Langlands.Meter.Split
import OAI.NumberTheory.Langlands.Meter.Push
import OAI.CategoryTheory.Langlands.BiexactTensor
import OAI.NumberTheory.Langlands.WireSys.RankHom
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap

/-!
# Integral projectors of a meter
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open ArithmeticIntersections ED Arith MeasureTheory
open scoped Ac


variable {R S : Arith} {A B : R.B}
  {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Label A X}


theorem gen_tensor {C D : R.B} (p : Mor A C) (q : Mor B D) :
    R.gen.map (p ⊗ₐ q) = R.gen.map p ⊗ₐ R.gen.map q :=
  Bundle.map_tensor A B C D p q

theorem gen_post (f : AddMap R S) (p : Mor A B) :
    S.gen.map (f.bundleAF.map p) = f.g.map (R.gen.map p) :=
  f.bundle_map A B p

namespace IsProject

open CategoryTheory.Langlands

variable {E : Set X} {p q : Mor A A}

private theorem gen (h : IsProject m E p) : (R.gen.map p).Idem := by
  unfold Mor.Idem
  rw [← AF.map_seq, h.idem]

theorem unique (h : IsProject m E p) (k : IsProject m E q) : p = q :=
  R.faithful_gen (h.gen.ext k.gen (h.range.trans k.range.symm).le (h.ker.trans k.ker.symm).le)

theorem eq (h : IsProject m E p) : project m E = p := by
  have hex : ∃ p, IsProject m E p := ⟨_, h⟩
  rw [project, dite_eq_left hex]
  exact hex.choose_spec.unique h

theorem iso (h : IsProject m E p) (i : IsoA A B) :
    IsProject (m.iso i) E (i.inv ≫ₐ p ≫ₐ i.hom) := by
  let j := R.gen.iso i
  constructor
  · simp [← Mor.seq_assoc p, h.idem]
  · change _ = j.hom.push (m.cell E)
    rw [AF.map_seq, AF.map_seq, Mor.range_seq, Mor.seq_push]
    change j.hom.push ((R.gen.map p).push j.inv.range) = _
    rw [j.inv_epic.range, Mor.push_top, h.range]
  · change _ = j.hom.push (m.cell Eᶜ)
    rw [AF.map_seq, AF.map_seq, Mor.ker_seq, Mor.ker_seq]
    change j.inv.pull ((R.gen.map p).pull j.hom.ker) = _
    rw [j.hom_monic.ker, Mor.pull_bot, h.ker, j.push_eq_pull]

theorem post (h : IsProject m E p) (f : AddMap R S) (hf : f.PreservesRank) :
    IsProject (postLabel f hf m) E (f.bundleAF.map p) := by
  constructor
  · rw [← AF.map_seq, h.idem]
  · change _ = f.g.sub (m.cell E)
    rw [← h.range, f.exactG.sub_range, gen_post]
  · change _ = f.g.sub (m.cell Eᶜ)
    rw [← h.ker, f.exactG.sub_ker, gen_post]

theorem cyl (h : IsProject m E p) (B : R.B) :
    IsProject (m.cyl B) E (p ⊗ₐ aid B) := by
  have hex := TensorExact.tRight_exact (R.gen B)
  constructor
  · change (tRight B).map p ≫ₐ (tRight B).map p = _
    rw [← AF.map_seq, h.idem]
    rfl
  · change _ = R.genTensor.cyl B (m.cell E)
    rw [R.genTensor_cyl, ← h.range, hex.sub_range, gen_tensor, AF.map_aid]
    rfl
  · change _ = R.genTensor.cyl B (m.cell Eᶜ)
    rw [R.genTensor_cyl, ← h.ker, hex.sub_ker, gen_tensor, AF.map_aid]
    rfl

theorem lcyl (h : IsProject m E p) (B : R.B) :
    IsProject (m.lcyl B) E (aid B ⊗ₐ p) := by
  have hex := TensorExact.tLeft_exact (R.gen B)
  constructor
  · change (tLeft B).map p ≫ₐ (tLeft B).map p = _
    rw [← AF.map_seq, h.idem]
    rfl
  · change _ = R.genTensor.lcyl B (m.cell E)
    rw [R.genTensor_lcyl, ← h.range, hex.sub_range, gen_tensor, AF.map_aid]
    rfl
  · change _ = R.genTensor.lcyl B (m.cell Eᶜ)
    rw [R.genTensor_lcyl, ← h.ker, hex.sub_ker, gen_tensor, AF.map_aid]
    rfl

theorem map (f : X → Y) (hf : Measurable f) {E} (hE : MeasurableSet E)
    (h : IsProject m (f ⁻¹' E) p) : IsProject (m.map f hf) E p :=
  ⟨h.idem, by rw [Meter.cell_map _ hE, h.range], by rw [Meter.cell_map _ hE.compl, h.ker,
    Set.preimage_compl]⟩

end IsProject

namespace Integral

variable (hm : Integral m)
include hm

theorem iso (i : IsoA A B) : Integral (m.iso i) :=
  fun _ hE => ⟨_, (hm.isProject hE).iso i⟩

theorem project_iso (i : IsoA A B) {E} (hE : MeasurableSet E) :
    project (m.iso i) E = i.inv ≫ₐ project m E ≫ₐ i.hom :=
  ((hm.isProject hE).iso i).eq

theorem post (f : AddMap R S) (hf : f.PreservesRank) : Integral (postLabel f hf m) :=
  fun _ hE => ⟨_, (hm.isProject hE).post f hf⟩

theorem project_post (f : AddMap R S) (hf : f.PreservesRank) {E} (hE : MeasurableSet E) :
    project (postLabel f hf m) E = f.bundleAF.map (project m E) :=
  ((hm.isProject hE).post f hf).eq

theorem cyl (B : R.B) : Integral (m.cyl B) :=
  fun _ hE => ⟨_, (hm.isProject hE).cyl B⟩

theorem project_cyl (B : R.B) {E} (hE : MeasurableSet E) :
    project (m.cyl B) E = project m E ⊗ₐ aid B :=
  ((hm.isProject hE).cyl B).eq

theorem lcyl (B : R.B) : Integral (m.lcyl B) :=
  fun _ hE => ⟨_, (hm.isProject hE).lcyl B⟩

theorem project_lcyl (B : R.B) {E} (hE : MeasurableSet E) :
    project (m.lcyl B) E = aid B ⊗ₐ project m E :=
  ((hm.isProject hE).lcyl B).eq

theorem map (f : X → Y) (hf : Measurable f) : Integral (m.map f hf) :=
  fun _ hE => ⟨_, (hm.isProject (hf hE)).map f hf hE⟩

theorem project_map (f : X → Y) (hf : Measurable f) {E} (hE : MeasurableSet E) :
    project (m.map f hf) E = project m (f ⁻¹' E) :=
  ((hm.isProject (hf hE)).map f hf hE).eq

theorem ext {n : Label A X} (hn : Integral n)
    (h : ∀ E, MeasurableSet E → project m E = project n E) : m = n :=
  Meter.ext fun E hE => by
    rw [← (hm.isProject hE).range, ← (hn.isProject hE).range, h E hE]


theorem commute_iff {n : Label A Y} (hn : Integral n) :
    m.Commute n ↔ ∀ E F, MeasurableSet E → MeasurableSet F →
      project m E ≫ₐ project n F = project n F ≫ₐ project m E := by
  constructor
  · intro hc E F hE hF
    have pm := hm.isProject hE
    have pn := hn.isProject hF
    apply R.faithful_gen
    rw [eq_comm, AF.map_seq, AF.map_seq, pn.gen.intertwiners pn.gen, pm.gen.invariant,
      pm.gen.invariant, pn.range, pn.ker, pm.range, pm.ker]
    exact ⟨hc _ hF _ hE, hc _ hF.compl _ hE⟩
  · intro h F hF E hE
    have pm := hm.isProject hE
    have pn := hn.isProject hF
    have e := congrArg (R.gen.map) (h E F hE hF).symm
    rw [AF.map_seq, AF.map_seq, pn.gen.intertwiners pn.gen, pm.gen.invariant,
      pn.range, pm.range, pm.ker] at e
    exact e.1

theorem project_prod {n : Label A Y} (hn : Integral n) (hj : m.Joint n)
    {E F} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    project (m.prod n) (E ×ˢ F) = project m E ≫ₐ project n F := by
  have pm := hm.isProject hE
  have pn := hn.isProject hF
  have hc := (hm.commute_iff hn).mp hj.commute E F hE hF
  have hc' := congrArg R.gen.map hc
  rw [AF.map_seq, AF.map_seq] at hc'
  apply IsProject.eq
  constructor
  · exact Mor.Idem.seq pm.idem pn.idem hc
  · rw [AF.map_seq, pm.gen.range_seq pn.gen hc', hj.cell_prod hE hF, pm.range, pn.range]
  · have h : (E ×ˢ F)ᶜ = (Eᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Fᶜ) := by
      ext
      simp [imp_iff_not_or]
    rw [AF.map_seq, pm.gen.ker_seq pn.gen hc', pm.ker, pn.ker, h,
      Meter.cell_union _ (hE.compl.prod .univ) (.prod .univ hF.compl),
      hj.cell_prod hE.compl .univ, hj.cell_prod .univ hF.compl,
      Meter.cell_univ, Meter.cell_univ, inf_top_eq, top_inf_eq]

end Integral
end OAI.NumberTheory.Langlands.FundamentalCurve.Spec
