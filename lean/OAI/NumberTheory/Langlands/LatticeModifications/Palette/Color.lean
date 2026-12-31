module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palette.Tint
public import OAI.NumberTheory.Langlands.ScoreTensorGrid
public import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Analysis.Real.Cardinality

/-!
# Grading in color

Encode grading scores (such as endpoint pairs on a tile's smooth rows,
and oscillator probes) in one ordinary grading flag via a Cantor code.
Results include compatibility with a detector quotient, and the tensor
rule for the joint law with another flag.

Thus success events on many real axes can be treated *exactly*, avoiding
a preliminary step of partitioning the axes into finitely many cells.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palette

open Combinatorics.Langlands

open MeasureTheory Set

/-- Monotone pairing and decoder. -/
structure Pigment where
  code : ℝ × ℝ → ℝ
  mono : Monotone code
  emb : MeasurableEmbedding code

instance : Nonempty Pigment := by
  obtain ⟨f, hf⟩ := UpperCodes.exists_code (ℝ × ℝ)
  let c : ℝ := 1 / 3
  have hc : 0 < c := by norm_num [c]
  refine ⟨⟨Cardinal.cantorFunction c ∘ f, ?_, MeasurableEmbedding.comp ?_ hf⟩⟩
  · intro x y h
    apply Cardinal.cantorFunction_le hc.le (by norm_num [c])
    intro n hn
    have := f.monotone h n
    rw [hn] at this
    exact top_unique this
  · apply Measurable.measurableEmbedding _ (Cardinal.cantorFunction_injective hc (by norm_num [c]))
    unfold Cardinal.cantorFunction
    apply Measurable.tsum
    intro n
    exact (measurable_of_countable (fun b : Bool ↦ cond b (c^n) 0)).comp (measurable_pi_apply n)

def dye : Pigment := Classical.ofNonempty

structure Color (Z L : Type*) [MeasurableSpace Z] [CompleteLattice L] where
  grade : Score L
  read : ℝ → Z
  meas : Measurable read

variable {L M N Ω Z : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  [CompleteLattice N] [Ranked N] [CutOK N]
  [Preorder Ω] [MeasurableSpace Ω] [MeasurableSpace Z]

namespace Color

variable (c : Color Z L)

def ink (F : Score L) : Measure (ℝ × Z) :=
  (F.pairLaw c.grade).map (fun p => (p.1, c.read p.2))

omit [Ranked L] [CutOK L] in
private theorem meas_pair : Measurable (fun p : ℝ × ℝ => (p.1, c.read p.2)) :=
  measurable_fst.prodMk (c.meas.comp measurable_snd)

instance (F : Score L) : IsFiniteMeasure (c.ink F) := by unfold ink; infer_instance

/-- Read a contribution to the grade of a sample cut. -/
theorem ink_ge (F : Score L) (s : ℝ) {E : Set Z} (h : MeasurableSet E) :
    (c.ink F).real (Ici s ×ˢ E) = (c.grade.cutLaw (F.ge s)).real (c.read ⁻¹' E) := by
  have h' : c.grade.cutLaw (F.ge s) =
      ((F.pairLaw c.grade).restrict {p | s ≤ p.1}).map Prod.snd := by
    apply Score.cutLaw_eq
    intro t
    rw [measureReal_def, Measure.map_apply measurable_snd measurableSet_Ici,
      Measure.restrict_apply (measurable_snd measurableSet_Ici), inter_comm, inf_comm]
    exact F.pairLaw_real_Ici_prod_Ici c.grade s t
  rw [ink, h', measureReal_def, measureReal_def,
    Measure.map_apply c.meas_pair (measurableSet_Ici.prod h),
    Measure.map_apply measurable_snd (c.meas h), Measure.restrict_apply (measurable_snd (c.meas h)),
    inter_comm]
  rfl

variable {R : Grid Ω L} {F : Score L} {f g : Ω → ℝ}

theorem ink_eq (hf : R.Realizes F f) (hg : R.Realizes c.grade g) :
    c.ink F = R.law.map (fun ω => (f ω, c.read (g ω))) := by
  rw [ink, hf.pairLaw hg, Measure.map_map c.meas_pair (hf.meas.prodMk hg.meas)]
  rfl

def monoColor (z : Z) : Color Z L := ⟨0, fun _ => z, measurable_const⟩

theorem ink_monoColor (z : Z) (F : Score L) :
    (monoColor z).ink F = F.law.map (fun x => (x, z)) := by
  rw [ink_eq _ F.realizes F.grid.realizes_zero, Score.law_grid]
  rfl

/-- Two-flag code and a Borel decoder. -/
def dual (G H : Score L) (d : ℝ × ℝ → Z) (hd : Measurable d) : Color Z L :=
  ⟨(G.pairGrid H).score dye.code dye.emb.measurable dye.mono,
    d ∘ dye.emb.invFun, hd.comp dye.emb.measurable_invFun⟩

theorem ink_dual {G H : Score L} {k : Ω → ℝ}
    (hf : R.Realizes F f) (hg : R.Realizes G g) (hk : R.Realizes H k) (d : ℝ × ℝ → Z) (hd) :
    (dual G H d hd).ink F = R.law.map (fun ω => (f ω, d (g ω, k ω))) := by
  have hc : (G.pairGrid H).Realizes (dual G H d hd).grade dye.code :=
    Grid.realizes_score _ _ dye.emb.measurable dye.mono
  erw [hg.pairGrid hk, Grid.realizes_map_iff _ _ _ dye.emb.measurable dye.mono] at hc
  rw [ink_eq _ hf hc]
  simp only [dual, Function.comp_apply, dye.emb.leftInverse_invFun _]

/-- Transport or inflate. -/
def push (p : RankHom L M) : Color Z M := ⟨p.mapScore c.grade, c.read, c.meas⟩

theorem ink_push (p : RankHom L M) (hp : p.scale = 1) :
    (c.push p).ink (p.mapScore F) = c.ink F := by simp [ink, push, RankHom.pairLaw_mapScore, hp]

variable (p : IndepPair L M N) [AddMonoid Z] [MeasurableAdd₂ Z]

def mix (c : Color Z L) (d : Color Z M) : Color Z N :=
  dual (p.leftHom.mapScore c.grade) (p.rightHom.mapScore d.grade)
    (fun v => c.read v.1 + d.read v.2)
    ((c.meas.comp measurable_fst).add (d.meas.comp measurable_snd))

private theorem meas_add : Measurable (fun w : (ℝ × Z) × (ℝ × Z) => w.1 + w.2) :=
  (measurable_fst.fst.add measurable_snd.fst).prodMk (measurable_fst.snd.add measurable_snd.snd)

theorem ink_mix (d : Color Z M) (F : Score L) (H : Score M) :
    (c.mix p d).ink (p.tensor F H) = c.ink F ∗ d.ink H := by
  have hf := (F.realizes_fst c.grade).tensor p (H.realizes_fst d.grade)
  have hj := p.joint_tensorGrid (F.pairGrid c.grade) (H.pairGrid d.grade)
  rw [mix, ink_dual hf (((F.realizes_snd _).mapGrid p.leftHom).fst hj)
      (((H.realizes_snd _).mapGrid p.rightHom).snd hj),
    p.law_tensorGrid, Score.law_pairGrid, Score.law_pairGrid,
    ink, ink, Measure.conv, Measure.map_prod_map _ _ c.meas_pair d.meas_pair,
    Measure.map_map meas_add (c.meas_pair.prodMap d.meas_pair)]
  rfl

theorem ink_prepend (d : Color Z M) (F : Score L) (H : Score M) :
    (d.push p.rightHom).ink (p.tensor F H) =
      (F.law.map (fun x => (x, (0 : Z)))) ∗ d.ink H := by
  have hf := F.realizes.tensor p (H.realizes_fst d.grade)
  have hj := p.joint_tensorGrid F.grid (H.pairGrid d.grade)
  have hm : Measurable (fun x : ℝ => (x, (0 : Z))) := by fun_prop
  rw [ink_eq (d.push p.rightHom) hf (((H.realizes_snd _).mapGrid p.rightHom).snd hj),
    p.law_tensorGrid, Score.law_grid, Score.law_pairGrid,
    ink, Measure.conv, Measure.map_prod_map _ _ hm d.meas_pair,
    Measure.map_map meas_add (hm.prodMap d.meas_pair)]
  simp [push, Function.comp_def, Prod.add_def]

end Color

omit [CutOK L] in
theorem splits_grid {R : Grid Ω L} {G D A : Score L} {g d a : Ω → ℝ}
    (hg : R.Realizes G g) (hd : R.Realizes D d) (ha : R.Realizes A a) (s t : ℝ) :
    Splits G (D.ge s) (A.ge t) := by
  intro u
  rw [← hg.cut_ge, ← hd.cut_ge, ← ha.cut_ge]
  have g' := hg.event_ge u
  have d' := hd.event_ge s
  have a' := ha.event_ge t
  rw [← R.cut_union d' a', ← R.cut_inter g' (d'.union a'), inter_union_distrib_left,
    R.cut_union (g'.inter d') (g'.inter a'), R.cut_inter g' d', R.cut_inter g' a']

/-- The detector criterion with arbitrary grading on the non-detector factor. -/
theorem splits_detector (p : IndepPair L M N) (G : Score M) (D F : Score L) (H : Score M)
    (s t : ℝ) :
    Splits (p.rightHom.mapScore G) ((p.leftHom.mapScore D).ge s) ((p.tensor F H).ge t) := by
  have hj := p.joint_tensorGrid (F.pairGrid D) (H.pairGrid G)
  exact splits_grid (((H.realizes_snd G).mapGrid _).snd hj)
    (((F.realizes_snd D).mapGrid _).fst hj)
    ((F.realizes_fst D).tensor p (H.realizes_fst G)) _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Palette
