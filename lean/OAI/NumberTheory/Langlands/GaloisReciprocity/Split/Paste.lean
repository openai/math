module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Split
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Flag
import OAI.NumberTheory.Langlands.Score.RankedLaw

/-!
# Assembling flags by panes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Split

variable {S : Static} {ι : Type*} [Fintype ι]
  {X : Screen S} {Y : ι → Screen S} {p : ∀ i, Beam X (Y i)} {wt : ι → ℝ}
  (s : Split X Y p wt) {A B : Alphabet}

open MeasureTheory

def pasteScore (F : ∀ i, Score ((Y i).Cut A)) : Score (X.Cut A) where
  ge t := (s.iso A).symm (fun i => (F i).ge t)
  ge_eq t := by
    apply (s.iso A).injective
    funext i
    simp only [OrderIso.map_iInf, OrderIso.apply_symm_apply, iInf_apply]
    exact (F i).ge_eq t
  iSup_ge_eq_top := by
    apply (s.iso A).injective
    funext i
    simp only [OrderIso.map_iSup, OrderIso.apply_symm_apply, map_top, iSup_apply]
    exact (F i).iSup_ge_eq_top
  iInf_ge_eq_bot := by
    apply (s.iso A).injective
    funext i
    simp only [OrderIso.map_iInf, OrderIso.apply_symm_apply, map_bot, iInf_apply]
    exact (F i).iInf_ge_eq_bot

def mass (i : ι) : NNReal := ⟨wt i, s.nonneg i⟩

theorem real_sum {α : Type*} [MeasurableSpace α] (μ : ι → Measure α)
    [∀ i, IsFiniteMeasure (μ i)] (e : Set α) :
    (∑ i, s.mass i • μ i).real e = ∑ i, wt i * (μ i).real e := by
  rw [measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl (fun i _ => measureReal_nnreal_smul_apply (s.mass i))
  · exact fun i _ => measure_ne_top _ _

theorem law_pasteScore (F : ∀ i, Score ((Y i).Cut A)) :
    (s.pasteScore F).law = ∑ i, s.mass i • (F i).law := by
  refine Score.law_unique _ ⟨inferInstance, fun t => ?_⟩
  rw [real_sum, s.rk_eq]
  change _ = ∑ i, wt i * rk ((p i).cut (s.fuse (fun j => (F j).ge t)))
  simp only [cut_fuse, Score.law_real_Ici]

/-- Assemble flags by panes. -/
def paste (F : ∀ i, (Y i).Flag A) : X.Flag A where
  toScore := s.pasteScore fun i => F i
  l2 := by
    rw [Score.L2, law_pasteScore, integrable_finsetSum_measure]
    exact fun i _ => Integrable.smul_measure_nnreal (F i).l2

@[simp] theorem ge_paste (F : ∀ i, (Y i).Flag A) (t : ℝ) :
    (s.paste F).ge t = s.fuse (fun i => (F i).ge t) := rfl

@[simp] theorem flag_paste (F : ∀ i, (Y i).Flag A) (i : ι) :
    (p i).flag (s.paste F) = F i :=
  Score2.ext (funext fun t => s.cut_fuse (fun j => (F j).ge t) i)

@[simp] theorem paste_flag (F : X.Flag A) :
    s.paste (fun i => (p i).flag F) = F :=
  Score2.ext (funext fun _ => s.fuse_cut _)

include s

theorem flag_inj {F G : X.Flag A} (h : ∀ i, (p i).flag F = (p i).flag G) : F = G := by
  rw [← s.paste_flag F, ← s.paste_flag G, funext h]

theorem flag_le_iff {F G : X.Flag A} :
    F ≤ G ↔ ∀ i, (p i).flag F ≤ (p i).flag G :=
  ⟨fun h i t => s.le_iff.mp (h t) i, fun h t => s.le_iff.mpr fun i => h i t⟩

theorem run_paste (F : ∀ i, (Y i).Flag A) (f : Port A B) :
    X.run f (s.paste F) = s.paste (fun i => (Y i).run f (F i)) := by
  apply s.flag_inj
  intro i
  rw [Beam.flag_run, flag_paste, flag_paste]

theorem law_paste (F : ∀ i, (Y i).Flag A) :
    (s.paste F).law = ∑ i, s.mass i • (F i).law :=
  s.law_pasteScore _

theorem law_eq (F : X.Flag A) :
    F.law = ∑ i, s.mass i • ((p i).flag F).law := by
  rw [← law_paste, paste_flag]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Split
