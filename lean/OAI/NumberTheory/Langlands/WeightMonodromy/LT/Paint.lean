module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Corner.Slice
public import OAI.NumberTheory.Langlands.Panel.EvalAPI
public import OAI.NumberTheory.Langlands.AF.AFTransport
import OAI.NumberTheory.Langlands.EvalBasic
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.MixOps
import OAI.NumberTheory.Langlands.Score.Crossing
import OAI.NumberTheory.Langlands.SplitFinite
import OAI.NumberTheory.Langlands.RelA.Distance

/-!
# Rendering scores on a layout
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Corner

open Real
open scoped Ac

section
variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
variable {X Y : C}

/-- Clip. -/
def shade (b : ℝ) (x : Flag X) : Flag X :=
  send b (RelA.refl X) x

variable {b A : ℝ} {x : Flag X}

theorem shade_dist (b : ℝ) (x y : Flag X) :
    dist (shade b x) (shade b y) ≤ dist x y := send_dist ..

theorem shade_band (hb : 0 ≤ b) (x : Flag X) : Band b (shade b x) :=
  send_band hb _ _

theorem shade_small (hb : 0 < b) (hx : x.Thin A) :
    dist x (shade b x) ≤ A^2 / b := by
  rw [shade, send, RelA.refl_pushScore]
  exact hx.2 _ hb


theorem shade_carry {R : RelA X Y} {y : Flag Y} {ε δ}
    (h : R.Conveys x y ε) (hb : 0 ≤ b) (hd : 0 ≤ δ) (he : ε ≤ δ^2) :
    dist (send b R (shade b x)) (shade b y) ≤ 4*b*δ := by
  refine four hb hd ?_ he
  rw [shade, send_seq, RelA.refl_seq]
  refine Score.d2_sq_le_of_ge_rdist hb h.nonneg (send_band hb _ _) (shade_band hb _) ?_
  intro t hl hu
  rw [send, shade, send, RelA.ge_pushScore_of_mem _ _ hl hu,
    RelA.ge_pushScore_of_mem _ _ hl hu, RelA.refl_push]
  exact h.fwd t

end

variable {Ω : Type} [Finite Ω] [Nonempty Ω]
variable {C D : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
  [Abel D] [Measured D] [LengthComplete D]
variable (P : Panel Ω C D) {X : C}

variable {I J : Type} {η A b : ℝ}

/-- An input to finite estimates, linking mixed scores and central scores. -/
def Mirrors : Prop :=
  ∀ {X : C} {ι : Type} [Finite ι] (E : Layout X ι) (a : ι → BookPoint Ω),
    (P.J.relMap E.pack).Conveys (P.mix E.split a) (P.eval E a) (17 * E.defect (len C))


variable {E : Layout X I}

section
omit [Finite Ω] [Nonempty Ω] [LengthComplete C] [LengthComplete D]

theorem scales : P.J.Scales 1 :=
  ⟨P.exactJ, fun X => by rw [one_mul, P.len_J], zero_le_one⟩

theorem part_map (E : Layout X I) (s) :
    part (P.J.layoutMap E) s = P.J.sub (part E s) := by
  unfold part
  rw [P.exactJ.sub_rel_push, P.exactJ.sub_part]
  rfl

theorem small_layout (hX : len C X ≤ 1) (h : E.Fine η) : len C E.obj ≤ 16 := by
  linarith [(abs_le.mp ((E.pack.variation_le_defect _).trans h.defect_le_one)).2]

theorem ready_map (hX : len C X ≤ 1) (h : E.Fine η) (hb : 0 ≤ b) :
    Ready b (η^2) (P.J.layoutMap E) := by
  refine ⟨⟨hb, sq_nonneg _, ?_⟩, ?_⟩
  · rw [← pow_mul]
    exact le_trans ((scales P).layout_defect_eq E).le h.defect
  · exact le_trans (P.len_J E.obj).le (small_layout hX h)

theorem refines_map {F : Layout X J} {f} (r : E.Refines (len C) F f (η^4)) :
    (P.J.layoutMap E).Refines (len D) (P.J.layoutMap F) f ((η^2)^2) := by
  have g := (scales P).refines r
  rwa [one_mul, show η^4=(η^2)^2 by ring] at g

end

/-- Rendering a central flag with fee scale η. -/
structure Paints (η A : ℝ) (E : Layout X I) (a : I → BookPoint Ω)
    (x : Flag (P.J X)) : Prop where
  fine : E.Fine η
  calm : P.Calm a A
  thin : x.Thin (1000*A)
  close : dist (P.eval E a) x ≤ Panel.evalConst * η * A

variable {P} {a : I → BookPoint Ω} {x : Flag (P.J X)}

variable [Panel.EvalAPI] [Finite I]

theorem Paints.refines [Finite J] {F : Layout X J} {f}
    (he : E.Fine η) (hf : F.Fine η) (r : E.Refines (len C) F f (η^4))
    {a} (ha : P.Calm a A) :
    Paints P η A E (a ∘ f) (P.eval F a) :=
  ⟨he, ha.comp _, P.evalSpec.thin hf ha, P.evalSpec.refines he hf r ha⟩

theorem Paints.const (he : E.Fine η) {z : BookPoint Ω} (hz : P.amp z ≤ A) :
    Paints P η A E (fun _ => z) (P.book X z) := by
  have g := Paints.refines he (.trivial he.pos he.one he.size) (E.refines_triv he.defect)
    (P.calm_const hz)
  rwa [Layout.triv, P.evalSpec.split_const] at g

theorem mix_ge (P : Panel Ω C D) (S : Split X I) (a : I → BookPoint Ω) (t) :
    (P.mix S a).ge t = (P.J.splitMap S).mix (fun i => P.slice X (a i) t) := by
  rw [P.evalSpec.mix_ge]
  apply le_antisymm
  · refine iSup_le fun i => ?_
    rw [P.exactJ.sub_block, inf_comm]
    exact (P.J.splitMap S).le_mix (fun i => P.slice X (a i) t) i
  · rw [Split.mix_le_iff]
    intro i
    rw [inf_comm, ← P.exactJ.sub_block]
    exact le_iSup (fun i => P.J.sub (S.block i) ⊓ P.slice X (a i) t) i

theorem stable_mix (P : Panel Ω C D) (S : Split X I) (a : I → BookPoint Ω) :
    (P.J.splitMap S).StableScore (P.mix S a) := by
  intro t
  rw [mix_ge]
  exact Split.stable_mix _ _

def paintErr (b η A : ℝ) := 4*b*(5*η^2) + Panel.evalConst * η * A

theorem Paints.rep (hm : Mirrors P) (hb : 0 ≤ b) (h : Paints P η A E a x) :
    Matches b (P.J.layoutMap E) (shade b x) (shade b (P.mix E.split a)) (paintErr b η A) := by
  refine ⟨shade_band hb _, ?_, (dist_triangle ..).trans (add_le_add
    (shade_carry (hm E a) hb (by positivity) ?_) ((shade_dist ..).trans h.close))⟩
  · erw [shade, send, RelA.refl_pushScore]
    exact ((stable_mix P _ _).inf (Split.stable_constant _ _)).sup (Split.stable_constant _ _)
  · linear_combination 17 * h.fine.defect + 8 * sq_nonneg (η^2)

/-!
## Reading the distance loss on a set of blocks
-/

variable (P)
variable (S : Split X I)

def selectMix (s : Set I) (a : I → BookPoint Ω) :=
  crop (P.J.splitMap S) s (P.mix S a)

theorem selectMix_eq {a a' : I → BookPoint Ω} {s : Set I} (h : Set.EqOn a a' s) :
    selectMix P S s a = selectMix P S s a' := by
  apply crop_eq (stable_mix P _ _) (stable_mix P _ _)
  intro i hi
  ext t : 2
  rw [Split.ge_loc, Split.ge_loc, Sb.pull_incl_eq_iff, mix_ge, mix_ge, Split.mix_inf_block,
    Split.mix_inf_block, h hi]


private theorem crop_mix_add (s)
    (a b : I → BookPoint Ω) :
    crop (P.J.splitMap S) s (coneAdd (P.mix S a) (P.mix S b)) =
      coneAdd (selectMix P S s a) (selectMix P S s b) := by
  obtain ⟨f, rfl, -⟩ := two_parts s
  rw [Score2.coneAdd_eq, Score2.coneAdd_eq]
  exact ((stable_mix P S a).map f).loc_add ((stable_mix P S b).map f) true

private theorem crop_mix_both (s)
    (a b c d : I → BookPoint Ω) :
    let D := fun s => dist (coneAdd (selectMix P S s a) (selectMix P S s b))
      (coneAdd (selectMix P S s c) (selectMix P S s d)) ^ 2
    dist (coneAdd (P.mix S a) (P.mix S b)) (coneAdd (P.mix S c) (P.mix S d)) ^ 2 =
      D s + D sᶜ := by
  dsimp only
  rw [← crop_mix_add, ← crop_mix_add, ← crop_mix_add, ← crop_mix_add,
    Score2.coneAdd_eq, Score2.coneAdd_eq]
  exact dist_sq_two s ((stable_mix P S a).add (stable_mix P S b))
    ((stable_mix P S c).add (stable_mix P S d))

def roll (s : Set I) (f : I → ℝ) : ℝ :=
  ∑' i, s.indicator f i

theorem local_add (s : Set I) (a b c d : I → BookPoint Ω) :
    dist (coneAdd (selectMix P S s a) (selectMix P S s b))
      (coneAdd (selectMix P S s c) (selectMix P S s d)) ^ 2 =
    roll s fun i =>
      let B := P.book (S.block i).obj
      dist (coneAdd (B (a i)) (B (b i))) (coneAdd (B (c i)) (B (d i))) ^ 2 := by
  classical
  let := Fintype.ofFinite I
  let m := s.piecewise c a
  let n := s.piecewise d b
  have h := crop_mix_both P S s a b m n
  dsimp only at h
  rw [P.evalSpec.mix_dist_add,
    selectMix_eq P S (a:=m) (a':=c) (s:=s) (by intro i hi; simp [m, hi]),
    selectMix_eq P S (a:=n) (a':=d) (s:=s) (by intro i hi; simp [n, hi]),
    selectMix_eq P S (a:=m) (a':=a) (s:=sᶜ) (by intro i hi; simp [m, (show i ∉ s from hi)]),
    selectMix_eq P S (a:=n) (a':=b) (s:=sᶜ) (by intro i hi; simp [n, (show i ∉ s from hi)]),
    dist_self] at h
  rw [zero_pow (by decide), add_zero] at h
  rw [← h, roll, tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [hi, m, n]

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Corner

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP

def Mirrored : Prop :=
  ∀ {Ω : Type} [Finite Ω] [Nonempty Ω]
    {C D : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
    [Abel D] [Measured D] [LengthComplete D]
    (P : Panel Ω C D), Corner.Mirrors P

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP
