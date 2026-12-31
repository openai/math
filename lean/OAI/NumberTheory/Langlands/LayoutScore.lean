module

public import OAI.NumberTheory.Langlands.Defect
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.RankHom
public import OAI.NumberTheory.Langlands.ScoreLaw
import OAI.NumberTheory.Langlands.RelA.Distance
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Scores in the layout calculus
-/

@[expose] public section

noncomputable section

/-!
## A relation with zero defect
-/

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W : C} {ι κ : Type*}

variable [Measured C]

namespace RelA

theorem dist₁_eq_zero {R R' : RelA X Y} :
    R.dist₁ (len C) R' = 0 ↔ R = R' := by
  rw [dist₁, ← Sb.dist_eq, dist_eq_zero]
  rw [le_antisymm_iff, sb_le, sb_le, ← le_antisymm_iff]

variable (R : RelA X Y) (h : R.defect (len C) = 0)

include h

theorem flip_exact : R.flip.defect (len C) = 0 := (R.defect_flip _).trans h

theorem seq_flip_exact : R ≫ᵣ R.flip = refl X :=
  dist₁_eq_zero.mp (le_antisymm ((R.dist₁_seq_flip_le _).trans h.le) (dist₁_nonneg ..))

theorem flip_seq_exact : R.flip ≫ᵣ R = refl Y := by
  simpa only [flip_flip] using R.flip.seq_flip_exact (R.flip_exact h)

theorem pull_push_exact (A : Sb X) : R.pull (R.push A) = A := by
  rw [pull, ← seq_push, R.seq_flip_exact h, refl_push]

theorem push_pull_exact (B : Sb Y) : R.push (R.pull B) = B := by
  rw [pull, ← seq_push, R.flip_seq_exact h, refl_push]

theorem push_le_exact (A B : Sb X) : R.push A ≤ R.push B ↔ A ≤ B := by
  refine ⟨fun e => ?_, fun e => R.push_mono e⟩
  have e' : R.pull _ ≤ R.pull _ := R.flip.push_mono e
  rwa [R.pull_push_exact h, R.pull_push_exact h] at e'

def exactOrderIso (h : R.defect (len C) = 0) : Sb X ≃o Sb Y where
  toFun := R.push
  invFun := R.pull
  left_inv := R.pull_push_exact h
  right_inv := R.push_pull_exact h
  map_rel_iff' := R.push_le_exact h _ _

@[simp] theorem exactOrderIso_apply (A : Sb X) : R.exactOrderIso h A = R.push A := rfl

@[simp] theorem exactOrderIso_symm_apply (B : Sb Y) :
    (R.exactOrderIso h).symm B = R.pull B := rfl

def exactHom (h : R.defect (len C) = 0) : RankHom (Sb X) (Sb Y) where
  toFun := R.exactOrderIso h
  map_top' := map_top _
  map_bot' := map_bot _
  map_sup' := map_sup _
  map_inf' := map_inf _
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' A := by
    rw [one_mul, exactOrderIso_apply]
    exact sub_eq_zero.mp (abs_nonpos_iff.mp ((R.push_change _ _).trans h.le))

@[simp] theorem exactHom_apply (A : Sb X) : R.exactHom h A = R.push A := rfl
@[simp] theorem exactHom_scale : (R.exactHom h).scale = 1 := rfl

end RelA

/-!
## Transport of a scored flag through a relation
-/

namespace RelA

open scoped RankMetric

variable (R : RelA X Y)

theorem gap_push (A B : Sb X) :
    gap (R.push A) (R.push B) ≤ gap A B := by
  rw [push_eq, push_eq]
  refine (Mor.gap_push ..).trans (le_trans ?_ ((bip.fst (Y := Y)).gap_pull ..))
  exact (le_add_of_nonneg_left (gap_nonneg ..)).trans
    ((gap_sup_add_gap_inf ..).trans (by simp))

theorem lipschitz_push : LipschitzWith 1 R.push :=
  LipschitzWith.of_dist_le_mul fun A B => by
    rw [NNReal.coe_one, one_mul]
    exact add_le_add (gap_push ..) (gap_push ..)

theorem continuous_push : Continuous R.push := R.lipschitz_push.continuous

variable [LengthComplete C] (B : ℝ) (F : Score (Sb X))

open Score

theorem exists_pushScore :
    ∃ G : Score2 (Sb Y), ∀ t,
      G.ge t = if t ≤ -B then ⊤ else if t ≤ B then R.push (F.ge t) else ⊥ := by
  let a : Score (Sb Y) := constant (-B)
  let b : Score (Sb Y) := constant B
  let c (t : ℝ) := R.push (F.ge t)
  have hm := R.push_mono.comp_antitone F.ge_antitone
  have co := R.continuous_push.tendsto
  let G := ofLimits (fun t => a.ge t ⊔ (b.ge t ⊓ c t))
    (fun _ _ h => sup_le_sup (a.ge_antitone h) (inf_le_inf (b.ge_antitone h) (hm h)))
    (fun t => (a.tendsto_ge_left t).sup_nhds
      ((b.tendsto_ge_left t).inf_nhds ((co _).comp (F.tendsto_ge_left t))))
    (by
      simpa only [Function.comp_apply, top_sup_eq] using a.tendsto_ge_atBot.sup_nhds
        (b.tendsto_ge_atBot.inf_nhds ((co _).comp F.tendsto_ge_atBot)))
    (by
      simpa only [Function.comp_apply, bot_inf_eq, sup_bot_eq] using a.tendsto_ge_atTop.sup_nhds
        (b.tendsto_ge_atTop.inf_nhds ((co _).comp F.tendsto_ge_atTop)))
  have hb : G.Bounded :=
    ⟨-B, max (-B) B, fun _ => le_sup_left, fun t => sup_le
      (constant_mono (le_max_left ..) t)
      (inf_le_left.trans (constant_mono (le_max_right ..) t))⟩
  refine ⟨⟨G, hb.l2⟩, fun t => ?_⟩
  change a.ge t ⊔ _ = _
  simp only [a, b, c, ge_constant]
  split_ifs <;> simp

/-- Propagate all cuts in `(-B,B]`. Other cuts are fixed to top or bottom. -/
def pushScore : Score2 (Sb Y) :=
  (R.exists_pushScore B F).choose

theorem ge_pushScore (t : ℝ) :
    (R.pushScore B F).ge t =
      if t ≤ -B then ⊤ else if t ≤ B then R.push (F.ge t) else ⊥ :=
  (R.exists_pushScore B F).choose_spec t

variable {B}

theorem ge_pushScore_of_mem {t : ℝ} (hl : -B < t) (hu : t ≤ B) :
    (R.pushScore B F).ge t = R.push (F.ge t) := by
  rw [ge_pushScore, ite_eq_right hl.not_ge, ite_eq_left hu]

theorem inRange_pushScore (hB : 0 ≤ B) : (R.pushScore B F).InRange (-B) B := by
  constructor
  · intro t
    rw [ge_constant, ge_pushScore]
    split <;> simp
  · intro t
    rw [ge_constant, ge_pushScore]
    by_cases h : t ≤ -B
    · exact le_trans le_top (by rw [ite_eq_left (h.trans (neg_nonpos.mpr hB |>.trans hB))])
    · rw [ite_eq_right h]
      split <;> simp

theorem pushScore_pushScore_of_le (S : RelA Y Z) {A : ℝ} (h : A ≤ B) :
    S.pushScore A (R.pushScore B F) = (R ≫ᵣ S).pushScore A F := by
  ext t
  rw [ge_pushScore, ge_pushScore (R ≫ᵣ S)]
  split_ifs with hl hu <;> try rfl
  rw [seq_push, ge_pushScore_of_mem _ _ ((neg_le_neg h).trans_lt (not_le.mp hl)) (hu.trans h)]

theorem seq_pushScore (S : RelA Y Z) (B : ℝ) :
    (R ≫ᵣ S).pushScore B F = S.pushScore B (R.pushScore B F) :=
  (R.pushScore_pushScore_of_le F S le_rfl).symm

end RelA

/-!
## Split flags

Stable interface. Definitions use choice to keep dependencies small; existence and
uniqueness as specified in `MixOps` below.
-/

variable [LengthComplete C]

theorem Score2.nonempty_sb (X : C) : Nonempty (Score2 (Sb X)) :=
  ⟨⟨_, (Score.bounded_constant 0).l2⟩⟩

attribute [local instance] Score2.nonempty_sb

/-- Restrict to a subobject (each cut pulled back). -/
def Sb.subScore (A : Sb X) (F : Score2 (Sb X)) : Score2 (Sb A.obj) :=
  Classical.epsilon fun G => ∀ t, G.ge t = A.incl.pull (F.ge t)

namespace Split

variable (S : Split X ι)

/-- Flag split across the blocks. -/
def StableScore (F : Score2 (Sb X)) : Prop :=
  ∀ t, S.Stable (F.ge t)

/-- Restrict to one block. -/
def loc (i : ι) (F : Score2 (Sb X)) : Score2 (Sb (S.block i).obj) :=
  (S.block i).subScore F

/-- Assemble flags on the individual blocks (direct sum). -/
def joinScore [Finite ι] (F : ∀ i, Score2 (Sb (S.block i).obj)) : Score2 (Sb X) :=
  Classical.epsilon fun G => S.StableScore G ∧ ∀ i, S.loc i G = F i

/-- Mix flags, using one block each. -/
def mixScore [Finite ι] (F : ι → Score2 (Sb X)) : Score2 (Sb X) :=
  S.joinScore (fun i => S.loc i (F i))

end OAI.NumberTheory.Langlands.Split
