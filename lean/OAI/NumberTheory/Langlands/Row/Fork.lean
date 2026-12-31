module

public import OAI.NumberTheory.Langlands.PolarBasic

/-!
# Binary row splits

Binary polarization: both/either forks on the tensor square and
their effect on projection prices and costs (`submod_cross`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Row

open scoped Ac

variable {C : Ac} [Tensor C] [Rows C]
variable {X A B D E : Row C}

namespace Proj
namespace Bin

scoped infixr:80 " ≫ₚ " => Proj.seq

lemma ext {p q : A.Proj B} (h : p.hom = q.hom) : p = q := by cases p; cases q; congr

lemma assoc (p : X.Proj A) (q : A.Proj B) (r : B.Proj D) :
    (p ≫ₚ q) ≫ₚ r = p ≫ₚ q ≫ₚ r :=
  ext (Mor.seq_assoc _ _ _)

lemma refl_seq (p : A.Proj B) : refl A ≫ₚ p = p := ext (Mor.aid_seq _)

lemma seq_refl (p : A.Proj B) : p ≫ₚ refl B = p := ext (Mor.seq_aid _)

lemma proj_refl (A : Row C) : (Iso.refl A).proj = refl A := rfl
lemma proj_trans (e : A.Iso B) (f : B.Iso D) : (e.trans f).proj = e.proj ≫ₚ f.proj := rfl

lemma proj_sum (e : A.Iso D) (f : B.Iso E) (h : A.Same B) :
    (e.sum f h).proj = e.proj.sum f.proj h (h.via e f) := rfl

lemma proj_mul (e : A.Iso B) (f : D.Iso E) :
    (e.mul f).proj = e.proj.mul f.proj := rfl

lemma ext_sum {h : A.Same B} {p q : X.Proj h.sum}
    (hf : p ≫ₚ fst h = q ≫ₚ fst h)
    (hs : p ≫ₚ snd h = q ≫ₚ snd h) : p = q :=
  ext (bip.ext_in (congrArg Proj.hom hf) (congrArg Proj.hom hs))

lemma sum_fst (p : A.Proj D) (q : B.Proj E) (h : A.Same B) (k : D.Same E) :
    p.sum q h k ≫ₚ fst k = fst h ≫ₚ p := ext (bip.map_fst _ _)

lemma sum_snd (p : A.Proj D) (q : B.Proj E) (h : A.Same B) (k : D.Same E) :
    p.sum q h k ≫ₚ snd k = snd h ≫ₚ q := ext (bip.map_snd _ _)

lemma sum_fst_seq (p : A.Proj D) (q : B.Proj E) (h : A.Same B) (k : D.Same E)
    (r : D.Proj X) :
    p.sum q h k ≫ₚ fst k ≫ₚ r = fst h ≫ₚ p ≫ₚ r := ext (bip.map_fst_seq _ _ _)

lemma sum_snd_seq (p : A.Proj D) (q : B.Proj E) (h : A.Same B) (k : D.Same E)
    (r : E.Proj X) :
    p.sum q h k ≫ₚ snd k ≫ₚ r = snd h ≫ₚ q ≫ₚ r := ext (bip.map_snd_seq _ _ _)

lemma assoc_fst (h : A.Same B) (k : B.Same D) :
    (Iso.sumAssoc h k).proj ≫ₚ fst _ = fst (h.sumLeft k) ≫ₚ fst h :=
  ext (bip.lift_fst _ _)

lemma assoc_snd_fst (h : A.Same B) (k : B.Same D) :
    (Iso.sumAssoc h k).proj ≫ₚ snd _ ≫ₚ fst k = fst (h.sumLeft k) ≫ₚ snd h :=
  ext ((bip.lift_snd_seq _ _ _).trans (bip.lift_fst _ _))

lemma assoc_snd_snd (h : A.Same B) (k : B.Same D) :
    (Iso.sumAssoc h k).proj ≫ₚ snd _ ≫ₚ snd k = snd (h.sumLeft k) :=
  ext ((bip.lift_snd_seq _ _ _).trans (bip.lift_snd _ _))

lemma sym_assoc_fst_fst (h : A.Same B) (k : B.Same D) :
    (Iso.sumAssoc h k).symm.proj ≫ₚ fst _ ≫ₚ fst h = fst (h.sumRight k) :=
  ext ((bip.lift_fst_seq _ _ _).trans (bip.lift_fst _ _))

lemma sym_assoc_fst_snd (h : A.Same B) (k : B.Same D) :
    (Iso.sumAssoc h k).symm.proj ≫ₚ fst _ ≫ₚ snd h = snd (h.sumRight k) ≫ₚ fst k :=
  ext ((bip.lift_fst_seq _ _ _).trans (bip.lift_snd _ _))

lemma sym_assoc_snd (h : A.Same B) (k : B.Same D) :
    (Iso.sumAssoc h k).symm.proj ≫ₚ snd _ = snd (h.sumRight k) ≫ₚ snd k :=
  ext (bip.lift_snd _ _)

lemma mul_seq_mul {Y : Row C} (p : X.Proj A) (q : A.Proj B) (r : Y.Proj D) (s : D.Proj E) :
    p.mul r ≫ₚ q.mul s = (p ≫ₚ q).mul (r ≫ₚ s) :=
  ext (tMap_seq_tMap _ _ _ _)

lemma refl_mul (A B : Row C) : (refl A).mul (refl B) = refl (A * B) :=
  ext (tMap_aid _ _)

lemma mulSum_fst (A : Row C) (h : B.Same D) :
    (Iso.mulSum A h).proj ≫ₚ fst _ = (refl A).mul (fst h) :=
  ext ((tLeft A.obj).bipIso_hom_fst _ _)

lemma sumMul_fst (h : A.Same B) (D : Row C) :
    (Iso.sumMul h D).proj ≫ₚ fst _ = (fst h).mul (refl D) :=
  ext ((tRight D.obj).bipIso_hom_fst _ _)

lemma mulSum_snd (A : Row C) (h : B.Same D) :
    (Iso.mulSum A h).proj ≫ₚ snd _ = (refl A).mul (snd h) :=
  ext ((tLeft A.obj).bipIso_hom_snd _ _)

lemma sumMul_snd (h : A.Same B) (D : Row C) :
    (Iso.sumMul h D).proj ≫ₚ snd _ = (snd h).mul (refl D) :=
  ext ((tRight D.obj).bipIso_hom_snd _ _)

end Bin
end Proj
end OAI.NumberTheory.Langlands.Row

namespace OAI.NumberTheory.Langlands.Row.Fork

open Proj Bin

variable {C : Ac} [Tensor C] [Rows C]
variable {A : Row C} (p : A.Fork)

lemma dim : A.dim = p.L.dim + p.R.dim := p.iso.dim_eq.trans (dim_sum _)

lemma prob_pos : 0 < p.prob := div_pos p.L.dim_pos A.dim_pos

lemma one_sub_prob : 1 - p.prob = p.R.dim / A.dim := by
  rw [prob, sub_div' A.dim_ne_zero, p.dim, one_mul, add_sub_cancel_left]

lemma prob_lt_one : p.prob < 1 :=
  sub_pos.mp (p.one_sub_prob.symm ▸ div_pos p.R.dim_pos A.dim_pos)

lemma left : A.Same p.L := p.proj.same
lemma right : A.Same p.R := p.left.trans p.same

def second : A.Proj p.R := p.iso.proj ≫ₚ snd _

def graft (q : p.L.Fork) : A.Fork :=
  let h := q.right.symm.trans p.same
  ⟨q.L, h.sum, q.same.sumRight h,
    p.iso.trans ((q.iso.sum (.refl _) _).trans (.sumAssoc q.same h))⟩

def attach (q : p.R.Fork) : A.Fork :=
  let h := p.same.trans q.left
  ⟨h.sum, q.R, h.sumLeft q.same,
    p.iso.trans (((Iso.refl _).sum q.iso _).trans (.symm (.sumAssoc h q.same)))⟩

lemma graft_proj (q : p.L.Fork) :
    (p.graft q).proj = p.proj ≫ₚ q.proj := by
  simp only [proj, graft, proj_trans, proj_sum, assoc, assoc_fst, sum_fst_seq]

lemma attach_proj (q : p.R.Fork) :
    (p.attach q).proj = p.iso.proj ≫ₚ (Proj.refl _).sum q.proj _ (p.same.trans q.left) := by
  unfold attach proj
  apply ext_sum (h := p.same.trans q.left)
  · simp only [proj_trans, proj_sum, assoc, sym_assoc_fst_fst, sum_fst, proj_refl]
  · simp only [proj_trans, proj_sum, assoc, sym_assoc_fst_snd, sum_snd_seq, sum_snd]

def mulLeft (p : A.Fork) (B : Row C) : (B * A).Fork :=
  ⟨_, _, (Same.refl B).mul p.same,
   ((Iso.refl _).mul p.iso).trans (Iso.mulSum ..)⟩

lemma mulLeft_proj (B : Row C) :
    (p.mulLeft B).proj = (Proj.refl B).mul p.proj := by
  simp only [proj, mulLeft, proj_trans, proj_mul, assoc, mulSum_fst, mul_seq_mul, seq_refl,
    proj_refl]

lemma mulLeft_second (B : Row C) :
    (p.mulLeft B).second = (Proj.refl B).mul p.second := by
  simp only [second, mulLeft, proj_trans, proj_mul, assoc, mulSum_snd, mul_seq_mul, seq_refl,
    proj_refl]

def mulRight (B : Row C) : (A * B).Fork :=
  ⟨_, _, p.same.mul (Same.refl B),
   (p.iso.mul (Iso.refl _)).trans (Iso.sumMul ..)⟩

lemma mulRight_proj (B : Row C) :
    (p.mulRight B).proj = p.proj.mul (Proj.refl B) := by
  simp only [proj, mulRight, proj_trans, proj_mul, assoc, sumMul_fst, mul_seq_mul, seq_refl,
    proj_refl]

lemma mulRight_second (B : Row C) :
    (p.mulRight B).second = p.second.mul (Proj.refl B) := by
  simp only [second, mulRight, proj_trans, proj_mul, assoc, sumMul_snd, mul_seq_mul, seq_refl,
    proj_refl]

/-- Elemental submodularity with the common block presented as a fork. -/
lemma submod_left {B X : Row C}
    {v : ∀ {Y}, X.Proj Y → ℝ} (hv : Submodular v) (h : A.Same B) (q : X.Proj h.sum) :
    v q + v (q ≫ₚ fst _ ≫ₚ p.proj) ≤
      v (q ≫ₚ fst _) + v (q ≫ₚ p.proj.sum (Proj.refl _) h (p.left.symm.trans h)) := by
  have k := p.right.symm.trans h
  let e := (p.iso.sum (Iso.refl _) h).trans (Iso.sumAssoc p.same k)
  have h1 : e.proj ≫ₚ fst _ = fst h ≫ₚ p.proj := by
    simp only [e, proj, proj_trans, assoc, assoc_fst, proj_sum, sum_fst_seq]
  have h2 : e.proj ≫ₚ snd _ ≫ₚ fst k = fst h ≫ₚ p.second := by
    simp only [e, second, proj_trans, assoc, assoc_snd_fst, proj_sum, sum_fst_seq]
  have h3 : e.proj ≫ₚ snd _ ≫ₚ snd k = snd h := by
    simp only [e, proj_trans, assoc, assoc_snd_snd, proj_sum, sum_snd, proj_refl, seq_refl]
  have h12 : e.proj ≫ₚ take₁₂ p.same k = fst h ≫ₚ p.iso.proj := by
    apply ext_sum (h := p.same)
    · rw [assoc, take₁₂, sum_fst, seq_refl, h1, assoc, proj]
    · rw [assoc, take₁₂, sum_snd, h2, assoc, second]
  have h13 : e.proj ≫ₚ take₁₃ p.same k = p.proj.sum (Proj.refl _) h (p.same.trans k) := by
    apply ext_sum (h := p.same.trans k)
    · rw [assoc, take₁₃, sum_fst, seq_refl, h1, sum_fst]
    · rw [assoc, take₁₃, sum_snd, h3, sum_snd, seq_refl]
  have z := hv.three p.same k (q ≫ₚ e.proj)
  rw [hv.post, assoc, assoc, assoc, h1, h12, h13, ← assoc q _ p.iso.proj, hv.post] at z
  exact z

/-- Split A⊗A to retain only L⊗L. -/
def both := (p.mulLeft A).graft (p.mulRight p.L)

/-- Split A⊗A to discard only R⊗R. -/
def either := (p.mulLeft A).attach (p.mulRight p.R)

lemma prob_both : p.both.prob = p.prob * p.prob := by
  change (p.L * p.L).dim / (A * A).dim = _
  rw [prob, dim_mul, dim_mul, div_mul_div_comm]

lemma prob_either : p.either.prob = p.prob + p.prob - p.prob * p.prob := by
  have h : 1 - p.either.prob = (1 - p.prob) * (1 - p.prob) := by
    rw [one_sub_prob, one_sub_prob, div_mul_div_comm]
    change (p.R * p.R).dim / _ = _
    rw [dim_mul, dim_mul]
  linarith only [h]

lemma attach_fst (q : p.R.Fork) :
    (p.attach q).proj ≫ₚ fst (p.same.trans q.left) = p.proj := by
  rw [attach_proj]
  erw [assoc, sum_fst, seq_refl]
  rfl

lemma attach_snd (q : p.R.Fork) :
    (p.attach q).proj ≫ₚ snd (p.same.trans q.left) = p.second ≫ₚ q.proj := by
  rw [attach_proj]
  erw [assoc, sum_snd, second, assoc]

lemma cross_proj :
    p.either.proj ≫ₚ (p.mulRight p.L).proj.sum (Proj.refl _)
      ((p.mulLeft A).same.trans (p.mulRight p.R).left) ((Same.refl p.L).mul p.same) =
    p.proj.mul (Proj.refl A) ≫ₚ (p.mulLeft p.L).iso.proj := by
  apply ext_sum (h := (p.mulLeft p.L).same)
  · erw [assoc, sum_fst, ← assoc, attach_fst (p.mulLeft A) (p.mulRight p.R), mulLeft_proj, mulRight_proj,
      mul_seq_mul, refl_seq, seq_refl]
    erw [assoc, ← proj, mulLeft_proj, mul_seq_mul, refl_seq, seq_refl]
  · erw [assoc, sum_snd, seq_refl, attach_snd (p.mulLeft A) (p.mulRight p.R), mulLeft_second, mulRight_proj,
      mul_seq_mul, refl_seq, seq_refl]
    erw [assoc, ← second, mulLeft_second, mul_seq_mul, refl_seq, seq_refl]

lemma submod_cross {v : ∀ {Y}, (A * A).Proj Y → ℝ} (hv : Submodular v) :
    v p.either.proj + v p.both.proj ≤
      v ((Proj.refl A).mul p.proj) + v (p.proj.mul (Proj.refl A)) := by
  have z := (p.mulRight p.L).submod_left hv
    ((p.mulLeft A).same.trans (p.mulRight p.R).left) p.either.proj
  erw [cross_proj, hv.post, ← assoc, attach_fst (p.mulLeft A) (p.mulRight p.R), ← graft_proj, mulLeft_proj] at z
  exact z

end OAI.NumberTheory.Langlands.Row.Fork
