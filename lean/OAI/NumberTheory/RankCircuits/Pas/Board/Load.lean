module
public import OAI.NumberTheory.RankCircuits.Pas.Numbers
public import OAI.NumberTheory.RankCircuits.Pas.Board.Matrix

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth
open Igneous (pencilWidth shearBase)

variable {S A : Obj.{0}} {m : ℕˢ}

/-- Size condition for an integer spectator matrix. -/
@[trop_unfold] def LoadsMat (P : zMat S) : Prop :=
  zHt P ≼ₐ[pasFuel] pencilWidth

def LoadsOn (r : ℝˢ) (z : S ⟶ᵢ fixed ℤ) : Prop :=
  ∀ s, (z s : ℝˢ) ≼ₐ[pasFuel] r

/-- Size condition for entering a dial. -/
abbrev LoadsRaw (k : S ⟶ᵢ fixed ℤ) := LoadsOn shearBase k

/-- Size condition for synthesis in steps of `drive`. -/
abbrev Loads (z : S ⟶ᵢ fixed ℤ) := LoadsOn pencilWidth z

namespace LoadsOn

variable {r : ℝˢ} {z w : S ⟶ᵢ fixed ℤ} {a : ℤˢ}

lemma zero : LoadsOn r (0 : S ⟶ᵢ fixed ℤ) := by intro s; simp; trop

lemma add (hz : LoadsOn r z) (hw : LoadsOn r w) : LoadsOn r (z+w) := by
  intro s; rw [Arr.add_apply]; push_cast; trop only [hz s,hw s]

lemma neg (hz : LoadsOn r z) : LoadsOn r (-z) := by
  intro s; rw [Arr.neg_apply]; push_cast; trop only [hz s]

lemma sub (hz : LoadsOn r z) (hw : LoadsOn r w) : LoadsOn r (z-w) :=
  sub_eq_add_neg z w ▸ hz.add hw.neg

lemma smul (hz : LoadsOn r z) (ha : (a : ℝˢ) ≼ₐ[pasFuel] 1) : LoadsOn r (a • z) := by
  intro s; rw [Arr.smul_apply]; push_cast; trop only [hz s,ha]

lemma const (ha : (a : ℝˢ) ≼ₐ[pasFuel] r) : LoadsOn r (iconst S a) := by
  intro s; rw [iconst_apply]; exact ha

lemma comp (hz : LoadsOn r z) (f : A ⟶ᵢ S) : LoadsOn r (icomp z f) := by
  intro s; rw [icomp_apply]; exact hz _

lemma raw (hz : Loads z) : LoadsRaw z := by intro s; trop only [hz s]

lemma driven (hz : Loads z) : LoadsRaw (drive • z) := by
  intro s; rw [Arr.smul_apply]; push_cast; trop only [hz s]

end LoadsOn

lemma hpNode_bdd (x : HP S (HFin m)) (s : S) :
    0 ≤ (hpNode x s : ℝˢ) ∧ (hpNode x s : ℝˢ) < m := by
  standardize; norm_num

lemma Vol.node (hm : Vol m) (x : HP S (HFin m)) : Loads (hpNode x) := by
  intro s; trop only [hm, hpNode_bdd x s]

lemma loads_tickMany {z : S ⟶ᵢ fixed ℝ} (hz : ∀ s, z s ≼ₐ[pasFuel] 1) :
    Loads (tickMany z) := by
  intro s; rw [tickMany_apply]; trop only [hz s]

example {z : S ⟶ᵢ fixed ℤ} (hz : Loads z) : LoadsRaw (-(drive • z)) := hz.driven.neg


lemma zHt_inf [hs : HFinite S] [ha : HFinite A] (x : HP S A) (P : zMat A) :
    zHt (hpInf x P) ≤ zHt P := by
  standardize with hs ha
  let := Fintype.ofFinite S
  let := Fintype.ofFinite A
  exact zHeight_infM x P

lemma LoadsMat.inf [HFinite S] [HFinite A] (x : HP S A) {P : zMat A}
    (hP : LoadsMat P) : LoadsMat (hpInf x P) := by
  trop only [hP,zHt_inf x P,zHt_nonneg (hpInf x P)]

lemma LoadsMat.of_limited {P : zMat S} (h : zHt P ≼ 1) : LoadsMat P := by
  trop only [h]

variable [HIdx S]

lemma LoadsMat.zero : LoadsMat (0 : zMat S) := by
  apply of_limited; rw [zHt_zero]; trop

lemma LoadsMat.one : LoadsMat (1 : zMat S) := by
  apply of_limited; rw [zHt_one]; trop

lemma LoadsMat.neg {P : zMat S} (hP : LoadsMat P) : LoadsMat (-P) := by
  unfold LoadsMat; rw [zHt_neg]; exact hP

lemma LoadsMat.add {P Q : zMat S} (hP : LoadsMat P) (hQ : LoadsMat Q) :
    LoadsMat (P+Q) := by trop only [hP,hQ,zHt_add P Q,zHt_nonneg (P+Q)]

lemma LoadsMat.mul {P Q : zMat S} (hP : LoadsMat P) (hQ : LoadsMat Q) :
    LoadsMat (P*Q) := by trop only [hP,hQ,zHt_mul P Q,zHt_nonneg (P*Q)]


lemma Vol.shift (hm : Vol m) (x : HP S (HFin m))
    {z : S ⟶ᵢ fixed ℤ} (hz : LoadsRaw z) : LoadsMat (hpShift x z) := by
  have he : hexp (hlog (Igneous.expU 6000)) = Igneous.expU 6000 := by
    have h : 0 < Igneous.expU 6000 := by trop
    standardize with h; exact Real.exp_log h
  rw [Igneous.log_expU] at he
  have hb := zHt_hpShift x z (u := Igneous.U ^ (6001:ℕ)) (by trop) (fun s => by
    rw [he]
    have h1 : (1:ℝˢ) ≤ m := by
      have t : Nonempty (HFin m) := ⟨x s⟩
      standardize with t
      exact_mod_cast (Classical.choice t).pos
    exact le_trans (show _ ≤ Igneous.expU 6000 by trop only [hz s])
      (le_mul_of_one_le_left (by trop) h1))
  trop only [hm,hb,zHt_nonneg (hpShift x z)]

end OAI.NumberTheory.RankCircuits.Pas
