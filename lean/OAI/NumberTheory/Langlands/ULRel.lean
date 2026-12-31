module

public import OAI.NumberTheory.Langlands.RelA.RelWhisker
public import OAI.NumberTheory.Langlands.ULPlan.Tensor

public import OAI.NumberTheory.Langlands.RelA.Rank
public import OAI.NumberTheory.Langlands.UltralimitLengthConvergence

/-!
# Linear relations through length-ultralimit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open CategoryTheory.Langlands


open RelA
open scoped Ac

universe u v
variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C)

theorem eval_bipIso (i : I) (A B : P.Seq) : (P.eval i).bipIso A B = IsoA.refl _ := by
  apply IsoA.ext
  apply bip.ext_in
  · rw [AF.bipIso_hom_fst, IsoA.refl_hom, Mor.aid_seq]; rfl
  · rw [AF.bipIso_hom_snd, IsoA.refl_hom, Mor.aid_seq]; rfl

variable [Serre.Available.{max u v}]

theorem q_bipIso (A B : P.Seq) : P.q.bipIso A B = IsoA.refl _ := by
  apply IsoA.ext
  apply bip.ext_in
  · rw [AF.bipIso_hom_fst, IsoA.refl_hom, Mor.aid_seq]; rfl
  · rw [AF.bipIso_hom_snd, IsoA.refl_hom, Mor.aid_seq]; rfl

variable (X Y Z W : P.cat)
variable (r : ∀ i, RelA (X.rep i) (Y.rep i))

def rel : RelA X Y :=
  ofSb (P.sub (bip X Y) fun i => (r i).sb)

theorem sb_rel : (P.rel X Y r).sb = P.sub (bip X Y) fun i => (r i).sb :=
  sb_ofSb _

def rawRel : RelA (P.repr X) (P.repr Y) :=
  ofSb (P.rawSub (bip X Y) fun i => (r i).sb)

theorem eval_rawRel (i : I) : (P.eval i).relMap (P.rawRel X Y r) = r i := by
  unfold rawRel
  rw [AF.relMap_ofSb, eval_bipIso, IsoA.refl_hom, Mor.aid_push, eval_rawSub, ofSb_sb]

theorem rel_eq (R : RelA (P.repr X) (P.repr Y))
    (h : ∀ i, (P.eval i).relMap R = r i) : P.rel X Y r = P.q.relMap R := by
  rw [← ofSb_sb R] at *
  rw [AF.relMap_ofSb, q_bipIso, IsoA.refl_hom, Mor.aid_push]
  unfold rel
  congr 1
  refine P.sub_eq _ R.sb fun i => ?_
  rw [← h i, AF.relMap_ofSb, eval_bipIso, IsoA.refl_hom, Mor.aid_push, sb_ofSb]

theorem rel_def : P.rel X Y r = P.q.relMap (P.rawRel X Y r) :=
  P.rel_eq X Y r _ (P.eval_rawRel X Y r)

theorem rel_asRel (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    P.rel X Y (fun i => (f i).asRel) = (P.map X Y f).asRel := by
  rw [← sb_inj, sb_rel]
  exact P.sub_graph ..

theorem rel_refl : P.rel X X (fun i => refl (X.rep i)) = refl X := by
  simp only [← aid_asRel, P.rel_asRel, P.map_aid]

theorem rel_seq (s : ∀ i, RelA (Y.rep i) (Z.rep i)) :
    P.rel X Z (fun i => r i ≫ᵣ s i) = P.rel X Y r ≫ᵣ P.rel Y Z s := by
  rw [rel_def (r := r), rel_def (r := s), ← P.q_exact.relMap_seq]
  refine P.rel_eq _ _ _ _ fun i => ?_
  rw [(P.eval_exact i).relMap_seq, eval_rawRel, eval_rawRel]

theorem rel_flip :
    P.rel Y X (fun i => (r i).flip) = (P.rel X Y r).flip := by
  rw [rel_def (r := r), ← AF.relMap_flip]
  refine P.rel_eq _ _ _ _ fun i => ?_
  rw [AF.relMap_flip, eval_rawRel]

theorem sub_rel_push (s : ∀ i, Sb (X.rep i)) :
    P.sub Y (fun i => (r i).push (s i)) = (P.rel X Y r).push (P.sub X s) := by
  conv_rhs => unfold sub
  rw [rel_def, ← P.q_exact.sub_rel_push]
  refine P.sub_eq _ _ fun i => ?_
  rw [(P.eval_exact i).sub_rel_push, eval_rawRel, eval_rawSub]

theorem sub_rel_pull (s : ∀ i, Sb (Y.rep i)) :
    P.sub X (fun i => (r i).pull (s i)) = (P.rel X Y r).pull (P.sub Y s) := by
  conv_rhs => unfold sub
  rw [rel_def, ← P.q_exact.sub_rel_pull]
  refine P.sub_eq _ _ fun i => ?_
  rw [(P.eval_exact i).sub_rel_pull, eval_rawRel, eval_rawSub]

theorem sub_rel_dom :
    P.sub X (fun i => (r i).dom) = (P.rel X Y r).dom := by
  rw [rel_def, ← P.q_exact.sub_rel_dom]
  refine P.sub_eq _ _ fun i => ?_
  rw [(P.eval_exact i).sub_rel_dom, eval_rawRel]

theorem sub_rel_ker :
    P.sub X (fun i => (r i).ker) = (P.rel X Y r).ker := by
  rw [rel_def, ← P.q_exact.sub_rel_ker]
  refine P.sub_eq _ _ fun i => ?_
  rw [(P.eval_exact i).sub_rel_ker, eval_rawRel]

theorem sub_rel_range :
    P.sub Y (fun i => (r i).range) = (P.rel X Y r).range := by
  rw [rel_def, ← P.q_exact.sub_rel_range]
  refine P.sub_eq _ _ fun i => ?_
  rw [(P.eval_exact i).sub_rel_range, eval_rawRel]

theorem sub_rel_mulVal :
    P.sub Y (fun i => (r i).mulVal) = (P.rel X Y r).mulVal := by
  rw [rel_def, ← P.q_exact.sub_rel_mulVal]
  refine P.sub_eq _ _ fun i => ?_
  rw [(P.eval_exact i).sub_rel_mulVal, eval_rawRel]

omit [Serre.Available] in
private theorem sq_eq {A : Ac} [Abel A] {X Y : A} {r s : RelA X Y}
    (h : r.Square s (.refl _) (.refl _)) : r = s := by simpa using h.eq

theorem rel_prod (s : ∀ i, RelA (Z.rep i) (W.rep i)) :
    P.rel (bip X Z) (bip Y W) (fun i => (r i).prod (s i)) =
      (P.rel X Y r).prod (P.rel Z W s) := by
  rw [rel_def (r := r), rel_def (r := s)]
  have h := P.q_exact.relMap_prod_natural (P.rawRel X Y r) (P.rawRel Z W s)
  rw [q_bipIso, q_bipIso] at h
  refine Eq.trans ?_ (sq_eq h)
  refine P.rel_eq _ _ _ _ fun i => ?_
  have g := (P.eval_exact i).relMap_prod_natural (P.rawRel X Y r) (P.rawRel Z W s)
  rw [eval_bipIso, eval_bipIso, eval_rawRel, eval_rawRel] at g
  exact sq_eq g

section
variable [∀ i, SemTensor (C i)] [∀ i, TensorExact (C i)]
  [P.full.MulClosed] [P.Monoidal]

theorem rel_twist (s : ∀ i, RelA (Z.rep i) (W.rep i)) :
    P.rel (X ⊗ₒ Z) (Y ⊗ₒ W) (fun i => (r i).twist (s i)) =
      (P.rel X Y r).twist (P.rel Z W s) := by
  rw [rel_def (r := r), rel_def (r := s)]
  refine Eq.trans ?_ (sq_eq (Square.relMap_twist P.qST P.q_exact
    (P.rawRel X Y r) (P.rawRel Z W s))).symm
  refine P.rel_eq _ _ _ _ fun i => ?_
  rw [← eval_rawRel P X Y r i, ← eval_rawRel P Z W s i]
  exact (sq_eq (Square.relMap_twist (P.evalST i) (P.eval_exact i)
    (P.rawRel X Y r) (P.rawRel Z W s))).symm

end

open Filter Topology

variable {P}

theorem Transfers.rel_defect {k : ∀ i, Length (C i) ℝ} {L : Length P.cat ℝ}
    (h : P.Transfers k L) :
    Tendsto (fun i => (r i).defect (k i)) U.f (𝓝 ((P.rel X Y r).defect L)) := by
  simp only [RelA.defect, RelA.rank_eq_dom, ← sub_rel_dom, ← sub_rel_ker]
  exact ((h X).add (h Y)).sub (tendsto_const_nhds.mul ((h.sb ..).sub (h.sb ..)))

end OAI.NumberTheory.Langlands.ULPlan

namespace OAI.NumberTheory.Langlands.RelA

variable {C : Ac} [Abel C] {X Y : C}

theorem iso_ext_rel {e f : IsoA X Y} (h : e.hom.asRel = f.hom.asRel) : e = f := by
  apply IsoA.ext
  refine Mor.ext fun x => ?_
  exact (congrArg (fun r => r.rel x (f.hom x)) h).symm.mp rfl

theorem defect_zero_iff {ℓ : Length C ℝ} (h : ℓ.Faithful) (r : RelA X Y) :
    r.defect ℓ = 0 ↔ ∃ e : IsoA X Y, e.hom.asRel = r := by
  constructor
  · intro g
    have sx := r.src_le_defect ℓ
    have sy := r.tgt_le_defect ℓ
    have dm : r.dom = ⊤ := by
      by_contra hn
      have b := h.sb_strictMono X (lt_top_iff_ne_top.mpr hn)
      rw [ℓ.sb_top] at b
      linarith [r.rank_le_dom ℓ]
    have mb : r.mulVal = ⊥ :=
      h.sb_eq_zero.mp (le_antisymm ((r.mulVal_le_defect ℓ).trans g.le) (ℓ.sb_nonneg _))
    obtain ⟨f, rfl⟩ := r.exists_mor dm mb
    have i : f.IsIso := by
      rw [h.isIso_iff, ← rank_asRel]
      constructor
      · linarith [f.asRel.rank_le_src ℓ]
      · linarith [f.asRel.rank_le_tgt ℓ]
    exact ⟨i.iso, rfl⟩
  · rintro ⟨e,rfl⟩
    exact defect_isIso _ e.hom_isIso

end OAI.NumberTheory.Langlands.RelA
