module
public import OAI.NumberTheory.ShaFiniteness.Op.ShortKernel
public import OAI.NumberTheory.ShaFiniteness.FS.Rank

/-!
# Rank formula from nondegeneracy at units
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.SpecAction
open OAI.NumberTheory.RankCircuits NSA
open Op OAI.NumberTheory.HeckeWeil.AR Stage Obj

set_option synthInstance.maxSize 4096

variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
variable {C : Stage} {V : C.Obj}
variable [NumberField K] [Nonempty S] {n : ℕˢ} [Fits S n]
variable {act : Op S K G → (V ⟶ₒ V)}
variable (h : SpecAction n act)
variable (full : ∀ A, A.Rat n → A.Pure → IsUnit A → len (act A).range = V.vol)
include h full

theorem rank_lower {A : Op S K G} (a : A.Rat n) (p : A.Pure) :
    V.vol * A.rank ≤ len (act A).range := by
  obtain ⟨B,f,bin,q,m,u,k⟩ := Short.op_complete p
  have b : B.Rat n := (bin.good q.supp).rat
  have cost : len (act B).range ≤ V.vol * ((mask f : Op S K G).rank) := by
    rw [show V.vol = len (⊤ : V.Cut) from rfl, ←h.mask_formula (fun _ _ _ => le_top) f,
      ←Hom.map_top]
    conv_lhs => rw [←m, h.mul b (rat_mask _), Hom.mul_map]
    exact Hom.len_map_le ..
  have sum : V.vol ≤ len (act A).range + len (act B).range := by
    rw [←full _ (a.add b) (p.add q) u, h.add a b, ←len_val]
    refine le_add_of_nonneg_of_le (Cut.len_nonneg _) (len_mono ?_)
    exact Hom.add_map_le le_sup_left le_sup_right
  linarith [congrArg (V.vol * ·) k]

theorem rank_of_full : SpecRank n act where
  toSpecAction := h
  range {A} a p := by
    refine le_antisymm ?_ (h.rank_lower full a p)
    apply le_of_forall_pos_le_add
    intro ε e
    have v := V.vol_nonneg
    obtain ⟨B,b,q,m,k⟩ := Short.rat_kernel (show 0 < ε / (V.vol+1) by positivity) a p
    have ker : V.vol * B.rank ≤ len (act A).ker := by
      refine (h.rank_lower full b q).trans (len_mono ?_)
      rw [Hom.ker, ←(act A).gc, ←Hom.map_top, ←Hom.mul_map, ←h.mul a b, m, h.zero,
        Hom.zero_map]
    have r : len (act A).range + len (act A).ker = V.vol := by
      simpa only [top_inf_eq, Hom.map_top] using! (act A).rank ⊤
    linarith [mul_le_mul_of_nonneg_left k v, div_pos e (show 0 < V.vol+1 by positivity),
      div_mul_cancel₀ ε (show V.vol+1 ≠ 0 by positivity)]

end OAI.NumberTheory.ShaFiniteness.SpecAction
