module

public import OAI.NumberTheory.Langlands.RawPP.PPOps
public import OAI.NumberTheory.Langlands.CutsModel

@[expose] public section

namespace OAI.NumberTheory.Langlands.RawPP.Model

variable {C : Ac} {S : RawPP C} (M : S.Model) {X Y Z : C}

@[pp_chase] theorem mem_prod (p : S.pred X) (q : S.pred Y) (v) :
    M.mem (S.prod p q) v ↔ M.mem p (M.act bip.fst v) ∧ M.mem q (M.act bip.snd v) := by
  simp [prod]

@[simp] theorem pair_mem_prod (p : S.pred X) (q : S.pred Y) (x y) :
    M.mem (S.prod p q) (M.pair x y) ↔ M.mem p x ∧ M.mem q y := by
  simp [mem_prod]

@[pp_chase] theorem mem_graph (f : Mor X Y) (v) :
    M.mem (S.graph f) v ↔ M.act f (M.act bip.fst v) = M.act bip.snd v := by
  simp [graph, pp_chase]

@[simp] theorem pair_mem_graph (f : Mor X Y) (x y) :
    M.mem (S.graph f) (M.pair x y) ↔ M.act f x = y := by
  simp [mem_graph]

variable (R : S.pred (bip X Y))

@[pp_chase] theorem mem_seq (T : S.pred (bip Y Z)) (v) :
    M.mem (S.seq R T) v ↔ ∃ y,
      M.mem R (M.pair (M.act bip.fst v) y) ∧
      M.mem T (M.pair y (M.act bip.snd v)) := by
  simp [seq, pp_chase]

theorem pair_mem_seq (T : S.pred (bip Y Z)) (x z) :
    M.mem (S.seq R T) (M.pair x z) ↔
      ∃ y, M.mem R (M.pair x y) ∧ M.mem T (M.pair y z) := by
  simp [mem_seq]

@[pp_chase] theorem mem_rev (v) :
    M.mem (S.rev R) v ↔ M.mem R (M.pair (M.act bip.snd v) (M.act bip.fst v)) := by
  simp [rev]

@[simp] theorem pair_mem_rev (y x) :
    M.mem (S.rev R) (M.pair y x) ↔ M.mem R (M.pair x y) := by
  simp [mem_rev]

@[pp_chase] theorem mem_image (p : S.pred X) (y) :
    M.mem (S.image R p) y ↔ ∃ x, M.mem p x ∧ M.mem R (M.pair x y) := by
  simp [image, pp_chase]
  exact exists_congr fun _ => and_comm

@[pp_chase] theorem mem_dom (x) :
    M.mem (S.dom R) x ↔ ∃ y, M.mem R (M.pair x y) := by
  simp [dom, pp_chase]

@[pp_chase] theorem mem_ran (y) :
    M.mem (S.ran R) y ↔ ∃ x, M.mem R (M.pair x y) := by
  simp [ran, pp_chase]

@[pp_chase, simp] theorem mem_ker (x) :
    M.mem (S.ker R) x ↔ M.mem R (M.pair x 0) := by
  simp [ker, pp_chase]

@[pp_chase, simp] theorem mem_mulVal (y) :
    M.mem (S.mulVal R) y ↔ M.mem R (M.pair 0 y) := by
  simp [mulVal, pp_chase]

end OAI.NumberTheory.Langlands.RawPP.Model
