module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate.RelationCore

/-!
# Calculus of columns
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate

open scoped Ac

variable {V : Ac.{0}} {A B C X Y Z : V} {M N O : Type}

@[simp] lemma dot_single (r : M → Mor A B) (m) (f : Mor Y A) :
    dot r (Finsupp.single m f) = f ≫ₐ r m :=
  Finsupp.liftAddHom_apply_single ..

@[simp] lemma fold_single (i : M → N) (m) (f : Mor Y A) :
    fold i (Finsupp.single m f) = Finsupp.single (i m) f :=
  Finsupp.mapDomain_single ..

@[simp] lemma restrict_single (p : Mor Z Y) (m : M) (f : Mor Y A) :
    restrict p (Finsupp.single m f) = Finsupp.single m (p ≫ₐ f) :=
  Finsupp.mapRange_single (hf := map_zero (Mor.preHom p)) ..

@[simp] lemma send_single (q : Mor A B) (m : M) (f : Mor Y A) :
    send q (Finsupp.single m f) = Finsupp.single m (f ≫ₐ q) :=
  Finsupp.mapRange_single (hf := map_zero (Mor.postHom q)) ..

lemma seq_dot (p : Mor Z Y) (r : M → Mor A B) (v : Vec M Y A) :
    p ≫ₐ dot r v = dot r (restrict p v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ a b => rw [map_add, Mor.seq_add, a, b, map_add, map_add]
  | single => simp

lemma dot_seq (r : M → Mor A B) (v : Vec M Y A) (q : Mor B C) :
    dot r v ≫ₐ q = dot (fun m => r m ≫ₐ q) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ a b => rw [map_add, Mor.add_seq, a, b, map_add]
  | single => simp

lemma dot_fold (r : N → Mor A B) (i : M → N) (v : Vec M Y A) :
    dot r (fold i v) = dot (fun m => r (i m)) v := by
  induction v using Finsupp.induction_linear with
  | add _ _ a b => simp only [map_add, a, b]
  | _ => simp

lemma dot_send (r : M → Mor B C) (q : Mor A B) (v : Vec M Y A) :
    dot r (send q v) = dot (fun m => q ≫ₐ r m) v := by
  induction v using Finsupp.induction_linear with
  | add _ _ a b => simp only [map_add, a, b]
  | _ => simp

lemma restrict_fold (p : Mor Z Y) (i : M → N) (v : Vec M Y A) :
    restrict p (fold i v) = fold i (restrict p v) := by
  induction v using Finsupp.induction_linear with
  | add _ _ a b => simp only [map_add, a, b]
  | _ => simp

lemma send_fold (q : Mor A B) (i : M → N) (v : Vec M Y A) :
    send q (fold i v) = fold i (send q v) := by
  induction v using Finsupp.induction_linear with
  | add _ _ a b => simp only [map_add, a, b]
  | _ => simp

lemma fold_fold (j : N → O) (i : M → N) (v : Vec M Y A) :
    fold j (fold i v) = fold (fun m => j (i m)) v := by
  induction v using Finsupp.induction_linear with
  | add _ _ a b => simp only [map_add, a, b]
  | _ => simp

lemma fold_id (v : Vec M Y A) :
    fold (fun m => m) v = v := by
  induction v using Finsupp.induction_linear with
  | add _ _ a b => simp only [map_add, a, b]
  | _ => simp

lemma restrict_restrict (q : Mor X Z) (p : Mor Z Y) (v : Vec M Y A) :
    restrict q (restrict p v) = restrict (q ≫ₐ p) v :=
  Finsupp.ext fun _ => (Mor.seq_assoc _ _ _).symm

lemma restrict_aid (v : Vec M Y A) : restrict (aid Y) v = v :=
  Finsupp.ext fun _ => Mor.aid_seq _

lemma send_send (q : Mor B C) (p : Mor A B) (v : Vec M Y A) :
    send q (send p v) = send (p ≫ₐ q) v :=
  Finsupp.ext fun _ => Mor.seq_assoc _ _ _

lemma send_aid (v : Vec M Y A) : send (aid A) v = v :=
  Finsupp.ext fun _ => Mor.seq_aid _

lemma send_restrict (q : Mor A B) (p : Mor Z Y) (v : Vec M Y A) :
    send q (restrict p v) = restrict p (send q v) :=
  Finsupp.ext fun _ => Mor.seq_assoc _ _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate
