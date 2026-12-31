module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Book.Chart
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stock
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pair

/-!
# Pairing books
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F : N} {A B : Shape} {ι κ τ : Type}

namespace Book
variable {g : Gallery D}

variable (b : Book g ι m) (t : Book g κ n)

abbrev pairSite : (m.pair n).A.pos ↪ g.Site (ι ⊕ κ) :=
  (b.site.sumMap t.site).trans (Equiv.sumProdDistrib ..).symm.toEmbedding

@[instance_reducible]
def pair : Book g (ι ⊕ κ) (m.pair n) where
  site := b.pairSite t
  stack := by
    have h : (fun a => g.perm (b.pairSite t a).2) = Sum.elim b.p t.p :=
      funext fun i => by cases i <;> rfl
    have k : (fun a => (g.v (b.pairSite t a).2).2) = Sum.elim b.c t.c :=
      funext fun i => by cases i <;> rfl
    rw [h, k]
    exact b.stack.pair t.stack

lemma left : (b.reindex (.inl)).Into (b.pair t) (.left ..) := fun _ => rfl
lemma right : (t.reindex (.inr)).Into (b.pair t) (.right ..) := fun _ => rfl

lemma support_pair_inl (i x) :
    (Sum.inl i, x) ∈ (b.pair t).support ↔ (i,x) ∈ b.support := by
  constructor
  · rintro ⟨a|a, h⟩
    · exact ⟨a, Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (Prod.mk.inj h).2⟩
    · cases congrArg Prod.fst h
  · rintro ⟨a,h⟩; exact ⟨.inl a, congrArg (Prod.map Sum.inl id) h⟩

lemma support_pair_inr (i x) :
    (Sum.inr i, x) ∈ (b.pair t).support ↔ (i,x) ∈ t.support := by
  constructor
  · rintro ⟨a|a, h⟩
    · cases congrArg Prod.fst h
    · exact ⟨a, Prod.ext (Sum.inr.inj (congrArg Prod.fst h)) (Prod.mk.inj h).2⟩
  · rintro ⟨a,h⟩; exact ⟨.inr a, congrArg (Prod.map Sum.inr id) h⟩

lemma X_pair : (b.pair t).X = M.attach b.X 0 t.X := by
  rw [M.attach_zero_block]
  ext (i|i) (j|j) : 1
  · exact congrArg (fun z => z i j) ((b.left t).X.trans (X_reindex ..))
  · exact (b.pair t).split_X _ _ (by nofun)
  · exact (b.pair t).split_X _ _ (by nofun)
  · exact congrArg (fun z => z i j) ((b.right t).X.trans (X_reindex ..))

lemma aim_pair : (b.pair t).aim = M.box b.aim t.aim := by
  classical
  ext (i|i) (j|j) : 1
  · change _ = b.aim _ _
    rw [aim_apply, aim_apply]
    change (if Sum.inl _ = Sum.inl j then _ else _) = _
    simp only [Sum.inl.injEq]
    rfl
  · exact (b.pair t).split_aim _ _ (by nofun)
  · exact (b.pair t).split_aim _ _ (by nofun)
  · change _ = t.aim _ _
    rw [aim_apply, aim_apply]
    change (if Sum.inr _ = Sum.inr j then _ else _) = _
    simp only [Sum.inr.injEq]
    rfl

lemma swing_pair [Fintype ι] [Fintype κ] (X Y) :
    (b.pair t).swing (M.attach X 0 Y) = M.attach (b.swing X) 0 (t.swing Y) := by
  rw [swing, aim_pair, X_pair, M.sandwich_box, Matrix.mul_zero, Matrix.zero_mul,
    ← M.attach_add, add_zero]
  rfl

lemma Into.pair {b : Book g ι m} {t : Book g κ n} {b' : Book g ι d} {t' : Book g κ l} {i : m.Emb d} {j : n.Emb l}
    (h : b.Into b' i) (h' : t.Into t' j) :
    (b.pair t).Into (b'.pair t') (i.pair j) := by
  rintro (a|a)
  · exact congrArg (Prod.map Sum.inl id) (h a)
  · exact congrArg (Prod.map Sum.inr id) (h' a)

end Book
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
