module

public import OAI.NumberTheory.Langlands.Recording.Console.Cue
public import OAI.NumberTheory.Langlands.Recording.Read
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Controlling cue complexity. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

variable {I : Type} {C : Ac.{0}} [Tensor C]
    {X Y A X' Y' A' W : Room I C} {k N : ℕ}

theorem dy_rect (a : Row X Y) (b : Col X Y) : X.DyRect Y (knot X Y a b) k := by
  refine ⟨Unit,inferInstance,fun _ => a,b, fun _ _ => aid _,?_,by simp,by simp,?_⟩
  · simpa using (Nat.one_le_pow k 2 (by decide))
  · simp [knot]

theorem dy_sum {f} (h : X.RectSum Y f N) : X.DySum Y f N k := by
  obtain ⟨K,t,a,b,c,h⟩ := h
  exact ⟨K,t,_,c,fun j => dy_rect (a j) (b j),h⟩

theorem dy_patch {f} (h : X.DyRect Y f k)
    (x : Plug X W X') (y : Plug Y W Y') : X'.DyRect Y' (x.patch y f) k := by
  obtain ⟨K,t,a,b,q,c,s,d,e⟩ := h
  refine ⟨K,t,fun v i => fuse (x.left i) (y.left i) (a v i) (aid _),
    fun j => fuse (x.right j) (y.right j) (b j) (aid _),
    fun v j => fuse (y.right j) (y.right j) (q v j) (aid _),c,?_,?_,?_⟩
  · intro v j
    rw [fuse_seq,s,Mor.seq_aid]
  · intro v w j ne
    rw [fuse_seq,d _ _ _ ne]
    simp [fuse]
  · have a0 : f = ∑ v, knot X Y (a v) (fun j => b j ≫ₐ q v j) := by
      funext i j
      simp [e,knot]
    rw [a0,x.patch_sum]
    intro i j
    simp only [Plug.patch_knot,Finset.sum_apply,knot,fuse_seq,Mor.seq_aid]

theorem dy_sum_patch {f} (h : X.DySum Y f N k)
    (x : Plug X W X') (y : Plug Y W Y') : X'.DySum Y' (x.patch y f) N k := by
  obtain ⟨K,t,a,c,d,rfl⟩ := h
  exact ⟨K,t,_,c,fun j => dy_patch (d j) x y,x.patch_sum y _ a⟩

structure Harness (X A : Room I C) where
  row : Row X A
  col : Col X A
  back : Row A X
  down : Col A X
  sq_row (i) : row i ≫ₐ back i = aid _
  sq_col (j) : col j ≫ₐ down j = aid _

namespace Harness

def inc (x : Harness X A) := knot X A x.row x.col

def out (x : Harness X A) := knot A X x.back x.down

theorem loop (x : Harness X A) : x.inc ≫ₛ x.out = X.id := by
  rw [inc,out,knot_chain]
  simp only [x.sq_row,x.sq_col,knot_id]

omit [Tensor C] in
theorem sq_col_seq (x : Harness X A) (j) {U} (f : Mor (X.right j) U) :
    x.col j ≫ₐ x.down j ≫ₐ f = f := by rw [← Mor.seq_assoc,x.sq_col,Mor.aid_seq]

theorem dy {f} (h : X.DyRect Y f k) (x : Harness X A) (y : Harness Y A) :
    A.DyRect A (x.out ≫ₛ f ≫ₛ y.inc) k := by
  obtain ⟨K,t,l,r,q,c,s,d,e⟩ := h
  refine ⟨K,t,fun v i => x.back i ≫ₐ l v i ≫ₐ y.row i,
    fun j => x.down j ≫ₐ r j ≫ₐ y.col j,
    fun v j => y.down j ≫ₐ q v j ≫ₐ y.col j,c,?_,?_,?_⟩
  · intro v j
    simp only [Mor.seq_assoc,y.sq_col_seq]
    rw [← Mor.seq_assoc (q _ _),s]
  · intro v w j ne
    simp only [Mor.seq_assoc,y.sq_col_seq]
    rw [← Mor.seq_assoc (q _ _),d _ _ _ ne,Mor.zero_seq,Mor.seq_zero]
  · intro i j
    simp [out,inc,knot,chain_apply,e,Mor.seq_sum,Mor.sum_seq,tMap_seq_tMap,y.sq_col_seq]

theorem pack {f} (h : X.DySum Y f N k) (x : Harness X A) (y : Harness Y A) :
    A.DySum A (x.out ≫ₛ f ≫ₛ y.inc) N k := by
  obtain ⟨K,t,a,c,d,rfl⟩ := h
  exact ⟨K,t,_,c,fun j => dy (d j) x y,by rw [sum_chain,chain_sum]⟩

end Harness

namespace Cue

variable {u : Cue X Y A} {B : Room I C}

structure Sparse (u : Cue X Y A) (N k : ℕ) : Prop where
  g : X.DySum Y u.g N k
  p : X.DySum A u.p N k
  q : X.DySum A u.q N k

section

variable (v : Cue X Y A) (x : Harness X B) (y : Harness Y B) (a : Harness A B)

def insert : Cue B B B where
  g := x.out ≫ₛ v.g ≫ₛ y.inc
  p := x.out ≫ₛ v.p ≫ₛ a.inc
  q := x.out ≫ₛ v.q ≫ₛ a.inc

theorem enter : v.Sends (v.insert x y a) a.inc := by
  have k {D} (f : X.Arr D) : x.inc ≫ₛ x.out ≫ₛ f = f := by rw [← assoc,x.loop,id_chain]
  exact ⟨x.inc,y.inc,(k _).symm,(k _).symm,(k _).symm⟩

theorem leave : (v.insert x y a).Sends v a.out :=
  ⟨x.out,y.out,by simp [insert,Harness.loop]⟩

end

theorem Sparse.insert (h : u.Sparse N k)
    (x : Harness X B) (y : Harness Y B) (a : Harness A B) :
    (u.insert x y a).Sparse N k :=
  ⟨Harness.pack h.g x y,Harness.pack h.p x a,Harness.pack h.q x a⟩

variable [Abel C] [Measured C]

structure Snug (u : Cue X Y A) (N k : ℕ) : Prop extends Sparse u N k where
  fitX : A.Fits X N
  fitY : A.Fits Y N

variable [TensorMeasured C]

theorem still_fits (f : A.Fits X N)
    (a : Plug A W A') (x : Plug X W X') : A'.Fits X' N := by
  constructor
  · intro i
    rw [(len C).iso (x.left i),(len C).iso (a.left i),len_tObj,len_tObj, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (f.1 i) ((len C).nonneg _)
  · intro i
    rw [(len C).iso (x.right i),(len C).iso (a.right i),len_tObj,len_tObj, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (f.2 i) ((len C).nonneg _)

theorem Snug.patch (h : u.Snug N k)
    (x : Plug X W X') (y : Plug Y W Y') (a : Plug A W A') :
    (u.patch x y a).Snug N k where
  g := dy_sum_patch h.g x y
  p := dy_sum_patch h.p x a
  q := dy_sum_patch h.q x a
  fitX := still_fits h.fitX a x
  fitY := still_fits h.fitY a y

end Cue

end OAI.NumberTheory.Langlands.Recording.Console
