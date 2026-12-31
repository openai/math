module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Spool.Sale
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Book.Expand

/-!
Pairing with an idle spectator and mounting a passive factor.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d s : Machine D.P} {E F G : N}
variable {ι : Type} [Fintype ι] {g : Gallery D} {V : Voice D}

namespace Book

structure Annex (b : Book g ι m) (a : Book g ι (m.pair d)) (Y : M.Sq d.A.pos) : Prop where
  into : b.Into a (.left ..)
  X : a.X = M.attach b.X 0 Y
  aim : a.aim = fromRows b.aim 0

lemma annex [Nonempty ι] (b : Book g ι m) {p c} (s : D.Stack d p c)
    {Y} (hy : D.Legal d Y) : ∃ a, b.Annex a Y := by
  let k (_ : d.A.pos) := Classical.ofNonempty (α := ι)
  have sp : M.Split k k Y := fun _ _ h => (h rfl).elim
  obtain ⟨a,h,_,_,_,x,f⟩ := b.expand (.left ..) (b.stack.pair s) (Sum.elim b.pos k)
    (b.above.attach_zero ((s.legal_iff _).mp hy)) (b.split_X.attach (M.split_zero _ _) sp)
    (b.split_aim.rows (M.split_zero _ _))
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  exact ⟨a,h,x,f⟩

lemma Annex.swing {b : Book g ι m} {a : Book g ι (m.pair d)} {Y}
    (h : b.Annex a Y) (Z) : a.swing Z = M.attach (b.swing Z) 0 Y := by
  rw [Book.swing, Book.swing, h.X, h.aim]
  have k : M.sandwich (fromRows b.aim (0 : M.Rect d.A.pos ι)) Z =
      M.attach (M.sandwich b.aim Z) 0 0 := by
    rw [M.sandwich_apply, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromRows_mul _ _ Z, fromRows_mul_fromCols]
    simp [ModeAlg.attach, M.sandwich_apply]
  rw [k, ← M.attach_add, add_zero, add_zero]

end Book

structure Crate (D : Arc M N) (F : N) where
  d : Machine D.P
  Y : M.Sq d.A.pos
  legal : D.Legal d Y
  stack : ∃ p c, Nonempty (D.Stack d p c)
  s : Machine D.P
  j : d.Emb s
  here : D.At j Y
  P : Spool D s F
  mount {m : Machine D.P} {E : N} {T : Rule m (E ⊗ₒ F)} :
    D.Formula T → ∃ U : Rule (m.pair d) E, D.Formula U ∧
      ∀ {n} (i : m.Emb n), U _ (i.pair j) = P.hang n (T _ i)

lemma crate [SurfaceTheorem] (D : Arc M N) (h : 0 < len N F) : Nonempty (Crate D F) := by
  let r := Panel D.P .leaf
  let c : Loom D.P r.A := .leaf (D.staple ⟨F,h⟩)
  let p (_ : r.A.pos) := true
  let stack : D.Stack (r.take c) p (fun _ => ⟨F,h⟩) :=
    ⟨⟨fun _ => (), by rintro (_ | _) (_ | _) <;> first | intro; rfl | contradiction⟩,
     fun _ => ⟨fun _ => ⟨.inr (),rfl⟩, fun _ => rfl⟩, by rintro (_ | _); contradiction; rfl⟩
  have leg : D.Legal (r.take c) (M.eye _ + M.floor p) :=
    (stack.legal_iff _).mpr (by rw [ModeAlg.Above, add_sub_cancel_right]; exact M.pd_eye)
  obtain ⟨s,j,hj⟩ := leg.exists_at
  obtain ⟨_,e,l⟩ := (D.staple_props ⟨F,h⟩).2.2.2
  obtain ⟨P,k⟩ := Spool.mount (d := r) (c := c) e j
    (fun t f => l t ((D.staple _).hook.trans f))
  exact ⟨⟨_,_,leg,⟨_,_,⟨stack⟩⟩,s,j,hj,P,k⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Var
