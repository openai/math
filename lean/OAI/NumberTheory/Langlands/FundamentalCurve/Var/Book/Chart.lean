module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stack
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Split

/-!
# Basepoint and variation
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

variable (b : Book g ι m)

lemma X_apply [DecidableEq ι] (i j) :
    b.X i j = if b.pos i = b.pos j then g.X (b.adr i) (b.adr j) else 0 := by
  simp [X]

lemma aim_apply [DecidableEq ι] (i k) :
    b.aim i k = if b.pos i = k then b.u i else 0 := by
  simp [aim]

lemma aim_mul [Fintype ι] (Y : M.Rect ι κ) (i k) :
    (b.aim * Y) i k = b.u i * Y (b.pos i) k := by
  classical
  simp [mul_apply, aim_apply]

lemma swing_apply [Fintype ι] (Y) (i j) :
    b.swing Y i j = b.X i j + b.u i * Y (b.pos i) (b.pos j) * star (b.u j) := by
  classical
  rw [swing, Matrix.add_apply, M.sandwich_apply, mul_apply]
  simp [aim_mul, aim_apply, apply_ite star]

@[simp] lemma swing_zero [Fintype ι] : b.swing 0 = b.X := by
  simp [swing, M.sandwich_apply]

lemma split_X : M.Split b.pos b.pos b.X := by
  classical
  intro i j h
  rw [X_apply, ite_eq_right h]

lemma split_aim : M.Split b.pos id b.aim := by
  classical
  intro i j h
  change b.pos i ≠ j at h
  rw [aim_apply, ite_eq_right h]

lemma X_reindex (e : ι ↪ κ) : (b.reindex e).X = b.X := by
  classical
  refine Matrix.ext fun i j => ?_
  rw [X_apply, X_apply]
  change (if e (b.pos i) = e (b.pos j) then _ else _) = _
  simp_rw [e.injective.eq_iff]
  rfl

lemma swing_reindex [Fintype ι] [Fintype κ] (e : ι ↪ κ) (Y) :
    (b.reindex e).swing Y = b.swing (Y.submatrix e e) := by
  refine Matrix.ext fun i j => ?_
  rw [swing_apply, swing_apply, X_reindex]
  rfl

lemma link_reindex [Fintype ι] [Fintype κ] (e : ι ↪ κ) (z : M.Rect κ τ) :
    (b.reindex e).aim * z = b.aim * z.submatrix e id := by
  refine Matrix.ext fun i j => ?_
  rw [aim_mul, aim_mul]
  rfl

/-- Local chart at a single position. Addresses are injective in each one. -/
def here (k : ι) : {i // b.pos i = k} ↪ g.Addr :=
  ⟨fun i => b.adr i.val, fun i j e =>
    Subtype.ext (b.site.injective (Prod.ext (i.prop.trans j.prop.symm) e))⟩

lemma local_X (k : ι) :
    M.piece b.pos b.pos b.X k = g.X.submatrix (b.here k) (b.here k) := by
  classical
  refine Matrix.ext fun i j => ?_
  rw [ModeAlg.piece, submatrix_apply, X_apply, ite_eq_left (i.prop.trans j.prop.symm)]
  rfl

lemma above [Fintype ι] : M.Above b.X b.p := by
  classical
  refine (b.split_X.sub (M.split_floor _ b.p)).pd fun k => ?_
  rw [ModeAlg.piece, Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply]
  have e := b.local_X k
  unfold ModeAlg.piece at e
  rw [e, M.floor_submatrix _ Subtype.val_injective]
  exact g.above (b.here k)

lemma legal [Fintype ι] : D.Legal m b.X :=
  (b.stack.legal_iff _).mpr b.above


namespace Into
variable {b} {b' : Book g ι n} {i} (h : b.Into b' i)
include h

lemma pos (a) : b'.pos (i.a a) = b.pos a := congrArg Prod.fst (h a)
lemma adr (a) : b'.adr (i.a a) = b.adr a := congrArg Prod.snd (h a)

lemma u (a) : b'.u (i.a a) = b.u a := congrArg (fun x => (g.v x).1) (h.adr a)

lemma X : b'.X.submatrix i.a i.a = b.X := by
  classical
  ext a t : 1
  simp only [submatrix_apply, X_apply, h.pos, h.adr]

lemma aim : b'.aim.submatrix i.a id = b.aim := by
  classical
  ext a t : 1
  simp [aim_apply, h.pos, h.u]

lemma link [Fintype ι] (z : M.Rect ι τ) :
    (b'.aim * z).submatrix i.a id = b.aim * z := by
  ext a t : 1
  simp [aim_mul, h.pos, h.u]

lemma swing [Fintype ι] (Y) : (b'.swing Y).submatrix i.a i.a = b.swing Y := by
  ext a t : 1
  simp only [submatrix_apply, swing_apply, h.pos, h.u, ← h.X]

end Into
end Book
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
