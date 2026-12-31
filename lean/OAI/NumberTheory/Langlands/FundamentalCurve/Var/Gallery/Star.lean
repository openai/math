module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stock
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Book.Chart
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Matching.Price

/-!
# Distinguished center book
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {m n : Machine D.P} {E F : N}

namespace Gallery
open Matrix Matching

variable (g : Gallery D)

lemma point (x : Noise) :
    ∃ a, g.perm a = false ∧ (g.v a).1 = 1 ∧ g.X a a = (3 - x.val) • 1 := by
  have h : M.Above (center M (.leaf x)) (fun _ => false) := by
    rw [ModeAlg.Above,M.floor_false]; exact center_gt ..
  obtain ⟨k,_,kp,kv,h⟩ := g.extend (ι := Empty)
    ⟨Empty.elim,fun {_} => by contradiction⟩
    ⟨Empty.elim,fun {_} => by contradiction⟩ _ (fun _ => (1,token)) _ h
    (fun i => Empty.elim i) (fun i => Empty.elim i) (by ext i; exact Empty.elim i)
  refine ⟨k (), kp _, congrArg Prod.fst (kv ()), ?_⟩
  refine (congrArg (fun A => A () ()) h).trans ?_
  simp only [center, diagonal_apply_eq]

def bulb (x : Noise) := (g.point x).choose

def star (w : Ctx Noise) : Book g w.pos (Panel D.P w.shape) :=
  Book.panel ⟨fun i => (i,g.bulb (w.lab i)),fun _ _ e => congrArg Prod.fst e⟩
    (fun i => (g.point (w.lab i)).choose_spec.1)

variable {w w' : Ctx Noise}

lemma X_star (w : Ctx Noise) : (g.star w).X = center M w := by
  classical
  ext i j : 1
  rw [Book.X_apply, center, diagonal_apply]
  by_cases e : i = j
  · subst j; rw [ite_eq_left rfl, ite_eq_left rfl]; exact (g.point (w.lab i)).choose_spec.2.2
  · erw [ite_eq_right e,ite_eq_right e]

lemma aim_star (w : Ctx Noise) : (g.star w).aim = M.eye _ := by
  classical
  ext i j : 1
  rw [Book.aim_apply, M.eye_eq, Matrix.one_apply]
  by_cases e : i = j
  · subst j; erw [ite_eq_left (Eq.refl i), ite_eq_left rfl]; exact (g.point (w.lab i)).choose_spec.2.1
  · erw [ite_eq_right e, ite_eq_right e]

lemma swing_star (w : Ctx Noise) (Y) : (g.star w).swing Y = center M w + Y := by
  rw [Book.swing,X_star,aim_star,M.sandwich_apply,M.eye_mul,M.conjTranspose_eye,M.mul_eye]

lemma into_star (e : w.Emb w') :
    ((g.star w).reindex ⟨e,e.injective⟩).Into (g.star w')
      (.ofPanel _ ⟨e,e.injective⟩) := by
  intro i
  exact Prod.ext rfl (congrArg g.bulb (e.lab i))

end Gallery
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
