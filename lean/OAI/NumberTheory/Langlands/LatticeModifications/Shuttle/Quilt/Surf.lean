module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.ShiftYard
public import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
public import OAI.NumberTheory.Langlands.LatticeModifications.Eval

/-!
# Moving a matrix
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt



open scoped Ac

variable {S : Store.{0}} {N C : Ac.{0}} [Tensor N] {F : AF N C}
variable {A : Active F} (D : Stored S A) (m : S.Move)
variable {G : Type} [AddCommGroup G] {R : Graded N G}
variable {x y : Atom N G} {p q : Pkt N G}

def surge (f : Ent R A x y) : Ent R A x y := moveCar D m f

set_option backward.isDefEq.respectTransparency.types false in
lemma surge_eval (f : Ent R A x y) : (surge D m f).eval = D.move m f.eval := by
  simp [surge,moveCar,Ent.eval,Car.act,Car.arr,Car.mk]

set_option backward.isDefEq.respectTransparency.types false in
lemma surge_wr (f : Ent R A x y) (z) : surge D m (f.wr z) = (surge D m f).wr z := by
  simp [surge,Ent.wr,moveCar_regrade]
  simp [moveCar,Car.whiskR,Car.whiskL,Car.arr,Car.mk]

set_option backward.isDefEq.respectTransparency.types false in
lemma surge_wl (f : Ent R A x y) (z) : surge D m (f.wl z) = (surge D m f).wl z := by
  simp [surge,Ent.wl,moveCar_regrade]
  simp [moveCar,Car.whiskL,Car.arr,Car.mk]

def surf (f : Mat R A p q) : Mat R A p q :=
  fun i j => surge D m (f.at i j)

lemma surf_eval (f : Mat R A p q) : (surf D m f).eval = D.move m f.eval := by
  apply Mat.eval_ext
  intro i j
  change _ = (surge D m (f.at i j)).eval
  rw [surge_eval, ← Mat.eval_cell]
  simp only [D.move_seq,D.move_passive]

lemma surf_at (f : Mat R A p q) (i j) : (surf D m f).at i j = surge D m (f.at i j) := rfl

lemma surf_wr (f : Mat R A p q) (r) : surf D m (f.wr r) = (surf D m f).wr r := by
  apply Mat.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  rw [surf_at]
  by_cases h : j = l
  · subst l; rw [Mat.wr_same,Mat.wr_same,surf_at,surge_wr]
  · rw [Mat.wr_ne _ _ _ _ h,Mat.wr_ne _ _ _ _ h]
    exact moveCar_zero ..

lemma surf_wl (f : Mat R A p q) (r) : surf D m (f.wl r) = (surf D m f).wl r := by
  apply Mat.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  rw [surf_at]
  by_cases h : i = k
  · subst k; rw [Mat.wl_same,Mat.wl_same,surf_at,surge_wl]
  · rw [Mat.wl_ne _ _ _ _ h,Mat.wl_ne _ _ _ _ h]
    exact moveCar_zero ..

def Banked (s : S.Region) (f : Mat R A p q) : Prop :=
  ∀ i j, D.Supports s (f.at i j).arr

section
variable {D}

lemma Banked.fixed {f : Mat R A p q} (h : Banked D ⊥ f) :
    surf D m f = f := Mat.ext fun i j =>
  (h i j).fix (fun t k => by rw [bot_unique k, S.act_bot, S.act_bot])

end

lemma bank_surf (f : Mat R A p q) :
    Banked D (S.act m ⊤) (surf D m f) :=
  fun _ _ => D.supports_move ..

variable {D}

lemma Banked.mono {s t} {f : Mat R A p q} (h : Banked D s f) (k : s ≤ t) :
    Banked D t f := fun i j => (h i j).mono k

lemma Banked.commute {s t p' q'} {f : Mat R A p q} {g : Mat R A p' q'}
    (h : Banked D s f) (k : Banked D t g) (d : Disjoint s t) :
    f.Commute g := fun i j a b => (h i j).commute (k a b) d

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt
