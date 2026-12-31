module

public import OAI.NumberTheory.Langlands.TensorPP.TensorPP
public import OAI.NumberTheory.Langlands.CutsPi

/-!
# Componentwise cylinders
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TensorPP

open scoped Ac

variable {C : Ac} [Tensor C] {I : Type} {P : I → RawPP C}
variable (T : ∀ i, TensorPP (P i)) {X Y : C}

/-- Componentwise cylinders. -/
def pi : TensorPP (RawPP.pi P) where
  cyl Y _ p i := (T i).cyl Y (p i)
  cyl_top Y _ := funext fun i => (T i).cyl_top Y
  cyl_bot Y _ := funext fun i => (T i).cyl_bot Y
  cyl_sup Y _ p q := funext fun i => (T i).cyl_sup Y (p i) (q i)
  cyl_inf Y _ p q := funext fun i => (T i).cyl_inf Y (p i) (q i)
  cyl_map Y _ _ f p := funext fun i => (T i).cyl_map Y f (p i)
  cyl_pre Y _ _ f p := funext fun i => (T i).cyl_pre Y f (p i)
  cyl_nat g p i := (T i).cyl_nat g (p i)
  cyl_assoc p Y Z := funext fun i => (T i).cyl_assoc (p i) Y Z
  cyl_unit p := funext fun i => (T i).cyl_unit (p i)

@[simp] theorem pi_cyl (Y : C) (p : (RawPP.pi P).pred X) (i : I) :
    (pi T).cyl Y p i = (T i).cyl Y (p i) := rfl

@[simp] theorem pi_lcyl (Y : C) (p : (RawPP.pi P).pred X) (i : I) :
    (pi T).lcyl Y p i = (T i).lcyl Y (p i) := rfl

@[simp] theorem pi_rect (p : (RawPP.pi P).pred X) (q : (RawPP.pi P).pred Y) (i : I) :
    (pi T).rect p q i = (T i).rect (p i) (q i) := rfl

theorem compat_proj (i : I) : (pi T).Compat (T i) (RawPP.proj P i) :=
  fun _ _ _ => rfl

theorem interchange_pi (h : ∀ i, (T i).Interchange) : (pi T).Interchange :=
  fun f p q => funext fun i => h i f (p i) (q i)

end OAI.NumberTheory.Langlands.TensorPP
