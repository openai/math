module

public import OAI.NumberTheory.Langlands.WD.Filtration

/-!
# Strings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

/-- Monodromy on the model string with initial space V. -/
def shift (k V : Type) [Field k] [AddCommGroup V] [Module k V] (m : ℕ) :
    Module.End k (Fin (m + 1) → V) where
  toFun x := Fin.cases 0 (fun i => x i.castSucc)
  map_add' x y := by
    funext i
    cases i using Fin.cases <;> simp
  map_smul' c x := by
    funext i
    cases i using Fin.cases <;> simp

section

variable (X : FRep k W) (m : ℕ)

theorem string_relation (g : W) (x : Fin (m + 1) → X) :
    (FRep.pi fun i : Fin (m + 1) => X.tateWeil (i : ℕ)).ρ g (shift k X m x) =
      (q W : k) ^ deg g • shift k X m
        ((FRep.pi fun i : Fin (m + 1) => X.tateWeil (i : ℕ)).ρ g x) := by
  funext i
  cases i using Fin.cases
  · change (show X from (X.tateWeil 0).ρ g 0) = (q W : k) ^ deg g • 0
    rw [map_zero, smul_zero]
  · rename_i i
    change (show X from (X.tateWeil (i.succ.val)).ρ g (x i.castSucc)) =
      (q W : k) ^ deg g • (show X from (X.tateWeil i.val).ρ g (x i.castSucc))
    rw [FRep.tateWeil_apply, FRep.tateWeil_apply]
    simp only [zpow_natCast, Fin.val_succ, pow_succ', mul_smul]

/-- Model string of length m + 1, indexed from 0, with initial Weil
representation X at 0, then X twisted by 1, ..., X twisted by m.
Monodromy shifts forward. -/
@[instance_reducible]
def string (X : FRep k W) (h : X.OpenKer) (m : ℕ) : WD k W :=
  of (FRep.pi fun i : Fin (m + 1) => X.tateWeil (i : ℕ))
    (FRep.OpenKer.pi fun _ => h.tateWeil _) (shift k X m) (string_relation X m)

@[simp] theorem r_string (h : X.OpenKer) :
    (string X h m).r = FRep.pi (fun i : Fin (m + 1) => X.tateWeil (i : ℕ)) := rfl

theorem N_string (h : X.OpenKer) : (string X h m).N = shift k X m := rfl

end

/-- Put together strings for all the primitive quotients through length n. -/
def model (D : WD k W) (n : ℕ) : WD k W :=
  pi fun i : Fin n => string (D.top i) (D.openKer_top _) i

/-- The pair admits a string decomposition, as an actual pair (retaining
unipotent part of Frobenius). -/
def Split (D : WD k W) : Prop := D.Iso (D.model D.r.dim)

end OAI.NumberTheory.Langlands.WD
