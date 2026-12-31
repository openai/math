module

public import OAI.NumberTheory.Langlands.GM.Coordinates
public import OAI.NumberTheory.Langlands.GM.Fixed
public import OAI.NumberTheory.Langlands.GM.PairMatrix

/-!
# Evaluation of group-valued models
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM

open LieTheory.Langlands


open Module IsNilpotent

variable {k n W : Type} [Field k] [CharZero k] [Fintype n] [DecidableEq n]
  [Group W] [TopologicalSpace W] [WeilDegree W]

def opMat (D : WD k W) (b : Basis n k D) (i : W ⊕ k) : Gl n k :=
  ((D.unit_operator i).map (LinearMap.toMatrixAlgEquiv b)).unit

theorem opMat_val (D : WD k W) (b : Basis n k D) (i : W ⊕ k) :
    (opMat D b i).val = LinearMap.toMatrix b b (D.operator i) := rfl

theorem mon_nil (D : WD k W) (b : Basis n k D) : IsNilpotent (mon D b) :=
  D.nilpotent.map (LinearMap.toMatrixAlgEquiv b)

theorem exp_mon (D : WD k W) (b : Basis n k D) (t : k) :
    exp (t • mon D b) = (opMat D b (.inr t)).val := by
  let := Module.compHom D (algebraMap ℚ k)
  let f := LinearMap.toMatrixAlgEquiv b
  change exp (t • f D.N) = f (endExp (t • D.N))
  rw [endExp_eq,(D.nilpotent.smul t).map_exp,map_smul]

variable [IsAlgClosed k]

theorem exp_over {B : Subfield k} {m : M n k} (h : IsNilpotent m) :
    (∀ i j, exp m i j ∈ B) ↔ (∀ i j, m i j ∈ B) := by
  have iff (x : M n k) :
      (∀ i j, x i j ∈ B) ↔ ∀ σ, Fixes B σ → σ.mapMatrix x = x := by
    exact ⟨fun h σ s => Matrix.ext fun i j => s _ (h i j),
      fun h i j => mem_of_fix fun σ s => Matrix.ext_iff.mpr (h σ s) i j⟩
  rw [iff,iff]
  refine forall_congr' fun σ => forall_congr' fun _ => ?_
  rw [h.map_exp]
  exact ⟨exp_inj (h.map _) h,congrArg exp⟩

variable {Γ S : Type} [Group Γ] [CommRing S] [Algebra k S]
  {C : LocalWD.Comparison k Γ W S}
  {G : Subgroup (Gl n k)} {p : Γ →* G}

namespace Coordinates

variable (c : Coordinates C p) (e : Works C p)

/-- Rational over B. The second condition is equivalent to the nilpotent matrix
itself being over B. -/
def Good (B : Subfield k) : Prop :=
  (∀ w, Over B (c.read e (.inl w)).val) ∧ Over B (c.read e (.inr 1)).val

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : FRep k G} (hx : X.Algebraic)
  {D : WD k W} (F : C.Frame (X.comp p) D) (b : Basis ι k X)

/-- Basis of a WD frame matching coordinates and model of module. -/
def basis := b.map (c.iso hx F).symm

theorem evaluate (i : W ⊕ k) :
    (opMat D (c.basis hx F b) i).val = X.toMatrix b (c.read e i) := by
  refine transport_matrix b (c.iso hx F).symm (fun x => (c.iso hx F).injective ?_)
  rw [LinearEquiv.apply_symm_apply, ← read_action,LinearEquiv.apply_symm_apply]

theorem eval_weil (w : W) :
    D.r.toMatrix (c.basis hx F b) w = X.toMatrix b (c.r e w) :=
  c.evaluate e hx F b (.inl w)

theorem eval_exp (t : k) :
    exp (t • mon D (c.basis hx F b)) = X.toMatrix b (c.read e (.inr t)) :=
  (exp_mon ..).trans (c.evaluate e hx F b (.inr t))

section Taut

variable (T : C.Frame ((taut G).comp p) D)

def tautBasis : Basis n k D := c.basis (taut_algebraic G) T (Pi.basisFun ..)

theorem taut_eval (i : W ⊕ k) :
    opMat D (c.tautBasis T) i = (c.read e i).val :=
  Units.ext ((c.evaluate e (taut_algebraic G) T _ i).trans (taut_toMatrix _))

theorem taut_weil (w : W) :
    D.r.toMatrix (c.tautBasis T) w = (c.r e w).val.val :=
  congrArg Units.val (c.taut_eval e T (.inl w))

theorem taut_exp (t : k) :
    exp (t • mon D (c.tautBasis T)) = (c.read e (.inr t)).val.val := by
  rw [exp_mon,taut_eval]

include e in
/-- Any frame for the tautological module reads the same nilpotent. -/
theorem taut_unique {D' : WD k W} (T' : C.Frame ((taut G).comp p) D') :
    mon D (c.tautBasis T) = mon D' (c.tautBasis T') := by
  exact exp_inj (mon_nil ..) (mon_nil ..) (by
    simpa only [one_smul] using (c.taut_exp e T 1).trans (c.taut_exp e T' 1).symm)

end Taut

variable {B E : Subfield k}

namespace Good

variable {c e} (h : c.Good e B)
include h

theorem mono (le : B ≤ E) : c.Good e E :=
  ⟨fun w => (h.1 w).mono le,h.2.mono le⟩

theorem weil (hb : Realizes B X b) (w : W) (i j : ι) :
    D.r.toMatrix (c.basis hx F b) w i j ∈ B := by
  rw [c.eval_weil e]
  exact hb.mem (h.1 w) i j

theorem mono_matrix (hb : Realizes B X b) :
    ∀ i j, mon D (c.basis hx F b) i j ∈ B := by
  rw [← exp_over (mon_nil ..)]
  have hx := c.eval_exp e hx F b 1
  rw [one_smul] at hx
  rw [hx]
  exact hb.mem h.2

/-- Evaluation gives an actual WD model in the prescribed coordinates. -/
theorem displays (hb : Realizes B X b)
    {l : Type} [Field l] [CharZero l] (f : l →+* k) (hf : (B : Set k) ⊆ Set.range f) :
    ∃ D₀ b₀, Displays f D₀ b₀ D (c.basis hx F b) :=
  display _ _ _ (fun w i j => hf (h.weil hx F b hb w i j))
    (fun i j => hf (h.mono_matrix hx F b hb i j))

end Good
end Coordinates

end OAI.NumberTheory.Langlands.GM
