module

public import OAI.NumberTheory.Langlands.ULPlan.Tensor
public import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Double families

Here the category at each index in a categorical ultralimit is itself a product.
Then we can pass double families of arrows (`mapPi`) and of subobjects (`subPi`)
to the limit; all subobjects in the limit are represented (`subPi_surjective`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open Filter
open scoped Ac Topology

universe u v w

section

variable {A : Type v} {D : A → Ac.{w}} [∀ a, Abel (D a)]

private theorem pi_mem {B : Ac.pi D} (S : Sb B) (x : El B) :
    x ∈ S ↔ ∀ a, x a ∈ (Ac.eval D a).sub S :=
  Sb.mem_iff.trans (Ac.pi.act_range S.incl x)

private theorem pi_ext {B : Ac.pi D} {S T : Sb B}
    (h : ∀ a, (Ac.eval D a).sub S = (Ac.eval D a).sub T) : S = T := by
  apply Sb.ext
  intro x
  rw [pi_mem, pi_mem]
  simp_rw [h]

end

variable {I : Type u} {J : I → Type v} {U : UFrame I}
variable {C : ∀ i, J i → Ac.{w}} [∀ i j, Abel (C i j)]
variable (P : ULPlan U (fun i => Ac.pi (C i)))
variable [Serre.Available.{max u v w}]
variable (X Y Z : P.cat)

def mapPi (f : ∀ i j, Mor (X.rep i j) (Y.rep i j)) : Mor X Y :=
  P.map X Y fun i => Ac.piMor (f i)

section

variable (f g : ∀ i j, Mor (X.rep i j) (Y.rep i j))
variable (k : ∀ i j, Mor (Y.rep i j) (Z.rep i j))

variable {f g} in
theorem mapPi_congr (h : ∀ i j, f i j = g i j) : P.mapPi X Y f = P.mapPi X Y g :=
  congrArg _ <| funext (fun i => funext (h i))

@[simp] theorem mapPi_aid : P.mapPi X X (fun _ _ => aid _) = aid X := rfl

theorem mapPi_seq :
    P.mapPi X Z (fun i j => f i j ≫ₐ k i j) =
      P.mapPi X Y f ≫ₐ P.mapPi Y Z k :=
  P.map_seq X Y Z (fun i => Ac.piMor (f i)) (fun i => Ac.piMor (k i))

@[simp] theorem mapPi_zero : P.mapPi X Y (fun _ _ => 0) = 0 :=
  P.map_zero X Y

theorem mapPi_add :
    P.mapPi X Y (fun i j => f i j + g i j) =
      P.mapPi X Y f + P.mapPi X Y g :=
  P.map_add X Y (fun i => Ac.piMor (f i)) (fun i => Ac.piMor (g i))

theorem mapPi_sub :
    P.mapPi X Y (fun i j => f i j - g i j) =
      P.mapPi X Y f - P.mapPi X Y g :=
  P.map_sub X Y (fun i => Ac.piMor (f i)) (fun i => Ac.piMor (g i))

variable {f g k}

theorem mapPi_monic (h : ∀ i j, (f i j).Monic) : (P.mapPi X Y f).Monic :=
  P.map_monic X Y (Eventually.of_forall fun i => (Mor.monic_pi_iff _).2 (h i))

theorem mapPi_epic (h : ∀ i j, (f i j).Epic) : (P.mapPi X Y f).Epic :=
  P.map_epic X Y (Eventually.of_forall fun i => (Mor.epic_pi_iff _).2 (h i))

theorem mapPi_exact (h : ∀ i j, ExactA (f i j) (k i j)) :
    ExactA (P.mapPi X Y f) (P.mapPi Y Z k) :=
  P.map_exact X Y Z (Eventually.of_forall fun i => (ExactA.pi_iff _ _).2 (h i))

end

theorem mapPi_tensor [∀ i j, SemTensor (C i j)] [P.full.MulClosed] [P.Monoidal]
    (W : P.cat) (f : ∀ i j, Mor (X.rep i j) (Y.rep i j))
    (k : ∀ i j, Mor (Z.rep i j) (W.rep i j)) :
    P.mapPi (X ⊗ₒ Z) (Y ⊗ₒ W) (fun i j => f i j ⊗ₐ k i j) =
      P.mapPi X Y f ⊗ₐ P.mapPi Z W k :=
  P.map_tensor X Y Z W (fun i => Ac.piMor (f i)) (fun i => Ac.piMor (k i))

variable (f : ∀ i j, Mor (X.rep i j) (Y.rep i j))
variable (s : ∀ i j, Sb (X.rep i j))

@[instance_reducible]
def srcPi : P.cat :=
  P.obj (fun i => Ac.piObj fun j => (s i j).obj) <|
    P.ok_monic (fun i => Ac.piMor fun j => (s i j).incl)
      (fun _ => (Mor.monic_pi_iff _).2 fun _ => Sb.incl_monic _) (P.ok_rep X)

@[simp] theorem rep_srcPi (i) (j) :
    (P.srcPi X s).rep i j = (s i j).obj := rfl

def inclPi : Mor (P.srcPi X s) X :=
  P.mapPi _ X (fun i j => (s i j).incl)

theorem inclPi_monic : (P.inclPi X s).Monic :=
  P.mapPi_monic _ X fun _ _ => Sb.incl_monic _

def subPi : Sb X := (P.inclPi X s).range

theorem range_inclPi : (P.inclPi X s).range = P.subPi X s := rfl

def srcPiIso : IsoA (P.srcPi X s) (P.subPi X s).obj :=
  (P.inclPi_monic X s).iso (P.subPi X s).incl_monic (P.subPi X s).range_incl.symm

private def singlePi (i) : Sb (X.rep i) :=
  (show Mor ((P.srcPi X s).rep i) (X.rep i)
   from Ac.piMor fun j => (s i j).incl).range

private theorem eval_singlePi (i) (j) :
    (Ac.eval (C i) j).sub (P.singlePi X s i) = s i j :=
  ((Ac.eval_exact (C i) j).sub_range _).trans (s i j).range_incl

theorem subPi_eq (t : ∀ i, Sb (X.rep i))
    (h : ∀ i j, (Ac.eval (C i) j).sub (t i) = s i j) :
    P.subPi X s = P.sub X t := by
  calc
    _ = P.sub X (P.singlePi X s) :=
      (P.sub_range (P.srcPi X s) X (fun i => Ac.piMor fun j => (s i j).incl)).symm
    _ = _ := P.sub_congr X fun i => pi_ext fun j =>
      (P.eval_singlePi X s i j).trans (h i j).symm

private theorem subPi_single :
    P.subPi X s = P.sub X (P.singlePi X s) :=
  P.subPi_eq X s _ (P.eval_singlePi X s)

theorem subPi_eval (t : ∀ i, Sb (X.rep i)) :
    P.subPi X (fun i j => (Ac.eval (C i) j).sub (t i)) = P.sub X t :=
  P.subPi_eq X _ _ fun _ _ => rfl

theorem subPi_surjective : Function.Surjective (P.subPi X) := by
  intro S
  obtain ⟨t, rfl⟩ := P.sub_surjective X S
  exact ⟨_, P.subPi_eval X t⟩

@[simp] theorem subPi_bot : P.subPi X (fun _ _ => ⊥) = ⊥ :=
  (P.subPi_eq X _ (fun _ => ⊥) fun _ _ => AF.sub_bot _).trans (P.sub_bot X)

@[simp] theorem subPi_top : P.subPi X (fun _ _ => ⊤) = ⊤ :=
  (P.subPi_eq X _ (fun _ => ⊤) fun _ _ => AF.sub_top _).trans (P.sub_top X)

theorem subPi_inf (t : ∀ i j, Sb (X.rep i j)) :
    P.subPi X (fun i j => s i j ⊓ t i j) = P.subPi X s ⊓ P.subPi X t := by
  rw [P.subPi_single X s, P.subPi_single X t, ← sub_inf]
  apply P.subPi_eq
  intro i j
  rw [(Ac.eval_exact _ _).sub_inf, eval_singlePi, eval_singlePi]

theorem subPi_range :
    P.subPi Y (fun i j => (f i j).range) = (P.mapPi X Y f).range := by
  rw [mapPi, ← sub_range]
  exact P.subPi_eq _ _ _ fun _ _ => (Ac.eval_exact _ _).sub_range _

theorem subPi_ker :
    P.subPi X (fun i j => (f i j).ker) = (P.mapPi X Y f).ker := by
  rw [mapPi, ← sub_ker]
  exact P.subPi_eq _ _ _ fun _ _ => (Ac.eval_exact _ _).sub_ker _

theorem subPi_push :
    P.subPi Y (fun i j => (f i j).push (s i j)) =
      (P.mapPi X Y f).push (P.subPi X s) := by
  rw [P.subPi_single X s, mapPi, ← sub_push]
  apply P.subPi_eq
  intro i j
  rw [(Ac.eval_exact _ _).sub_push, eval_singlePi]
  rfl

end OAI.NumberTheory.Langlands.ULPlan
