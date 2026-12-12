module

public import OAI.NumberTheory.Transcendence.Geo.Betti.ExciseCup
public import OAI.NumberTheory.Transcendence.Geo.Betti.Turn

/-!
# Orientation class supported at zero in complex affine space

Defined recursively. On the punctured space, take the tail's
orientation class (supported on the first axis); near that axis
the first coordinate is a unit. Cup with that coordinate's winding
class on the left. Forget the support condition, then take boundary.
The sign agrees with the product orientation, positive winding.
In particular in dimension one this is the boundary of the winding
class.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti

open Set Topology

namespace StdTheta

abbrev Vec (n : ℕ) := Fin n → ℂ

abbrev punct (n : ℕ) : Set (Vec n) := {0}ᶜ

variable (n : ℕ)

def tail : C(Vec (n+1), Vec n) :=
  ⟨fun z i => z i.succ, by fun_prop⟩

/-- First coordinate patch in the punctured space. -/
def patch : Set (punct (n+1)) := {z | z.val 0 ≠ 0}

abbrev punctTail := (tail n).comp (subVal (punct (n+1)))

abbrev cut := punctTail n ⁻¹' punct n

lemma near : NearSupp (cut n) (subVal (patch n)) := by
  apply NearSupp.of_subset
  · exact (isOpen_compl_singleton.preimage (punctTail n).continuous)
  · exact isOpen_ne_fun ((continuous_apply 0).comp continuous_subtype_val) continuous_const
  · intro z hz he
    have ht : punctTail n z = 0 := not_not.mp hz
    apply z.property
    change z.val = 0
    funext i
    exact Fin.cases he (congrFun ht) i

def head : C(patch n, ℂˣ) :=
  ⟨fun z => Units.mk0 _ z.property,
    Units.isEmbedding_val₀.continuous_iff.mpr <|
      (continuous_apply 0).comp (continuous_subtype_val.comp continuous_subtype_val)⟩

instance : IsEmpty (punct 0) := ⟨fun z => z.property (Subsingleton.elim z.val 0)⟩

variable (R : Type) [CommRing R]

def stage (c : subH R (punct n) (2*n)) : cohom R (punct (n+1)) (1+2*n) :=
  πH R (subVal (cut n)) _ <|
    (near n).cup rfl (pullH R (head n) 1 (windClass 1))
      (subPull R (punctTail n) (mapsTo_preimage _ (punct n)) _ c)

end StdTheta

open StdTheta

variable (R : Type) [CommRing R]

/-- Standard orientation class of complex coordinate space at zero. -/
def stdTheta : (n : ℕ) → subH R ({0}ᶜ : Set (Fin n → ℂ)) (2*n)
  | 0 => (relCochain R (subVal (punct 0))).reindexH (by decide) <|
      (LinearEquiv.ofBijective _ (πH_isEmpty R (subVal (punct 0)) 0)).symm
        (constClass (Vec 0) 1)
  | n+1 => δH R _ (by omega) (stage n R (stdTheta n))

lemma πH_stdTheta_zero :
    πH R _ _ (stdTheta R 0) =
      (cochain R (Vec 0)).reindexH (by decide) (constClass (Vec 0) 1) := by
  rw [stdTheta]
  exact (LinearEquiv.ofBijective _ (πH_isEmpty R (subVal (punct 0)) 0)).apply_symm_apply _

lemma stdTheta_succ (n : ℕ) :
    stdTheta R (n+1) = δH R _ (by omega) (stage n R (stdTheta R n)) := by
  rw [stdTheta]

namespace StdTheta

def first : C(punct 1, ℂˣ) :=
  ⟨fun z => Units.mk0 (z.val 0) (fun h => z.property <|
      mem_singleton_iff.mpr (funext fun i => by rw [Subsingleton.elim i 0]; exact h)),
    Units.isEmbedding_val₀.continuous_iff.mpr <|
      (continuous_apply 0).comp continuous_subtype_val⟩

lemma stage_zero :
    stage 0 R (stdTheta R 0) =
      (cochain R (punct 1)).reindexH (by decide) (pullH R first 1 (windClass 1)) := by
  rw [stage, show head 0 = first.comp (subVal (patch 0)) from rfl, pullH_comp_apply,
    NearSupp.cup_pullH, πH_relCupRightH, πH_subPull, πH_stdTheta_zero]
  let x := pullH R first 1 (windClass 1)
  change cupH (add_zero 1) x (pullH R (punctTail 0) 0 (constClass (Vec 0) 1)) = x
  rw [pullH_constClass, cupH_one]

end StdTheta

lemma stdTheta_one :
    stdTheta R 1 = δH R _ (by decide) (pullH R first 1 (windClass 1)) := by
  rw [stdTheta_succ _ 0, stage_zero]
  rfl

lemma relPull_stdTheta_one {X U : Type} [TopologicalSpace X] [TopologicalSpace U]
    (j : C(U, X)) (f : C(X, Vec 1)) (g : C(U, punct 1))
    (h : f.comp j = (subVal (punct 1)).comp g) :
    relPullH R j _ f g h _ (stdTheta R 1) =
      δH R j (by decide) (pullH R (first.comp g) 1 (windClass 1)) := by
  rw [stdTheta_one, relPullH_δH, pullH_comp_apply]

end OAI.NumberTheory.Transcendence.Betti
