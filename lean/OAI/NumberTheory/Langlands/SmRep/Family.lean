module

public import OAI.NumberTheory.Langlands.SmRep.Basic

/-!
# Finite products of representations
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

section

variable {ι : Type} [Finite ι] (A : ι → SmRep G) {π : SmRep G}

@[instance_reducible]
def pi : SmRep G where
  V := ∀ i, A i
  ρ := {
    toFun g := LinearMap.pi fun i => ((A i).ρ g).comp (LinearMap.proj i)
    map_one' := LinearMap.ext fun x => funext fun i => (A i).ρ_one (x i)
    map_mul' g h := LinearMap.ext fun x => funext fun i => (A i).ρ_mul g h (x i)
  }
  smooth x := by
    have : ∀ᶠ g in 𝓝 (1 : G), ∀ i, (A i).ρ g (x i) = x i :=
      eventually_all.mpr fun i => (A i).smooth _
    exact this.mono fun _ h => funext h

def proj (i : ι) : (pi A).Hom (A i) := ⟨LinearMap.proj i,fun _ _ => rfl⟩

lemma proj_apply (i : ι) (x : ∀ i, A i) : proj A i x = x i := rfl

lemma proj_ext {x y : pi A} (h : ∀ i, proj A i x = proj A i y) : x = y :=
  funext h

variable {A} in
def Hom.pi (f : ∀ i, π.Hom (A i)) : π.Hom (SmRep.pi A) :=
  ⟨LinearMap.pi (fun i => (f i).toLinearMap), fun g x => funext fun i => (f i).comm g x⟩

@[simp] lemma Hom.proj_pi (f : ∀ i, π.Hom (A i)) (i : ι) (x : π) :
    proj A i (Hom.pi f x) = f i x := rfl

open scoped Classical in
def single (i : ι) : (A i).Hom (pi A) :=
  ⟨LinearMap.single ℂ (fun j => (A j).V) i, fun g x => by
    funext j
    change Pi.single (M := fun j => (A j).V) i ((A i).ρ g x) j =
      (A j).ρ g (Pi.single (M := fun j => (A j).V) i x j)
    by_cases h : j = i
    · subst j; simp
    · simp [h]⟩

@[simp] lemma proj_single (i : ι) (x : A i) : proj A i (single A i x) = x := by
  classical
  change Pi.single (M := fun j => (A j).V) i x i = x
  simp

@[simp] lemma proj_single_ne {i j : ι} (h : i ≠ j) (x : A j) :
    proj A i (single A j x) = 0 := by
  classical
  change Pi.single (M := fun j => (A j).V) j x i = 0
  simp [h]

end

variable {ι : Type} [Fintype ι] (A : ι → SmRep G) {π : SmRep G}

lemma sum_single (x : pi A) : ∑ i, single A i (proj A i x) = x := by
  classical
  exact Finset.univ_sum_single x

variable {A} in
def Hom.copi (f : ∀ i, (A i).Hom π) : (SmRep.pi A).Hom π :=
  ∑ i, (f i).comp (proj A i)

@[simp] lemma Hom.copi_single (f : ∀ i, (A i).Hom π) (i : ι) (x : A i) :
    Hom.copi f (single A i x) = f i x := by
  rw [copi, Hom.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro _ _ h
    simp [proj_single_ne A h]
  · simp

end OAI.NumberTheory.Langlands.SmRep
