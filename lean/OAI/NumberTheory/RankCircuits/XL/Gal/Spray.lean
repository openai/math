module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Pool

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


variable {p q : Nat.Primes} {ι : Type}
variable {G : Type} [Group G] [TopologicalSpace G] {χ : G →* ℤ_[p]ˣ} {r : Resid χ}

namespace Tap

variable {z : ι → Lifting r}

def empty (z : ι → Lifting r) : Tap (pool z) where
  dry := pool_dry _
  d _ := 0
  continuous := continuous_const.continuousOn
  ink _ := rfl
  add _ _ := (add_zero _).symm
  mul _ _ _ _ := by simp

def plus (T U : Tap (pool z)) : Tap (pool z) where
  dry := T.dry
  d x := T.d x + U.d x
  continuous := T.continuous.add U.continuous
  ink u := by rw [T.ink, U.ink, add_zero]
  add hx hy := by rw [T.add hx hy, U.add hx hy, add_add_add_comm]
  mul hx hy a' _ ex ey := by rw [T.mul hx hy ex ey, U.mul hx hy ex ey, add_mul, mul_add, add_add_add_comm]

def scale (a : ZMod p) (T : Tap (pool z)) : Tap (pool z) where
  dry := T.dry
  d x := a * T.d x
  continuous := continuousOn_const.mul T.continuous
  ink u := by rw [T.ink, mul_zero]
  add hx hy := by rw [T.add hx hy, mul_add]
  mul hx hy a' _ ex ey := by rw [T.mul hx hy ex ey, mul_add, mul_assoc, mul_left_comm a a']

variable {κ : Type}

lemma proj {x} (hx : x ∈ pool z) (f : κ → ι) : x ∘ f ∈ pool (z ∘ f) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨g,i,j,rfl⟩
    exact pool_in (z ∘ f) g i j
  | algebraMap u => exact sample_ink _ _
  | add _ _ _ _ hx hy => exact add_mem hx hy
  | mul _ _ _ _ hx hy => exact mul_mem hx hy

def extend (f : κ → ι) (T : Tap (pool (z ∘ f))) : Tap (pool z) where
  dry := pool_dry _
  d x := T.d (x ∘ f)
  continuous := T.continuous.comp
    (continuous_pi (fun _ => continuous_apply _)).continuousOn (fun _ hx => proj hx f)
  ink u := T.ink u
  add hx hy := T.add (proj hx f) (proj hy f)
  mul hx hy _ _ ex ey := T.mul (proj hx f) (proj hy f) (fun _ => ex _) (fun _ => ey _)

end Tap

variable {A : Type}

/-- Fix a family of lifts, indexed by a chamber c (f unrestricted outside c).
Optionally require the derivative to vanish on some functions. Over all
finite samples, the resulting possible perturbations form a subspace:
given two samples we can add the derivations restricted from the two
factors, on the larger sample. -/
def spray (c : Set A) (f : A → Lifting r) (kills : Set (A → QL p)) :
    Submodule (ZMod p) (G → Mat (ZMod p)) where
  carrier := {D | ∃ (ι : Type) (_ : Finite ι) (z : ι → A) (_ : ∀ i, z i ∈ c)
    (T : Tap (pool (f ∘ z))), (∀ x ∈ kills, T.d (x ∘ z) = 0) ∧ T.jet = D}
  zero_mem' :=
    ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, .empty _, fun _ _ => rfl, rfl⟩
  smul_mem' := by
    rintro a _ ⟨ι, fin, z, hz, T, hT, rfl⟩
    refine ⟨ι, fin, z, hz, T.scale a, fun x hx => ?_, rfl⟩
    change a * T.d (x ∘ z) = 0
    rw [hT x hx, mul_zero]
  add_mem' := by
    rintro _ _ ⟨ι, fin, z, hz, T, hT, rfl⟩ ⟨κ, fin', w, hw, U, hU, rfl⟩
    let y := Sum.elim z w
    have hy : ∀ i, y i ∈ c := by rintro (i|i); exact hz i; exact hw i
    refine ⟨ι ⊕ κ, inferInstance, y, hy,
      .plus (.extend Sum.inl T) (.extend Sum.inr U), fun x hx => ?_, rfl⟩
    change T.d (x ∘ z) + U.d (x ∘ w) = 0
    rw [hT x hx, hU x hx, add_zero]

lemma spray_le (c : Set A) (f : A → Lifting r) (kills : Set (A → QL p)) :
    spray c f kills ≤ r.tangent := by
  rintro _ ⟨_,_,_,_,T,_,rfl⟩
  exact T.isJet

def Gauge.spray (b : Gauge r) (c : Set (Lifting r)) :=
  Gal.spray c b.slice ∅

lemma Gauge.mem_spray (b : Gauge r) {c : Set (Lifting r)} {d} :
    d ∈ b.spray c ↔
    ∃ (ι : Type) (_ : Finite ι) (z : ι → Lifting r) (_ : ∀ i, z i ∈ c)
      (T : Tap (pool (b.slice ∘ z))), T.jet = d := by
  constructor
  · rintro ⟨ι,fin,z,hz,T,_,e⟩
    exact ⟨ι,fin,z,hz,T,e⟩
  · rintro ⟨ι,fin,z,hz,T,e⟩
    exact ⟨ι,fin,z,hz,T,by simp,e⟩

lemma Gauge.spray_le (b : Gauge r) (c) : b.spray c ≤ r.tangent :=
  Gal.spray_le ..

end OAI.NumberTheory.RankCircuits.XL.Gal
