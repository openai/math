module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Observation
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tensor

/-!
# Profiles restricted to tensors over a subfield of ℂ
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}

abbrev PlaneTensor (K : Subfield ℂ) := Obj K Plane

def planeTensor [Finite X] (L : Layout Plane X) (x : X → K) : PlaneTensor K := (Raw.of L x).obj

abbrev ground := Layout.subsingle Plane Unit

lemma planeTensor_ground : planeTensor ground (1 : Unit → K) = 1 := rfl

lemma planeTensor_zero [Finite X] {x : X → K} : planeTensor LX x = 0 ↔ x = 0 := Raw.obj_zero

lemma planeTensor_tmul [Finite X] [Finite Y] (x : X → K) (y : Y → K) :
    planeTensor (LX.prod LY) (tmul x y) = planeTensor LX x * planeTensor LY y := rfl

lemma planeTensor_pow [Finite X] (x : X → K) (n : ℕ) :
    planeTensor (LX.pow n) (tpow x n) = planeTensor LX x ^ n :=
  (Raw.of LX x).power_obj n

lemma planeTensor_prod [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout Plane (A i)) (x : ∀ i, A i → K) :
    planeTensor (Layout.pi L) (tpi x) = ∏ i, planeTensor (L i) (x i) :=
  Raw.pi_obj (fun i => Raw.of (L i) (x i))

@[elab_as_elim] lemma planeTensor_ind {motive : PlaneTensor K → Prop} (c : PlaneTensor K)
    (mk : ∀ {X : Type} [Fintype X] [Nonempty X] (L : Layout Plane X) (x : X → K),
      motive (planeTensor L x)) : motive c := by
  obtain ⟨r,rfl⟩ := Obj.exists_rep c
  by_cases z : r.obj = 0
  · rw [z, ← (@planeTensor_zero K Unit ground _ 0).mpr rfl]; apply mk
  obtain ⟨i,_⟩ := r.exists_ne z
  let : Nonempty r.X := ⟨i⟩
  let := Fintype.ofFinite r.X
  exact mk r.lay r.val

lemma planeTensor_equiv [Finite X] [Finite Y] {x : X → K} {y : Y → K} (e : X ≃ Y)
    (he : LX.Local LY e) (h : ∀ i, x i = y (e i)) :
    planeTensor LX x = planeTensor LY y := Raw.obj_eq.mpr (.inl ⟨e,he,h⟩)

lemma planeTensor_map [Finite X] (x : X → K) (f : Plane → Plane) :
    planeTensor (LX.map f) x = Obj.map f (planeTensor LX x) := rfl

def cold (v : Profile) (L : Layout Plane X) (x : X → K) : ℝ := v.ρ L (K.subtype ∘ x)

lemma inj_ne {x : X → K} (hx : x ≠ 0) : K.subtype ∘ x ≠ 0 :=
  fun h => hx (funext fun i => Subtype.ext (congrFun h i))

variable (v : Profile)

section

variable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

lemma cold_nn (L : Layout Plane X) (x : X → K) : 0 ≤ cold v L x := v.nonneg ..

@[simp] lemma cold_zero (L : Layout Plane X) : cold v L (0 : X → K) = 0 := v.zero _

lemma cold_one_le (L : Layout Plane X) {x : X → K} (hx : x ≠ 0) : 1 ≤ cold v L x :=
  v.one_le _ (inj_ne hx)

lemma cold_pos (L : Layout Plane X) {x : X → K} (hx : x ≠ 0) : 0 < cold v L x :=
  zero_lt_one.trans_le (cold_one_le v L hx)

lemma cold_pure {x : X → K} (h : LX.Pure x) : cold v LX x ≤ 1 :=
  v.le_one (h.hom _)

@[simp] lemma cold_ground : cold v ground (1 : Unit → K) = 1 :=
  le_antisymm (cold_pure v (Layout.pure_const ..)) (cold_one_le v _ one_ne_zero)

lemma cold_mono {x : X → K} {y : Y → K} (h : LY.Res y LX x) : cold v LX x ≤ cold v LY y :=
  v.mono (h.hom _)

lemma cold_pull {x : X → K} {y : Y → K} {f : X → Y}
    (hf : LX.Local LY f) (h : ∀ i, x i = y (f i)) : cold v LX x ≤ cold v LY y :=
  v.pull hf (fun i => congrArg K.subtype (h i))

lemma cold_tmul (L : Layout Plane X) (M : Layout Plane Y) (x : X → K) (y : Y → K) :
    cold v (L.prod M) (tmul x y) = cold v L x * cold v M y :=
  v.mul _ _ (K.subtype ∘ x) (K.subtype ∘ y)

lemma cold_right [Finite Z] [Nonempty Z] [DecidableEq Z]
    (L : Layout Plane X) (M : Layout Plane Y) (N : Layout Plane Z) (A : Matrix X Y K) :
    cold v ((L.prod N).prod (M.prod N)) (vec (A ⊗ₖ (1 : Matrix Z Z K)))
      ≤ cold v (L.prod M) (vec A) := by
  let out := (L.prod N).prod (M.prod N)
  have l : out.Local N (fun p => p.1.2) := fun _ _ _ h => h.1.2
  have r : out.Local N (fun p => p.2.2) := fun _ _ _ h => h.2.2
  have e : out.Local (L.prod M) (fun p => (p.1.1, p.2.1)) := fun _ _ _ h => ⟨h.1.1,h.2.1⟩
  apply cold_mono
  unfold vec
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  exact Layout.res_pull_mul (vec A) e (Layout.pure_eq l r)

end

lemma cold_contract [Finite X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (L : Layout Plane X) (M : Layout Plane Y) (A : Matrix X Y K) (y) :
    cold v L (A *ᵥ y) ≤ cold v (L.prod M) (vec A) * cold v M y := by
  rw [← cold_tmul]
  let t : X × Y → K := fun p => A p.1 p.2 * y p.2
  exact (cold_mono v (Layout.res_contract L M t)).trans
    (cold_pull v (f := fun p => (p,p.2)) (fun _ _ _ h => ⟨h,h.2⟩) (fun _ => rfl))

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
