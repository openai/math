module

public import OAI.NumberTheory.Langlands.Reel.Reading
public import OAI.NumberTheory.Langlands.FRep.Cocycles
public import Mathlib.Analysis.Normed.Ring.Lemmas

/-!
# The hidden representation from extension classes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel.Chorus
open LinearMap Module

variable {k G : Type} [NormedField k] [Group G] [TopologicalSpace G]
    {X : FRep k G} {m n : ℕ} (c : Fin m → X.Z1)


abbrev Z (m : ℕ) (k : Type) := Fin m → k
abbrev Column (X : FRep k G) (m : ℕ) := X × X × Z m k

def combination : Z m k →ₗ[k] X.Z1 where
  toFun z := ∑ i, z i • c i
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_smul, Finset.smul_sum]

def C (g : G) : Z m k →ₗ[k] X := FRep.Z1.eval g ∘ₗ combination c

lemma C_sum (g z) : C c g z = ∑ i, z i • (c i) g := by
  change FRep.Z1.eval g (∑ i, _) = _
  simp

@[simp] lemma C_one (z) : C c 1 z = 0 := (combination c z).map_one

lemma C_mul (f g z) : C c (f*g) z = C c f z + X.ρ f (C c g z) :=
  (combination c z).map_mul ..

lemma C_inv (g z) : C c g⁻¹ z = -X.ρ g⁻¹ (C c g z) :=
  (combination c z).map_inv ..

lemma C_cont (z f) : Continuous fun g => (f : X →ₗ[k] k) (C c g z) :=
  (combination c z).continuous _


lemma separates (h : LinearIndependent k (X.mkH1 ∘ c)) (z)
    (e : ∃ x, ∀ g, C c g z = X.ρ g x - x) : z = 0 := by
  have hz := (FRep.mkH1_eq_zero (combination c z)).mpr e
  change X.mkH1 (∑ i, z i • c i) = 0 at hz
  exact funext
    (Fintype.linearIndependent_iff.mp h z (by simpa using hz))

def air (g : G) : End k (Column X m) where
  toFun y := (X.ρ g y.1 + C c g y.2.2,y.2)
  map_add' _ _ := Prod.ext (by simp; abel) rfl
  map_smul' _ _ := Prod.ext (by simp [smul_add]) rfl

def ρ : Representation k G (Column X m) where
  toFun := air c
  map_one' := by
    refine LinearMap.ext fun y => Prod.ext ?_ rfl
    change X.ρ 1 y.1 + C c 1 y.2.2 = y.1
    simp
  map_mul' f g := by
    refine LinearMap.ext fun y => Prod.ext ?_ rfl
    change X.ρ (f*g) y.1 + C c (f*g) y.2.2 =
      X.ρ f (X.ρ g y.1 + C c g y.2.2) + C c f y.2.2
    simp [C_mul]; abel

abbrev Y : FRep k G := .of (ρ c)

lemma air_apply (g y) : ρ c g y = (X.ρ g y.1 + C c g y.2.2,y.2) := rfl

lemma Y_action (g y) :
    (Y c).ρ g y = (X.ρ g y.1 + C c g y.2.2,y.2) := rfl

def view : Column X m →ₗ[k] X := fst .. + (fst ..).comp (snd ..)

def O (g : G) : Column X m →ₗ[k] X := view ∘ₗ ρ c g

def swap : End k (Column X m) where
  toFun y := (y.2.1,y.1,-y.2.2)
  map_add' _ _ := by simp; abel
  map_smul' _ _ := by simp

def ver : X →ₗ[k] Column X m := inr .. ∘ₗ inl ..

lemma O_apply (g y) : O c g y = X.ρ g y.1 + C c g y.2.2 + y.2.1 := rfl

lemma O_separates (h : LinearIndependent k (X.mkH1 ∘ c))
    (fix : ∀ x, (∀ g, X.ρ g x = x) → x = 0)
    (y) (e : ∀ g, O c g y = 0) : y = 0 := by
  rcases y with ⟨a,b,z⟩
  simp only [O_apply] at e
  obtain rfl : b = -a := eq_neg_of_add_eq_zero_right (by simpa using e 1)
  obtain rfl : z = 0 := separates c h z ⟨-a, fun g => by
    rw [map_neg,sub_neg_eq_add]
    rw [← neg_add_eq_iff_eq_add,neg_neg,← sub_eq_zero,sub_eq_add_neg]; exact e g⟩
  obtain rfl : a = 0 := fix a (fun g => sub_eq_zero.mp (by simpa [sub_eq_add_neg] using e g))
  rw [neg_zero]; rfl

lemma O_cont (h : X.IsContinuous) (y f) :
    Continuous (fun g => (f : X →ₗ[k] k) (O c g y)) := by
  simp_rw [O_apply,map_add]
  exact ((h _ _).add (C_cont ..)).add continuous_const


lemma O_mul (f g) :
    O c (f*g) = X.ρ f ∘ₗ O c g + (O c f - X.ρ f ∘ₗ O c 1) := by
  apply LinearMap.ext; intro y
  simp [O_apply,C_mul]
  abel

lemma O_inv (g) :
    X.ρ g⁻¹ ∘ₗ O c g = O c g⁻¹ ∘ₗ swap := by
  apply LinearMap.ext; rintro ⟨a,b,z⟩
  change X.ρ g⁻¹ (X.ρ g a + C c g z + b) = X.ρ g⁻¹ b + C c g⁻¹ (-z) + a
  rw [map_add,map_add, ← End.mul_apply, ← map_mul,inv_mul_cancel,map_one,map_neg,C_inv,End.one_apply]
  abel

lemma O_ver (g) : O c g ∘ₗ ver = LinearMap.id := by
  apply LinearMap.ext; intro y
  change X.ρ g 0 + C c g 0 + y = y
  simp

variable (x : Basis (Fin n) k X) (y : Basis (HiddenDim n m) k (Column X m))

def stage : Stage k G n m where
  V := X.toMatrix x
  R := (Y c).toMatrix y
  P := toMatrix y x view
  J := toMatrix y y swap
  T := toMatrix x y ver

lemma stage_O (g) : (stage c x y).O g = toMatrix y x (O c g) := by
  unfold O; rw [toMatrix_comp y y x]; rfl

lemma stage_V (g) : (stage c x y).V g = toMatrix x x (X.ρ g) := rfl

lemma stage_valid : (stage c x y).Valid := by
  constructor
  · intro f g
    simp only [stage_O,stage_V,← toMatrix_comp,← map_sub,← map_add]
    rw [O_mul]
  · intro g
    have j : (stage c x y).J = toMatrix y y swap := rfl
    simp only [j,stage_O,stage_V,← toMatrix_comp,O_inv]
  · intro g
    have t : (stage c x y).T = toMatrix x y ver := rfl
    rw [stage_O,t,← toMatrix_comp,O_ver,toMatrix_id]

theorem stage_detect [CompactSpace G] [IsUltrametricDist k]
    (h : X.IsContinuous) (i : LinearIndependent k (X.mkH1 ∘ c))
    (fix : ∀ a, (∀ g, X.ρ g a = a) → a = 0)
    (st : ∀ g, UnitBox (toMatrix x x (X.ρ g))) :
    ∃ y : Basis (HiddenDim n m) k (Column X m),
      Stage.Detect (stage c x y).O ∧ (stage c x y).Box := by
  obtain ⟨b,u,d⟩ := reading_basis (O c) (O_cont c h) (O_separates c i fix) x
    (x.prod (x.prod (Pi.basisFun k (Fin m))))
  have d' : Stage.Detect (stage c x b).O :=
    (funext (stage_O c x b)).symm ▸ d
  exact ⟨b,d', Stage.box _ d' (stage_valid ..) st (fun g => stage_O c x b g ▸ u g)⟩

end OAI.NumberTheory.Langlands.Reel.Chorus
