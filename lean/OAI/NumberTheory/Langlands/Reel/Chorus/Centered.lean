module

public import OAI.NumberTheory.Langlands.Reel.Chorus

/-!
# Basis for SR centered at a test element
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.Reel.Chorus
open LinearMap Module

variable {k G : Type} [NormedField k] [Group G] [TopologicalSpace G]
    {X : FRep k G} {m n : ℕ} (c : Fin m → X.Z1)


variable (x : Basis (Fin n) k X) (z : Basis (Fin m) k (Z m k))

abbrev full := x.prod (x.prod z)


abbrev shadow := stage c x (full x z)

lemma shadow_hor (g) :
    ((shadow c x z).O g).submatrix _root_.id Sum.inl = (shadow c x z).V g := by
  ext
  simp [shadow,stage_O, stage_V, toMatrix_apply,full,Basis.prod_apply,O_apply]

lemma shadow_ver (g) :
    ((shadow c x z).O g).submatrix _root_.id (Sum.inr ∘ Sum.inl) = 1 := by
  ext i j
  simp [shadow,stage_O,toMatrix_apply,full,Basis.prod_apply,O_apply,
    Matrix.one_apply,Finsupp.single_apply,eq_comm]

lemma shadow_C (g) :
    (shadow c x z).C g = toMatrix z x (C c g) := by
  ext
  simp [Stage.C,shadow,stage_O,toMatrix_apply,full,Basis.prod_apply,O_apply]

lemma shadow_centered (u) (det : (1 - toMatrix x x (X.ρ u)).det ≠ 0)
    (zero : ∀ i, (c i) u = 0) (d : Stage.Detect fun g => toMatrix z x (C c g)) :
    (shadow c x z).Centered u := by
  refine ⟨shadow_hor c x z,shadow_ver c x z,fun f g => ?_,?_,?_,det⟩
  · simp only [shadow_C]
    rw [stage_V,← toMatrix_comp,← map_add]
    congr 1
    apply LinearMap.ext; intro y
    rw [C_mul,add_comm]; rfl
  · rwa [funext (shadow_C c x z)]
  · have h : C c u = 0 := by
      apply LinearMap.ext; intro y
      simp [C_sum,zero]
    rw [shadow_C,h,map_zero]


section Lattice
variable {W I : Type} [AddCommGroup W] [Module k W]

def Good (b : Basis I k W) (y : W) : Prop := ∀ i, ‖b.repr y i‖ ≤ 1

@[simp] lemma good_zero (b : Basis I k W) : Good b 0 := fun _ => by simp

@[simp] lemma good_basis (b : Basis I k W) (i) : Good b (b i) := by
  classical
  intro j; by_cases i=j <;> simp [*]

@[simp] lemma good_neg (b : Basis I k W) (y) : Good b (-y) ↔ Good b y := by simp [Good]

lemma good_prod {L J : Type} [AddCommGroup L] [Module k L]
    (b : Basis I k W) (q : Basis J k L) (p) :
    Good (b.prod q) p ↔ Good b p.1 ∧ Good q p.2 := by
  simp [Good,Sum.forall,Basis.prod_repr_inl,Basis.prod_repr_inr]

lemma box_iff {L J : Type} [AddCommGroup L] [Module k L] [Fintype I] [DecidableEq I] [Fintype J]
    (b : Basis I k W) (q : Basis J k L) (f : W →ₗ[k] L) :
    UnitBox (toMatrix b q f) ↔ ∀ i, Good q (f (b i)) := by
  simp only [UnitBox, Good, toMatrix_apply]; exact forall_comm

end Lattice

lemma shadow_box (hv : ∀ g, UnitBox (toMatrix x x (X.ρ g)))
    (hc : ∀ g, UnitBox (toMatrix z x (C c g))) : (shadow c x z).Box := by
  have v g := (box_iff ..).mp (hv g)
  have k' g := (box_iff ..).mp (hc g)
  refine ⟨hv,fun g => ?_,?_,?_,?_⟩
  · apply (box_iff (full x z) (full x z) (ρ c g)).mpr
    rintro (i | (i | i)) <;> simp [full,good_prod,air_apply,Basis.prod_apply,v,k']
  · apply (box_iff (full x z) x view).mpr
    rintro (i | (i | i)) <;> simp [full,view,Basis.prod_apply]
  · apply (box_iff (full x z) (full x z) swap).mpr
    rintro (i | (i | i)) <;> simp [full,swap,Basis.prod_apply,good_prod]
  · apply (box_iff x (full x z) ver).mpr
    simp [full,ver,good_prod]

theorem stage_centered [CompactSpace G] (i : LinearIndependent k (X.mkH1 ∘ c))
    (st : ∀ g, UnitBox (toMatrix x x (X.ρ g)))
    (u) (det : (1 - toMatrix x x (X.ρ u)).det ≠ 0) (zero : ∀ j, (c j) u = 0) :
    ∃ z : Basis (Fin m) k (Z m k),
      (shadow c x z).Centered u ∧ (shadow c x z).Box := by
  obtain ⟨z,b,d⟩ := reading_basis (C c) (C_cont c)
    (fun a e => separates c i a ⟨0, fun g => by simp [e]⟩) x
    (Pi.basisFun k (Fin m))
  exact ⟨z,shadow_centered c x z u det zero d,shadow_box c x z st b⟩

end OAI.NumberTheory.Langlands.Reel.Chorus
