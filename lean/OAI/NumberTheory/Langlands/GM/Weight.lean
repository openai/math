module

public import OAI.NumberTheory.Langlands.GM.Lie
public import OAI.NumberTheory.Langlands.GM.Orth

/-!
# The rational weight lattice of a matrix group.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)


/-- Rational Cartan (spanned by the rational diagonal tangent vectors). -/
def qCartan : Submodule ℚ (ι → ℚ) :=
  Submodule.span ℚ {r | Tangent G (diagonal (fun i => ↑(r i)))}

/-- Project a coordinate character in the diagonal torus to the Cartan. -/
def projCoord (i : ι) : ι → ℚ :=
  ortProj (qCartan G) *ᵥ Pi.single i 1

lemma projCoord_mem (i : ι) : projCoord G i ∈ qCartan G := ortProj_mem _ _

lemma dot_projCoord (i : ι) {r} (hr : r ∈ qCartan G) :
    r ⬝ᵥ projCoord G i = r i := by
  have := mem_ort _ |>.mp (sub_ortProj (qCartan G) (Pi.single i 1)) r hr
  rw [star_trivial, dotProduct_sub, dotProduct_single_one, sub_eq_zero] at this
  exact this.symm

def projInt : (ι → ℤ) →ₗ[ℤ] (ι → ℚ) where
  toFun m := ∑ i, m i • projCoord G i
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

def weightModule : Submodule ℤ (ι → ℚ) := LinearMap.range (projInt G)

/-- Weight lattice Λ, sitting in the rational Cartan. -/
abbrev Weight : Type := weightModule G

instance : Module.Finite ℤ (weightModule G) :=
  Module.Finite.range _

def wtInt : (ι → ℤ) →ₗ[ℤ] Weight G :=
  (projInt G).rangeRestrict

lemma wtInt_surjective : Function.Surjective (wtInt G) :=
  (projInt G).range_rangeRestrict |> LinearMap.range_eq_top.mp

def eps (i : ι) : Weight G := wtInt G (Pi.single i 1)

@[simp] lemma val_eps (i : ι) : (eps G i).val = projCoord G i := by
  change ∑ j : ι, (Pi.single i 1 : ι → ℤ) j • projCoord G j = _
  simp [Pi.single_apply]

lemma wtInt_sum (m : ι → ℤ) : wtInt G m = ∑ i, m i • eps G i := by
  apply Subtype.ext
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, val_eps]
  rfl

variable {G}

lemma mem_qCartan (w : Weight G) : w.val ∈ qCartan G := by
  obtain ⟨m,rfl⟩ := wtInt_surjective G w
  exact Submodule.sum_mem _ fun _ _ => zsmul_mem (projCoord_mem G _) _


lemma ext_eps {C : Type*} [AddCommGroup C] {f g : Weight G →+ C}
    (h : ∀ i, f (eps G i) = g (eps G i)) : f = g := by
  ext w
  obtain ⟨m,rfl⟩ := wtInt_surjective G w
  simp only [wtInt_sum, map_sum, map_zsmul, h]

def wdot : Weight G →+ Weight G →+ ℚ where
  toFun w := {
    toFun := fun v => w.val ⬝ᵥ v.val
    map_zero' := dotProduct_zero _
    map_add' := fun _ _ => dotProduct_add .. }
  map_zero' := AddMonoidHom.ext fun _ => zero_dotProduct _
  map_add' _ _ := AddMonoidHom.ext fun _ => add_dotProduct ..

lemma wdot_comm (w v : Weight G) : wdot w v = wdot v w := dotProduct_comm ..

@[simp] lemma wdot_eps (w : Weight G) (i) : wdot w (eps G i) = w.val i := by
  change w.val ⬝ᵥ (eps G i).val = _
  rw [val_eps, dot_projCoord _ _ (mem_qCartan w)]

lemma wdot_pos {w : Weight G} (h : w ≠ 0) : 0 < wdot w w := by
  have h' : w.val ≠ 0 := fun e => h (Subtype.ext e)
  exact lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))
    (Ne.symm (mt dotProduct_self_eq_zero.mp h'))

lemma wdot_nonneg (w : Weight G) : 0 ≤ wdot w w := by
  obtain rfl|h := eq_or_ne w 0
  · simp
  exact (wdot_pos h).le

lemma wt_ext {w v : Weight G} (h : ∀ r, wdot w r = wdot v r) : w = v :=
  Subtype.ext (funext fun i => by simpa using h (eps G i))
