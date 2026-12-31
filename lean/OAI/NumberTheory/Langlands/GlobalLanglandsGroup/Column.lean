module

public import OAI.NumberTheory.Langlands.MGL.Split
public import OAI.NumberTheory.Langlands.GlobalCharacter

/-!
# Column geometry for inverse lower bound
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Column

open MGL Topology
open scoped Matrix

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)
local notation "A" => Fin n → Adele F

def col (g : G) : A →+ A := g.val.mulVecLin.toAddMonoidHom

lemma col_apply (g : G) (z : A) : col g z = g.val *ᵥ z := rfl

lemma col_mul (g h : G) (z : A) : col (g*h) z = col g (col h z) :=
  (Matrix.mulVec_mulVec z g.val h.val).symm

lemma col_one (z : A) : col (1 : G) z = z := Matrix.one_mulVec _

lemma col_inv (g : G) (z : A) : col g (col g⁻¹ z) = z := by
  rw [← col_mul, mul_inv_cancel, col_one]

lemma continuous_col (g : G) : Continuous (col g) :=
  continuous_const.matrix_mulVec continuous_id'

lemma col_nhds (g : G) {K : Set A} (h : K ∈ 𝓝 (0 : A)) : col g '' K ∈ 𝓝 (0 : A) := by
  refine Filter.mem_of_superset ((continuous_col g⁻¹).continuousAt.preimage_mem_nhds ?_)
    (show col g⁻¹ ⁻¹' K ⊆ col g '' K from fun z hz ↦ ⟨_, hz, col_inv g z⟩)
  simpa

lemma col_iterate (g : G) (i : ℕ) (z : A) : (col g)^[i] z = col (g^i) z := by
  induction i with
  | zero => simp [col_one]
  | succ i ih => rw [Function.iterate_succ_apply', ih, pow_succ', col_mul]

variable (ψ : AddCharacter (Adele F))

/-- Character indexed by rational row. -/
def row (x : Fin n → F) : AddCharacter A :=
  .mk (fun z ↦ ψ ((fun i ↦ algebraMap F (Adele F) (x i)) ⬝ᵥ z))
    (by simp [dotProduct_add]) (ψ.continuous.comp (continuous_const.dotProduct continuous_id'))

lemma row_apply (x : Fin n → F) (z : A) :
    row ψ x z = ψ ((fun i ↦ algebraMap F (Adele F) (x i)) ⬝ᵥ z) := rfl

lemma inj (h : ψ.IsGlobal) : Function.Injective (row ψ (n := n)) := by
  intro x y he
  funext i
  by_contra hxy
  refine h.1 (AddCharacter.ext fun t ↦ ?_)
  let a := algebraMap F (Adele F) (x i - y i)⁻¹ * t
  have h' := DFunLike.congr_fun he (Pi.single i a)
  rw [row_apply, row_apply, dotProduct_single, dotProduct_single] at h'
  have ht : algebraMap F (Adele F) (x i) * a - algebraMap F (Adele F) (y i) * a = t := by
    unfold a
    rw [← sub_mul, ← map_sub, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ (sub_ne_zero.mpr hxy), map_one, one_mul]
  rw [AddCharacter.one_apply, ← ht, ψ.map_sub, h', div_self']

lemma div (k : ℕ) (hk : 0 < k) (x : Fin n → F) :
    ∃ y, ∀ z, row ψ x z = row ψ y (k • z) := by
  refine ⟨fun i ↦ x i / k, fun z ↦ ?_⟩
  rw [row_apply, row_apply]
  apply congrArg
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  beta_reduce
  rw [Pi.smul_apply, nsmul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap F (Adele F)),
    ← map_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')]

/-- Input from cocompactness of rational adeles. -/
def CoverInput (F : Type) [Field F] [NumberField F] : Prop :=
  ∃ S : Set (Adele F), IsCompact S ∧ ∀ t, ∃ z ∈ S, ∃ x : F, t = z + algebraMap F (Adele F) x

lemma column_box (h : ψ.IsGlobal) (hF : CoverInput F) :
    ∃ B : Set A, IsCompact B ∧ ∀ t, ∃ z ∈ B, ∀ x, row ψ x z = row ψ x t := by
  obtain ⟨S, hs, hS⟩ := hF
  refine ⟨Set.pi Set.univ (fun _ ↦ S), isCompact_univ_pi (fun _ ↦ hs), fun t ↦ ?_⟩
  choose z hz y hy using fun i ↦ hS (t i)
  refine ⟨z, fun i _ ↦ hz i, fun x ↦ ?_⟩
  have ht : t = z + fun i ↦ algebraMap F (Adele F) (y i) := funext hy
  rw [ht, AddCharacter.map_add]
  refine (mul_eq_left.mpr ?_).symm
  simp_rw [row_apply, dotProduct, ← map_mul, ← map_sum]
  exact h.2 _

lemma column_uniform (h : ψ.IsGlobal) (hF : CoverInput F) {C : Set G} (hc : IsCompact C) :
    ∃ K : Set A, IsCompact K ∧ K ∈ 𝓝 (0 : A) ∧
      ∀ g ∈ C, ∀ t, ∃ z ∈ K, ∀ x, row ψ x (col g z) = row ψ x t := by
  obtain ⟨B, hB, he⟩ := column_box (n := n) ψ h hF
  obtain ⟨U, hU, hu⟩ := exists_compact_mem_nhds (0 : A)
  have hc' : Continuous (fun p : G × A ↦ col p.1⁻¹ p.2) :=
    (Units.continuous_val.comp continuous_fst.inv).matrix_mulVec continuous_snd
  refine ⟨_, hU.union ((hc.prod hB).image hc'), Filter.mem_of_superset hu Set.subset_union_left,
    fun g hg t ↦ ?_⟩
  obtain ⟨z, hz, he⟩ := he t
  refine ⟨col g⁻¹ z, Or.inr ⟨(g, z), ⟨hg, hz⟩, rfl⟩, ?_⟩
  rwa [col_inv]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Column
