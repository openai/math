module

public import OAI.NumberTheory.Langlands.AbsGal.Abs
public import OAI.NumberTheory.Langlands.Ram.UpperSize
public import OAI.NumberTheory.Langlands.UnramPart
import OAI.NumberTheory.Langlands.Ram.Projection
import OAI.NumberTheory.Langlands.Ram.ProjectionPlus
import OAI.NumberTheory.Langlands.Ram.PairGenerator

/-!
# Inertia orbit of a uniformizer
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

open Filter
open scoped Topology

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L]

variable {K L} (f : L →ₐ[K] AlgClosure K)

theorem pair_pos_iff_inertia (g : L →ₐ[K] AlgClosure K) :
    0 < pair K f g ↔ ∃ σ ∈ AbsGal.inertia K, σ.toAlgHom.comp f = g := by
  have h := height_lt_pair f g (c := 0) le_rfl
  rw [height_zero, AbsGal.upperPlus_of_neg K (by norm_num)] at h
  exact h

theorem unramPart_mem_maxUnram {x : L} (hx : x ∈ unramPart K L) :
    f x ∈ maxUnram K := by
  rw [maxUnram,IntermediateField.mem_fixedField_iff]
  intro σ hσ
  have h := (pair_pos_iff_inertia f _).mpr ⟨σ,hσ,rfl⟩
  rw [unramPart.pair_pos] at h
  exact (DFunLike.congr_fun h ⟨x,hx⟩).symm

theorem poly_maxUnram {π : L} (hπ : IsUnif π) {x : L} (hx : x ∈ integers L) :
    ∃ P : Polynomial L, P.natDegree < ramIndex K L ∧ P.eval π = x ∧
      ∀ n, P.coeff n ∈ integers L ∧ f (P.coeff n) ∈ maxUnram K := by
  obtain ⟨P,hd,he,hc⟩ := unramPart.poly_unif K L hπ hx
  exact ⟨P,hd,he,fun n ↦ ⟨(hc n).1,unramPart_mem_maxUnram f (hc n).2⟩⟩

lemma upper_orbit_card_unif {π : L} (hπ : IsUnif π) (r : ℝ) :
    Nat.card (MulAction.orbit (AbsGal.upper K r) (f π)) = upperSize K L r := by
  have h {s : ℝ} (hs : -1 < s) :
      Nat.card (MulAction.orbit (AbsGal.upper K s) (f π)) = upperSize K L s := by
    rw [upperSize_card f hs]
    let U := AbsGal.upper K s
    let X := MulAction.orbit U (f π)
    let d : WithTop ℝ := ↑(height K L (s+1))
    have hd : 0 < d := WithTop.coe_lt_coe.mpr ((height_pos K L).mpr (by linarith))
    have hp (g : L →ₐ[K] AlgClosure K) : d ≤ pair K f g ↔ ∃ σ ∈ U, σ.toAlgHom.comp f = g := by
      simpa using height_le_pair f g (show 0 < s+1 by linarith)
    let F (g : {g : L →ₐ[K] AlgClosure K // d ≤ pair K f g}) : X :=
      ⟨g.val π,by
        obtain ⟨σ,hσ,e⟩ := (hp _).mp g.prop
        exact ⟨⟨σ,hσ⟩,DFunLike.congr_fun e π⟩⟩
    have hi : Function.Injective F := by
      intro a b e
      have hp' : 0 < pair K a.val b.val := hd.trans_le
        ((le_min (by rw [pair_comm]; exact a.prop) b.prop).trans (min_le_pair K _ f _))
      have e' : a.val π = b.val π := congrArg Subtype.val e
      apply Subtype.ext
      rw [← pair_eq_top_iff K,pair_unif K hp' hπ,e',sub_self,depth_zero]
    have hs : Function.Surjective F := by
      rintro ⟨_,σ,rfl⟩
      exact ⟨⟨_,(hp _).mpr ⟨σ,σ.prop,rfl⟩⟩,rfl⟩
    exact Nat.card_congr (Equiv.ofBijective F ⟨hi,hs⟩).symm
  rcases le_or_gt r 0 with hr|hr
  · rw [AbsGal.upper_of_nonpos K hr,upperSize_of_nonpos K L hr]
    rw [← AbsGal.upper_zero K]
    simpa only [upperSize_zero] using h (show (-1:ℝ) < 0 by norm_num)
  · exact h (by linarith)

theorem inertia_orbit_card_unif {π : L} (hπ : IsUnif π) :
    Nat.card (MulAction.orbit (AbsGal.inertia K) (f π)) = ramIndex K L := by
  rw [← AbsGal.upper_zero K]
  simpa only [upperSize_zero] using upper_orbit_card_unif f hπ 0

lemma finite_inertia_orbit_unif {π : L} (hπ : IsUnif π) :
    Finite (MulAction.orbit (AbsGal.inertia K) (f π)) :=
  Nat.finite_of_card_ne_zero ((inertia_orbit_card_unif f hπ).symm ▸ (ramIndex_pos K L).ne')

theorem norm_prod_inertia_orbit_unif {π : L} (hπ : IsUnif π)
    [Fintype (MulAction.orbit (AbsGal.inertia K) (f π))] :
    ‖∏ x : MulAction.orbit (AbsGal.inertia K) (f π), x.val‖ = ‖(uniformizer K : K)‖ := by
  have h (x : MulAction.orbit (AbsGal.inertia K) (f π)) :
      ‖x.val‖ = ‖(uniformizer L : L)‖ := by
    obtain ⟨_,σ,rfl⟩ := x
    exact (emb_norm (σ.val.toAlgHom.comp f) π).trans hπ.norm_eq
  rw [norm_prod,Finset.prod_congr rfl (fun x _ ↦ h x),Finset.prod_const,Finset.card_univ,
    ← Nat.card_eq_fintype_card,inertia_orbit_card_unif f hπ]
  exact (norm_uniformizer_eq K L).symm

end OAI.NumberTheory.Langlands.Ram
