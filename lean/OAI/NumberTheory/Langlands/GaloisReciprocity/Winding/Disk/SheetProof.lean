module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Sheet
public import OAI.ArithmeticGeometry.Langlands.BranchAPI
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.PlacesContactSum
import OAI.NumberTheory.Langlands.MatchesPath
import OAI.ArithmeticGeometry.Langlands.AinfContact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.BoxMatch
import OAI.NumberTheory.Langlands.VisibleCp
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.KernelDiffProof

/-!
# Sheet data from the path through an evaluation

Choose the associated embedding into Cp. For a base label i and labels
in its inertia packet, take a common uniformizer and form the crown
of its values. These distances give exactly the packet contact kernel;
the light bound follows from the different. The address rule realizes
the crown as local inertia orbit of a model uniformizer.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Mixed WeightMonodromy.Lift AinfOrder
open scoped _root_.NumberField Classical
variable {p : Nat.Primes} {K : GField}
         {v : FinPlace K} {ι : K →+* Cp p} {i : K.G} {π : 𝓞 K}

private def tips (v : FinPlace K) (i : K.G) :=
  Finset.univ.image (fun g : v.inertia ℚ => i * g.val)

private lemma tips_card (v : FinPlace K) (i : K.G) : (tips v i).card = v.ramIdx ℚ := by
  rw [tips,Finset.card_image_of_injective,Finset.card_univ,
    ← Nat.card_eq_fintype_card,FinPlace.card_inertia]
  exact fun _ _ he => Subtype.ext (mul_left_cancel he)

private lemma mem_tips {j} :
    j ∈ tips v i ↔ i⁻¹ * j ∈ v.inertia ℚ := by
  rw [tips, Finset.mem_image]
  constructor
  · rintro ⟨g, _, rfl⟩
    simpa only [inv_mul_cancel_left] using g.property
  · exact fun h => ⟨⟨_,h⟩,Finset.mem_univ _,mul_inv_cancel_left i j⟩

private lemma base_mem (v : FinPlace K) (i : K.G) : i ∈ tips v i := by simp [mem_tips]

private lemma tips_pair {j k} (hj : j ∈ tips v i) :
    j⁻¹ * k ∈ v.inertia ℚ ↔ k ∈ tips v i := by
  rw [mem_tips] at *
  constructor
  · intro h
    simpa using (v.inertia ℚ).mul_mem hj h
  · intro h
    simpa [mul_assoc] using (v.inertia ℚ).mul_mem ((v.inertia ℚ).inv_mem hj) h

private lemma in_crown [BoxBranchAPI] (hp : PlaceNorm v ι) (i : K.G) :
    ∃ (C : Crown p K.G) (π : 𝓞 K), Sheet C i ι π (v.ramIdx ℚ) ∧
      C.tips = tips v i ∧ Matches C (bandKernel v) := by
  obtain ⟨π,hu⟩ := hp.uniform_conj i⁻¹
  have hs j (hj : j ∈ tips v i) :
      sheet p (Fσ ι i⁻¹) 0 = sheet p (Fσ ι j⁻¹) 0 := by
    rw [mem_tips] at hj
    have he := Price.sheet_iff hp i j 0 0
    simp only [neg_zero] at he
    exact he.mpr (by simpa)
  have hall j hj := (BoxBranchAPI.sheet hu 0).uniform (hs j hj)
  let r (j : K.G) := Fσ ι j⁻¹ π
  have hd j k (hj : j ∈ tips v i) (hk : k ∈ tips v i) :
      dist (r j) (r k) = v.displacement (j⁻¹ * k) := by
    have hdiff := (BoxBranchAPI.sheet (hall j hj) 0).max_diff
      ((hs j hj).symm.trans (hs k hk))
    rw [dist_eq_norm_sub]
    conv_rhs => rw [← inv_inv k]
    exact le_antisymm (hp.le_displacement ..) (hp.displacement_le _ _ hdiff)
  let C : Crown p K.G := {
    tips := tips v i
    nonempty := ⟨_,base_mem v i⟩
    root := r
    small := by
      intro j hj
      have h := hall j hj
      rw [show ‖r j‖ = _ from h.norm]
      exact (pRad_strictAnti p (one_div_pos.mpr (Nat.cast_pos.mpr h.pos))).trans_eq (pRad_zero _)
    distinct := by
      intro j hj k hk h
      by_contra! hne
      have hp' := v.displacement_pos (show j⁻¹*k ≠ 1 by rw [Ne,inv_mul_eq_one]; exact hne)
      rw [←hd j k hj hk,h,dist_self] at hp'
      exact hp'.false
  }
  refine ⟨C,π,⟨base_mem _ _,hu,fun _ _ => rfl,hs⟩,rfl,fun j hj k => ?_⟩
  rw [bandKernel_inertiaNum]
  by_cases hk : k ∈ C.tips
  · rw [Crown.depths_eq hk,←v.contact_eq]
    change -Real.log (dist (r j) (r k)) = _
    rw [hd j k hj hk]
    rfl
  · rw [Crown.depths,ite_eq_right hk,v.inertiaNum_eq_zero (mt (tips_pair (i := i) hj).mp hk),mul_zero]

private lemma light [LocalContactSum] {C : Crown p K.G} (hv : v.p = p)
    (hm : Matches C (bandKernel v)) : C.Light (slack p K) := by
  subst p
  intro i hi
  rw [Crown.span_eq]
  calc
    _ = ∑ j, bandKernel v (i⁻¹ * j) := Finset.sum_congr rfl fun j _ => hm i hi j
    _ = ∑ j, bandKernel v j := Equiv.sum_comp (Equiv.mulLeft i⁻¹) (bandKernel v)
    _ ≤ _ := by
      simp only [bandKernel_inertiaNum, ← Finset.mul_sum]
      rw [slack, mul_comm _ (logPrime _)]
      have hp : 0 < logPrime v.p := Real.log_pos (by exact_mod_cast v.p.property.one_lt)
      have hv := v.sum_inertiaNum_le
      rw [Nat.factorization_def _ v.p.property] at hv
      exact mul_le_mul_of_nonneg_left hv hp.le

variable {C : Crown p K.G} {u : ClosureHom ℚ ℚ_[p]}

private lemma addresses {j : K.G} :
    j ∈ tips (K.visible u) i ↔ ∃ g, address u i g = j := by
  rw [mem_tips, ← Subgroup.inv_mem_iff, mul_inv_rev, inv_inv, ← K.map_localProj u]
  have he (g : inertia p) :
      K.localProj u g = j⁻¹*i ↔ address u i g = j := by
    change _ ↔ (K.localProj u g * i⁻¹)⁻¹ = j
    rw [inv_eq_iff_eq_inv, mul_inv_eq_iff_eq_mul]
  constructor
  · rintro ⟨g,hg,h⟩
    exact ⟨⟨g,hg⟩,(he _).mp h⟩
  · rintro ⟨g,h⟩
    exact ⟨g,g.property,(he g).mpr h⟩

private lemma based (ht : C.tips = tips (K.visible u) i)
    (hs : Sheet C i (K.localCp u) π ((K.visible u).ramIdx ℚ)) :
    ∃ M, Indexed C u i M := by
  have hj j : j ∈ C.tips ↔ ∃ g, address u i g = j := by rw [ht]; exact addresses
  have he g : C.root (address u i g) = (g : Gp p) • C.root i := by
    rw [hs.root _ ((hj _).mpr ⟨g,rfl⟩),hs.root _ hs.mem]
    change K.localCp u (((K.localProj u g * i⁻¹)⁻¹)⁻¹ π) = _
    rw [inv_inv]
    exact K.localCp_localProj u g (i⁻¹ π)
  refine ⟨⟨C.root i,?_, C.tips.image C.root,?_,?_⟩,hj,he⟩
  · rw [hs.root _ hs.mem]
    exact ⟨K.localEmb u (i⁻¹ π),rfl⟩
  · intro x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j,h,rfl⟩
      obtain ⟨g,rfl⟩ := (hj j).mp h
      exact ⟨g,g.property,(he g).symm⟩
    · rintro ⟨g,hg,rfl⟩
      exact ⟨_, (hj _).mpr ⟨_,rfl⟩, he ⟨g,hg⟩⟩
  · rw [Finset.card_image_of_injOn C.distinct,ht,tips_card,hs.root _ hs.mem,hs.uniform.norm]
    have hn := Nat.cast_pos (α := ℝ) |>.mpr hs.uniform.pos
    rw [pRad, ←Real.rpow_mul_natCast (Nat.cast_nonneg _),neg_mul,
      one_div,inv_mul_cancel₀ hn.ne',Real.rpow_neg_one]

theorem sheetAPI [Arith.HaveGroupingKit] [BoxBranchAPI] [LocalContactSum] : SheetAPI where
  sheet {B} _ _ T {p K} e i := by
    -- As in Pressure.locator_at: follow the place tower embedding.
    let u : ClosureHom ℚ ℚ_[p] := {
      base := algebraMap _ _
      bar := (B.path p e T).emb.toRingHom
      commutes := DFunLike.congr_fun (Subsingleton.elim
        ((B.path p e T).emb.toRingHom.comp (algebraMap ℚ _))
        ((algebraMap _ _).comp (algebraMap ℚ ℚ_[p])))
    }
    have he : K.visible u = B.sector p e K := by
      apply Place.finite.inj
      refine Place.ext fun x => ?_
      change (K.visible u).toPlace.abv x = (B.sector p e K).toPlace.abv x
      obtain ⟨n,hn⟩ := T.cofinal K
      rw [← LField.norm_localEmb]
      change ‖(B.path p e T).emb (K.emb x)‖ = _
      rw [← GField.emb_incl hn, PlaceTower.Path.norm_emb, ← B.restrict_sector p e hn]
      rw [FinPlace.abv_restrict]
      rfl
    rw [← he]
    have hp : PlaceNorm (K.visible u) (K.localCp u) := K.norm_localCp u
    obtain ⟨C,π,hs,ht,hm⟩ := in_crown hp i
    exact ⟨C,K.localCp u,π,B.matches_choice T p e K,hs,hm,
      light (K.p_visible u) hm,u,i,based ht hs⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
