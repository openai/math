module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.ResultBasic
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.FlagsOrbit
public import OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs

/-!
# An orbit criterion

A period matrix moves the jet to a rational point. Then under field
automorphisms it transforms by the period jump. For genericity over
E it suffices that period jumps (times scalars) for automorphisms fixing
finitely many prescribed elements of E are Zariski dense in the group.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open Groups Matrix

variable {g : ℕ}

namespace Flags

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {a : GLFlag g} {x : Flag g R}

theorem image_smul (c : ℂˣ) (a : GLFlag g) (x : Flag g R) :
    image (c • a) x = (c : ℂ) • image a x := by
  rw [image,image,gl_smul_val,← Matrix.smul_mul]
  congr 1
  ext
  rw [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul, _root_.map_mul,
    Matrix.smul_apply, Matrix.map_apply, Algebra.smul_def]

theorem act_smul (c : ℂˣ) (d : Admissible a x) :
    Admissible (c • a) x ∧ act (c • a) x = act a x := by
  apply act_of_image_eq (w := (c : ℂ) • top a x)
  rw [image_smul,d.image_eq]
  simp

end Flags

open Flags

variable {ι : Type} {r : ℕ}
variable {j : FlagJet g ι r} {P : GLFlag g}

theorem twist_of_period (d : Admissible P j) (h : IsRationalPoint qbar (act P j))
    {σ : GalC} (hσ : Groups.Fixes σ qbar) :
    Admissible (P⁻¹ * twist σ P)⁻¹ j ∧
      act (P⁻¹ * twist σ P)⁻¹ j = twist σ j := by
  obtain ⟨d',e⟩ := act_twist d σ
  rw [h σ hσ] at e
  rw [_root_.mul_inv_rev,inv_inv]
  obtain ⟨hd,he⟩ := act_comp d (e ▸ d'.inv)
  exact ⟨hd,he.trans (e ▸ act_inv d')⟩

attribute [local instance high] zariski

theorem orbit_of_period [Finite ι]
    (d : Admissible P j) (h : IsRationalPoint qbar (act P j))
    {M : Subgroup (GLFlag g)} (hc : ZClosed (SetLike.coe M))
    (hd : DefinedOver qbar (SetLike.coe M))
    (hjump : ∀ σ : GalC, Groups.Fixes σ qbar → P⁻¹ * twist σ P ∈ M)
    (E : IntermediateField qbar ℂ)
    (dense : ∀ s : Finset E,
      SetLike.coe M ⊆ zClosure {u | ∃ (c : ℂˣ) (σ : GalC), Groups.Fixes σ qbar ∧
        (∀ x ∈ s, σ x.val = x.val) ∧ u = c • (P⁻¹ * twist σ P)⁻¹}) :
    OrbitResult E M j where
  locallyClosed a := isLocallyClosed_orbit hc _ _
  field_eq _ := jetField_act
  defined a ha := definedOver_orbit hd (fun σ hσ => mem_orbit_one.mpr
    ⟨_,M.inv_mem (hjump σ hσ),twist_of_period d h hσ⟩) ha
  generic a ha hne := by
    let T := zClosureOver E {act a j}
    have ht : ZClosed T := zClosed_zClosureOver
    obtain ⟨s,hs⟩ := ht.exists_finite_params definedOver_zClosureOver
    let U := T ∩ {x | Admissible a j}
    have hu : ZClosed U :=
      ht.inter (by by_cases e : Admissible a j <;> simp [e,ZClosed])
    have sub : orbit a M j ⊆ U := by
      rintro _ ⟨m,hm,had,rfl⟩
      apply hu.zClosure_eq.subset
      refine act_mem_zClosure (regular_const.mul regular_id) regular_const ?_ (dense s hm) had
      rintro _ ⟨c,σ,hσ,hfix,rfl⟩ had'
      obtain ⟨d₀,e₀⟩ := twist_of_period d h hσ
      obtain ⟨ds,es⟩ := act_smul c d₀
      dsimp only [id] at had' ⊢
      rw [act_mul had' ds,es,e₀]
      rw [admissible_mul ds,es,e₀] at had'
      have da := (act_twist had' σ.symm).1
      rw [ha σ.symm hσ.symm,twist_symm_twist] at da
      refine ⟨?_,da⟩
      simpa only [twist_act da,ha σ hσ] using
        hs σ hfix (subset_zClosureOver (Set.mem_singleton _))
    exact ⟨(sub hne.choose_spec).2,fun _ hx => (sub hx).1⟩

end OAI.NumberTheory.Transcendence.MixedTate.Jets
