module

public import OAI.NumberTheory.Langlands.GM.SpecialTuple
public import OAI.NumberTheory.Langlands.GM.Up

/-!
# Uniform rationality above an exceptional place
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM


open Module LAG

variable {k n W W' : Type} [Field k] [CharZero k] [Fintype n] [DecidableEq n]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  [Group W'] [TopologicalSpace W'] [WeilDegree W']

private theorem op_conj {D : WD k W} (b : Basis n k D)
    {φ : W' →* W} {hφ : WeilDegree.Compatible φ}
    {D' : WD k W'} (b' : Basis n k D') (h : (D.comp φ hφ).Iso D') :
    ∃ z : Gl n k, ∀ i, z * opMat D b (Sum.map φ id i) * z⁻¹ = opMat D' b' i := by
  obtain ⟨e⟩ := h
  let f : D ≃ₗ[k] D' := e.toLinearEquiv
  let z : Gl n k := ⟨LinearMap.toMatrix b b' f.toLinearMap,
    LinearMap.toMatrix b' b f.symm.toLinearMap,
    by rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_symm, LinearMap.toMatrix_id],
    by rw [← LinearMap.toMatrix_comp, LinearEquiv.symm_comp, LinearMap.toMatrix_id]⟩
  refine ⟨z,fun i => ?_⟩
  have hf : f.toLinearMap ∘ₗ D.operator (Sum.map φ id i) = D'.operator i ∘ₗ f.toLinearMap := by
    refine LinearMap.ext fun x => ?_
    cases i with
    | inl w => exact e.intertwine w x
    | inr t => exact e.toHom.map_operator (.inr t) x
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext
  simp only [Units.val_mul,z,opMat_val]
  rw [← LinearMap.toMatrix_comp,← LinearMap.toMatrix_comp,hf]

variable [IsAlgClosed k]

def Bank (G : Subgroup (Gl n k)) (D : WD k W) (E : Subfield k) : Prop :=
  ∀ {W' Γ S : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']
    [Group Γ] [CommRing S] [Algebra k S]
    {C : LocalWD.Comparison k Γ W' S}
    {J : Subgroup (Gl n k)} {p : Γ →* J},
    Works C p → J ≤ G → idComp k G ≤ J →
    ∀ {D'} (_ : C.Frame ((taut J).comp p) D')
      {φ : W' →* W} {hφ : WeilDegree.Compatible φ},
      φ.range.FiniteIndex → (D.comp φ hφ).Iso D' → HasGood C p E

variable {G : Subgroup (Gl n k)} {D : WD k W} {B E : Subfield k}

theorem Bank.mono (h : Bank G D B) (le : B ≤ E) : Bank G D E := by
  intro W' Γ S _ _ _ _ _ _ C J p e j j' D' F φ hφ hi hd
  exact (h e j j' F hi hd).mono le

theorem exists_bank (t : Transverse G) (hc : ZClosed k (G : Set (Gl n k)))
    (b : Basis n k D) (hB : NF B)
    (hw : ∀ w i j, D.r.toMatrix b w i j ∈ B)
    (hn : ∀ i j, mon D b i j ∈ B) :
    ∃ E, NF E ∧ Bank G D E := by
  let r : W →* Gl n k := (D.r.toMatrix b).toHomUnits
  let x := opMat D b (.inr 1)
  have hx : Over B x := by
    have h := (exp_over (mon_nil D b)).mpr hn
    have e := exp_mon D b 1
    rw [one_smul] at e
    rw [e] at h
    exact h
  obtain ⟨E,hE,g⟩ := t.restrictions hc hB r hw x hx
  refine ⟨E,hE,?_⟩
  intro W' Γ S _ _ _ _ _ _ C J p e j j' D' F φ hφ hi hd
  obtain ⟨c⟩ := e.coordinates
  obtain ⟨z,hz⟩ := op_conj b (c.tautBasis F) hd
  have eqx : z * x * z⁻¹ = (c.read e (.inr 1)).val :=
    (hz (.inr 1)).trans (c.taut_eval ..)
  have eqr (w) : z * r (φ w) * z⁻¹ = (c.r e w).val := by
    have eq : r (φ w) = opMat D b (Sum.map φ id (.inl w)) := Units.ext rfl
    rw [eq,hz]
    exact c.taut_eval e F (.inl w)
  obtain ⟨a,ha,ar,ax⟩ := g _ hi z
    (by rintro _ ⟨w,rfl⟩; rw [eqr]; exact j (c.r e w).property)
    (eqx.symm ▸ j (c.read e (.inr 1)).property)
  rw [← idComp_eq j j'] at ha
  exact .of_conj e c ha
    (fun w => by rw [← eqr]; exact ar _ ⟨w,rfl⟩)
    (by rw [← eqx]; exact ax)

theorem model_bank (t : Transverse G) (hc : ZClosed k (G : Set (Gl n k)))
    (hdim : finrank k D = Fintype.card n)
    {l : Type} [Field l] [CharZero l] (f : l →+* k) (D₀ : WD l W)
    (hiso : (D₀.map f).Iso D) (hB : NF B)
    (hf : ∀ x, f x ∈ B) :
    ∃ E, NF E ∧ Bank G D E := by
  obtain ⟨b,_⟩ := Displays.of_iso (finBasis l D₀) hiso
  have eq : Fintype.card n = finrank l D₀ := by
    rw [← hdim,finrank_eq_card_basis b,Fintype.card_fin]
  obtain ⟨b,h⟩ := Displays.of_iso
    ((finBasis l D₀).reindex (Fintype.equivFinOfCardEq eq).symm) hiso
  refine exists_bank t hc b hB (fun w i j => ?_) (fun i j => ?_)
  · rw [← h.weil]; exact hf _
  · rw [← h.mono]; exact hf _

end OAI.NumberTheory.Langlands.GM
