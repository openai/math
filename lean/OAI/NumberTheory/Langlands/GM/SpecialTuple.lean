module

public import OAI.NumberTheory.Langlands.GM.Rational
public import OAI.NumberTheory.Langlands.GM.Fixed

/-!
# Simultaneous rationality for all restrictions of a fixed group tuple
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM


open Set LAG

variable {n k : Type} [Fintype n] [DecidableEq n] [Field k]
variable {A Γ : Type} [Group A] [Group Γ]

theorem closure_range_finiteIndex [Coord k A] [RegularGroup k A]
    (r : Γ →* A) (U : Subgroup Γ) (h : U.FiniteIndex) :
    zClosureGroup k (U.map r) ∈ Icc (idComp k (zClosureGroup k r.range))
      (zClosureGroup k r.range) := by
  have hi : (U.map r).IsFiniteRelIndex r.range := by
    constructor
    rw [← Subgroup.index_comap]
    have := Subgroup.finiteIndex_of_le (Subgroup.le_comap_map r U)
    exact Subgroup.FiniteIndex.index_ne_zero
  exact ⟨idComp_zClosure_le_of_finiteIndex hi,zClosure_mono (U.map_le_range r)⟩

private theorem sample (s : Set (Gl n k)) :
    ∃ (ι : Type) (_ : Finite ι) (x : ι → Gl n k), (∀ i, x i ∈ s) ∧
      ∀ u v : Gl n k,
        (∀ i, u * x i * u⁻¹ = v * x i * v⁻¹) →
        ∀ y ∈ s, u * y * u⁻¹ = v * y * v⁻¹ := by
  obtain ⟨t,ht,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := k)
    (Units.val '' s)).mp (IsNoetherian.noetherian _)
  choose x hx eq using fun i : t => ht i.property
  refine ⟨t,inferInstance,x,hx,fun u v huv y hy => Units.ext ?_⟩
  have p : y.val ∈ Submodule.span k (Units.val '' s) := Submodule.subset_span ⟨_,hy,rfl⟩
  rw [e] at p
  change u.val * y.val * u⁻¹.val = v.val * y.val * v⁻¹.val
  generalize y.val = m at *
  induction p using Submodule.span_induction with
  | mem a ha =>
    rw [← show (x ⟨a,ha⟩).val = a from eq ⟨a,ha⟩]
    exact congrArg Units.val (huv _)
  | zero => simp
  | add _ _ _ _ h h' => simp only [mul_add, add_mul, h, h']
  | smul _ _ _ h => simp only [mul_smul_comm, smul_mul_assoc,h]

variable [CharZero k] [IsAlgClosed k] {G : Subgroup (Gl n k)} {B : Subfield k}

theorem Transverse.many (t : Transverse G) (hB : NF B)
    {s : Set (Gl n k)} (hs : ∀ y ∈ s, Over B y) :
    ∃ E, NF E ∧ ∀ z : Gl n k, (∀ y ∈ s, z * y * z⁻¹ ∈ G) →
      ∃ a ∈ idComp k G, ∀ y ∈ s, Over E (a * (z * y * z⁻¹) * a⁻¹) := by
  obtain ⟨ι,_,x,hx,samp⟩ := sample s
  obtain ⟨E,hE,h⟩ := t x (fun i => (hs _ (hx i)).mono hB.le_alg)
  refine ⟨B ⊔ E,hB.sup hE,fun z hz => ?_⟩
  obtain ⟨a,ha,p⟩ := h z (fun i => hz _ (hx i))
  refine ⟨a,ha,fun y hy => over_of_fix (fun σ hσ => ?_)⟩
  let u := a * z
  have r (q) : a * (z * q * z⁻¹) * a⁻¹ = u * q * u⁻¹ := by simp [u,mul_assoc]
  rw [r,map_mul,map_mul,map_inv,(hσ.mono le_sup_left).gl (hs y hy)]
  refine samp _ _ (fun i => ?_) y hy
  have e := (hσ.mono le_sup_right).gl (p i)
  rwa [r,map_mul,map_mul,map_inv,(hσ.mono le_sup_left).gl (hs _ (hx i))] at e

theorem Transverse.restrictions (t : Transverse G)
    (hc : ZClosed k (G : Set (Gl n k)))
    (hB : NF B)
    (r : Γ →* Gl n k) (hr : ∀ g, Over B (r g))
    (x : Gl n k) (hx : Over B x) :
    ∃ E, NF E ∧ ∀ (U : Subgroup Γ), U.FiniteIndex →
      ∀ z : Gl n k, (∀ g ∈ U, z * r g * z⁻¹ ∈ G) → z * x * z⁻¹ ∈ G →
        ∃ a ∈ idComp k G,
          (∀ g ∈ U, Over E (a * (z * r g * z⁻¹) * a⁻¹)) ∧
          Over E (a * (z * x * z⁻¹) * a⁻¹) := by
  let I := Icc (idComp k (zClosureGroup k r.range)) (zClosureGroup k r.range)
  have : Finite I := finite_Icc_idComp.to_subtype
  let s (J : I) := insert x ((J.val : Set (Gl n k)) ∩ Set.range r)
  have hs (J : I) : ∀ y ∈ s J, Over B y := by
    rintro y (rfl | ⟨-,g,rfl⟩)
    · exact hx
    · exact hr g
  obtain ⟨E,hE,h⟩ := NF.collect _ (fun J => t.many hB (hs J))
  refine ⟨E,hE,fun U hi z hz hz' => ?_⟩
  let J : I := ⟨_,closure_range_finiteIndex r U hi⟩
  have hU : (J.val : Set (Gl n k)) ⊆ (fun y => z * y * z⁻¹) ⁻¹' (G : Set (Gl n k)) := by
    refine zClosure_minimal ?_ (hc.preimage (by fun_prop))
    rintro _ ⟨g,hg,rfl⟩
    exact hz g hg
  obtain ⟨_,le,-,h⟩ := h J
  obtain ⟨a,ha,p⟩ := h z (by
    rintro y (rfl|⟨hy,-⟩)
    · exact hz'
    · exact hU hy)
  refine ⟨a,ha, fun g hg => ?_,(p x (.inl rfl)).mono le⟩
  exact (p _ (.inr ⟨le_zClosureGroup ⟨g,hg,rfl⟩,g,rfl⟩)).mono le

end OAI.NumberTheory.Langlands.GM
