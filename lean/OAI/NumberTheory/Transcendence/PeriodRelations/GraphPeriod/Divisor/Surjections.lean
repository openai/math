module

public import OAI.NumberTheory.Transcendence.Geo.Proj.CommonAffine
public import OAI.NumberTheory.Transcendence.Geo.QC.Affine
public import OAI.NumberTheory.Transcendence.Geo.QC.Cohom
import OAI.NumberTheory.Transcendence.Geo.QC.Finite
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension

/-!
# Generically invertible maps induce surjections in top cohomology

For quasi-projective schemes (our eventual application is to two line
bundles on a smooth projective scheme). The input is an affine cover of
minimal size, with first member in the good locus.
-/

open AlgebraicGeometry Function TopologicalSpace

namespace OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.Divisor

variable {X : Scheme.{0}}

private theorem cover_compl [NoetherianSpace X] (ha : X.CommonAffine)
    (n : ℕ) (U : X.Opens) (h : ∀ x : X, x ∉ U → Order.height x < n) :
    ∃ V : Fin n → X.Opens, (∀ j, IsAffineOpen (V j)) ∧ U ⊔ ⨆ j, V j = (⊤ : X.Opens) := by
  induction n generalizing U with
  | zero =>
    refine ⟨Fin.elim0, fun j => Fin.elim0 j, top_unique fun x _ => Or.inl ?_⟩
    by_contra hx
    simpa using h x hx
  | succ n ih =>
    obtain ⟨T, hf, hc, hi, hcov⟩ :=
      NoetherianSpace.exists_finite_set_isClosed_irreducible U.isOpen.isClosed_compl

    have := hf.fintype
    obtain ⟨W, hw, hm⟩ := ha
      (Set.finite_range fun t : T => (hi _ t.property).genericPoint).toFinset
    have drop (x : X) (hx : x ∉ U ⊔ W) : Order.height x < n := by
      obtain ⟨t, ht, hx'⟩ := Set.mem_sUnion.mp (hcov ▸ show x ∈ (U : Set X)ᶜ from
        fun h => hx (Or.inl h))
      let y := (hi _ ht).genericPoint
      have hy := (hi _ ht).isGenericPoint_genericPoint (hc _ ht)
      have hxy : x < y := by
        have hyW : y ∈ W := hm (Set.Finite.mem_toFinset _ |>.mpr ⟨⟨t,ht⟩, rfl⟩)
        refine lt_iff_le_not_ge.mpr ⟨hy.specializes hx', fun h => ?_⟩
        exact hx (.inr (Specializes.mem_open h W.isOpen hyW))
      have hyU : y ∈ (U : Set X)ᶜ := hcov ▸ Set.mem_sUnion.mpr ⟨t,ht,hy.mem⟩
      refine (ENat.add_lt_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp ?_
      simpa using (Order.height_add_one_le hxy).trans_lt (h y hyU)
    obtain ⟨V, hv, he⟩ := ih _ drop
    refine ⟨Fin.cons W V, Fin.cases hw (by simpa using hv), top_unique ?_⟩
    refine he.ge.trans ?_
    rw [sup_assoc]
    refine sup_le_sup_left (sup_le ?_ (iSup_le fun j => ?_)) _
    · exact le_iSup_of_le 0 le_rfl
    · exact le_iSup_of_le j.succ (by simp)

private theorem surjective_sup {X : Type} [TopologicalSpace X]
    {M N : CxSh (TopSite X)} (u : M.Hom N)
    (U V : Opens X) (h : U ⊔ V = ⊤) (i : ℤ)
    (hl : Subsingleton ((N.openCx U).H i))
    (hr : Subsingleton ((N.openCx V).H i))
    (hm : Surjective ((u.onCochains ((TopSite X).yon (U ⊓ V))).H (i-1))) :
    Surjective (u.rg.H i) := by
  let v (W : Opens X) := u.onCochains ((TopSite X).yon W)
  have tm : Surjective ((v ⊤).H i) := by
    rw [← h]
    intro x
    obtain ⟨y, rfl⟩ := ((N.cart_sup U V).left_exact (sub_add_cancel i 1) x).mp
      ⟨Subsingleton.elim .., Subsingleton.elim ..⟩
    obtain ⟨z, rfl⟩ := hm y
    exact ⟨_, ((M.cart_sup U V).naturality (N.cart_sup U V)
      (v _) (v _) (v _) (v _) rfl rfl rfl rfl _ z).symm⟩
  intro x
  obtain ⟨y, hy⟩ := tm ((N.topRes ⊤).H i x)
  obtain ⟨z, rfl⟩ := (M.topRes_qiso i).surjective y
  refine ⟨z, (N.topRes_qiso i).injective ?_⟩
  rw [← hy]
  simp only [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H]
  rfl

variable [NoetherianSpace X] [X.IsSeparated] [IrreducibleSpace X]

public theorem surjective_top (ha : X.CommonAffine) {n : ℕ} (hn : 0 < n)
    (hd : topologicalKrullDim X ≤ n)
    {M N : ModSh X.𝒪} (hM : M.FTAt (genericPoint X)) (hN : N.FP)
    (u : M.Hom N) (hu : Bijective (u (genericPoint X))) :
    Surjective (u.H n) := by
  obtain ⟨S, hs, ho, hg⟩ := mem_nhds_iff.mp ((hN _).eventually_bijective hM
    (u.homRegAt _) hu)
  obtain ⟨U, hu, hg, hus⟩ := exists_isAffineOpen_mem_and_subset
    (X := X) (U := ⟨S, ho⟩) hg
  have low (x : X) (hx : x ∉ U) : Order.height x < n := by
    have hxg : x < genericPoint X := lt_iff_le_not_ge.mpr
      ⟨genericPoint_specializes x, fun h => hx (Specializes.mem_open h U.isOpen hg)⟩
    have hd' : Order.height (genericPoint X) ≤ n :=
      WithBot.coe_le_coe.mp <| (Scheme.height_le_dim _).trans (by simpa using hd)
    exact (Order.height_strictMono hxg ((Order.height_mono hxg.le).trans hd'
      |>.trans_lt (by simp))).trans_le hd'
  obtain ⟨V, hv, hc⟩ := cover_compl ha n U low
  refine surjective_sup (u.ab.single 0) U _ hc n (hN.qc.acyclicOn hu _ (by omega)) ?_ ?_
  · rw [← Finset.sup_univ_eq_iSup]
    refine (N.ab.single 0).vanishes_finset_sup V 0 ?_ Finset.univ n (by simp)
    intro t ht
    apply hN.qc.acyclicOn
    rw [← Finset.inf'_eq_inf ht]
    exact Finset.inf'_induction ht V (fun _ ha _ hb => ha.inf hb) (fun _ _ => hv _)
  · exact (u.bijective_HOn ((TopSite X).yon (U ⊓ ⨆ j, V j))
      (fun _ hx => hs (hus hx.down.1)) _).surjective

end OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.Divisor
