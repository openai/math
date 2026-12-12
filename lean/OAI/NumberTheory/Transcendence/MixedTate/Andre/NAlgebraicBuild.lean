module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NResolve
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NAlgebraic
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NSegre
public import OAI.NumberTheory.Transcendence.Geo.Proj.RelHyperplane
public import OAI.NumberTheory.Transcendence.Geo.An.AffSpace
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-! # Algebraic classes via support and via pushes -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back

open Betti Function

open AlgebraicGeometry.SFT TopologicalSpace

variable {X Y : SP} {i : ℤ}

lemma pull_zero {A B D : SchFT qbar} (f : A ⟶ B) (g : D ⟶ B) [IsPreimmersion g.hom]
    (h : Set.range f.hom ⊆ Set.range g.hom)
    (x : cohom ℚ (B.pt qc) i) (hx : pullH ℚ (g.an qc) i x = 0) :
    pullH ℚ (f.an qc) i x = 0 := by
  have : Set.range (f.an qc) ⊆ Set.range (g.an qc) := by
    rw [g.range_an]
    rintro _ ⟨p,rfl⟩
    exact h ⟨_,rfl⟩
  obtain ⟨l,e⟩ := Set.range_subset_range_iff_exists_comp.mp this
  have c : Continuous l := by rw [(g.isEmbedding_an qc).continuous_iff, ← e]; fun_prop
  have eq : f.an qc = (g.an qc).comp ⟨l,c⟩ := DFunLike.coe_injective e
  rw [eq, pullH_comp_apply, hx, map_zero]

lemma image_codim (f : X.alg ⟶ Y.alg) (a : ℕ) (ha : Y.dim = X.dim + a) :
    ∃ Z, Y.alg.CodimGE a Z ∧ Set.range f.hom = (Z : Set Y.alg.X) := by
  have := proper f
  refine ⟨⟨_, f.hom.isClosedMap.isClosed_range⟩, ?_, rfl⟩
  rintro _ ⟨p,rfl⟩
  apply (ENat.add_le_add_iff_left (ENat.natCast_ne_top X.dim)).mp
  rw [← Nat.cast_add, ← ha, ← Y.rdim (f.hom p), Y.alg.π.rdim_eq]
  gcongr
  refine (Y.alg.π.height_apply_le f.hom p).trans ?_
  rw [← X.rdim p, X.alg.π.rdim_eq]
  exact le_self_add

open PSpace

lemma hyper_support {L : X.H ℚ 2} (h : Hyper L) :
    ∃ Z, X.alg.CodimGE 1 Z ∧ Supported Z L := by
  obtain ⟨ι,_,_,f,h,rfl⟩ := h
  have := X.alg.π.isIntegral_of_smooth
  obtain ⟨i,hi⟩ := exists_mem_relChart (Sp qbar) (ι := ι) (f.hom (genericPoint X.alg.X))
  let Z := (f.hom ⁻¹ᵁ relChartOpen _ i).compl
  refine ⟨Z, ?_, ?_⟩
  · intro p hp
    have lt : p < genericPoint X.alg.X := by
      apply lt_of_le_not_ge
      · exact genericPoint_specializes p
      intro hm
      have : p ⤳ genericPoint X.alg.X := hm
      exact this.mem_closed Z.isClosed hp hi
    exact le_trans (by simp) (Order.coheight_add_one_le lt)
  · rw [Supported, pb, ← pullH_comp_apply, ← SFT.comp_an]
    refine pull_zero _ (relChartIncl (Sp qbar) i) ?_ _ ?_
    · rw [range_relChartIncl]
      rintro _ ⟨p,rfl⟩
      exact not_not.mp p.property
    · have := contractibleSpace_affSpace {j : ι // j ≠ i} qc
      exact (cohom_subsingleton_contractible (by decide)).allEq ..

variable [Analytic.Connectivity] [AnRegular] [Poincare] [Kit] [CycleBettiBase]

lemma pushes_le (X : SP) (i : ℤ) : Submodule.span ℚ (Pushes X i) ≤ X.algebraic i := by
  rw [Submodule.span_le]
  rintro x ⟨Y,f,h⟩
  change x ∈ X.algebraic i
  by_cases hi : i < 0
  · rw [(low _ _ _ hi).allEq x 0]
    exact Submodule.zero_mem _
  obtain ⟨e,r,rfl⟩ := exists_of_push h
  obtain ⟨a,ha⟩ : ∃ a : ℕ, X.dim = Y.dim + a := ⟨X.dim - Y.dim, by omega⟩
  obtain rfl : i = 2*a := by omega
  obtain ⟨Z,hz,range⟩ := image_codim f a ha
  apply Submodule.smul_mem
  refine (alg_support _).mpr ⟨Z,hz,
    (supported_iff _ (range_redImm ..) (j := 2*Y.dim) (by omega) _).mpr (fun y hy => ?_)⟩
  rw [pf_pair, pb, pull_zero f _ (by rw [range, range_redImm]) _ hy, map_zero]

variable [Resolution]

lemma le_pushes (X : SP) (i : ℤ) : X.algebraic i ≤ Submodule.span ℚ (Pushes X i) := by
  rw [algebraic, Submodule.span_le]
  rintro _ ⟨c⟩
  obtain ⟨v,hv⟩ := (exact_πH_pullH ℚ _ _ _).mp (supported_cycle c)
  rw [← hv]
  refine Submodule.span_le.mpr ?_ (prime_span c.codimGE v)
  intro x hx
  obtain ⟨Y,f,e,r,rfl⟩ := prime_push hx
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Y,f,pf_isPush ..⟩)

theorem AlgKit.assemblyStep : AlgKit where
  classes := inferInstance
  support _ _ := alg_support
  pushes X i := le_antisymm (le_pushes X i) (pushes_le X i)
  hyper h := (alg_support (a := 1) _).mpr (hyper_support h)

end OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back
