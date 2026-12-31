module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Root
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Patch
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.MeadowRoot
import OAI.NumberTheory.Langlands.AG.ImageCover
import OAI.NumberTheory.Langlands.AG.IntegralChart
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Building the root model
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open Langlands

open _root_.CategoryTheory Langlands.AG Space

open Function Wall

@[expose] public def scalar {k : Type} [Field k] {A : CommAlgCat.{0} k}
    (t : A) : (QC.unit (Spec A)).Sec :=
  ⟨fun (y : A ⟶ _) => y t, by rintro _ _ _ _ _ rfl; rfl⟩

public lemma scalar_zero {k : Type} [Field k] {A : CommAlgCat.{0} k}
    (t : A) (x : (Spec A).Pt) :
    x ∈ (scalar t).zeroSet ↔ t ∈ (ptSpec A x).asIdeal := by
  induction x using Pt.inductionField with | point K y =>
  rw [QC.Sec.zeroSet_field, ptSpec_point]
  rfl

public lemma away_range {k : Type} [Field k] {A : CommAlgCat.{0} k}
    (t : A) (x : (Spec A).Pt) :
    x ∈ Set.range (ptMap (Spec.map (toAway t))) ↔ t ∉ (ptSpec A x).asIdeal := by
  rw [range_ptMap_Spec_map, range_primeMap_toAway]
  rfl

variable {G : Ground} {σ ρ : Type} [Finite σ] [Finite ρ] {D : Raw G σ ρ}

public theorem model [ChartedAPI G.k] [FiniteRoot G.k] (H : Geometry D) :
    ∃ M : Root D, Nonempty (M.FieldView H) := by
  have open_range : Set.range (ptMap (Spec.map (toAway D.t))) = Set.range (ptMap H.j) := by
    rw [H.complement]
    change _ = (scalar D.t).zeroSetᶜ
    ext
    rw [away_range, Set.mem_compl_iff, scalar_zero]
  obtain ⟨u, hu⟩ := H.opened.exists_isPullback (f := 𝟙 _) (openImm_toAway D.t)
    (by rw [open_range]; ext; simp)
  have un : u ≫ Spec.map (toAway D.t) = H.j := by rw [← hu.w, Category.comp_id]
  have := hu.isIso_snd_of_isIso
  have := reduced_spec_iff.mp H.perfect.charted.reduced
  have dense : Injective (toAway D.t).hom :=
    inj_dense (by rw [DenseRange, open_range]; exact H.dense)
  obtain ⟨L, ⟨e⟩⟩ := G.meadow_affine (I σ ρ)
  have := (isPerfect_spec ..).mp ((OpenImm.of_isIso e.hom).isPerfect G.p)
  obtain ⟨a, ha⟩ : ∃ a,
      Spec.map a = e.hom ≫ G.meadowFlat _ ≫ inv (plane _ _) :=
    ⟨_, ext_spec rfl⟩
  obtain ⟨c, hc⟩ : ∃ c,
      Spec.map c = inv u ≫ H.chart ≫ e.inv := ⟨_, ext_spec rfl⟩
  have fa : PerfectEquiv G.p (Spec.map a) := by
    rw [ha, Ground.meadowFlat]
    exact (PerfectEquiv.of_isIso _ _).comp
      (((PerfectEquiv.of_isIso _ _).comp (.proj _ _)).comp (.of_isIso _ _))
  have fc : Etale (Spec.map c) := by
    rw [hc]
    exact (OpenImm.of_isIso _).etale.comp (H.etale.comp (OpenImm.of_isIso _).etale)
  have raw : Spec.map (poly (join D.t D.w D.z)) ≫ plane _ _ = D.raw := by
    apply ext_spec
    exact Prod.ext rfl (funext (poly_var _))
  have val : u ≫ Spec.map c = H.chart ≫ e.inv := by rw [hc, IsIso.hom_inv_id_assoc]
  have diag : a ≫ c = poly (join D.t D.w D.z) ≫ toAway D.t := by
    suffices eq : Spec.map (a ≫ c) = Spec.map (poly (join D.t D.w D.z) ≫ toAway D.t) from
      congrArg (·.app (𝟙 _)) eq
    rw [Spec.map_comp, Spec.map_comp, ← cancel_epi u, ← Category.assoc, val,
      ← Category.assoc u, un, ha, Category.assoc, Iso.inv_hom_id_assoc,
      ← Category.assoc, H.coords, ← raw]
    simp
  obtain ⟨M, b, l, eq, et, pb, sq⟩ := root_algebra D H.perfect dense a c fa fc diag
  have pow :
      (e.inv ≫ Spec.map b) ≫
        Spec.map (poly (fun i => var i ^ M.q)) ≫ plane G.k _ = G.meadowFlat _ := by
    rw [Category.assoc, ← Category.assoc (Spec.map b), ← Spec.map_comp, eq, ha]
    simp
  have d : Injective (toAway M.s).hom := by
    have inj : Injective (M.send ≫ toAway D.t).hom := dense.comp M.rooted.inj
    rw [← sq] at inj
    exact fun x y h => inj (congrArg l.hom h)
  refine ⟨M, ⟨⟨_, pow, u ≫ Spec.map l, ?_,
    pb.spec.of_iso' (asIso u) e.symm (.refl _) (.refl _) val rfl rfl rfl, et, d⟩⟩⟩
  have := (openImm_toAway M.s).mono
  refine H.opened.isPullback_of_range ?_ ?_
  · rw [Category.assoc, ← Spec.map_comp, sq, Spec.map_comp, ← Category.assoc, un]
  · intro x hx
    rw [Set.mem_preimage, away_range, ptSpec_ptMap] at hx
    rw [← open_range, away_range, ← M.pow_s]
    rwa [(ptSpec _ x).isPrime.pow_mem_iff_mem _ M.pos]

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
