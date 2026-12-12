module
import OAI.NumberTheory.Transcendence.MixedTate.Nori.JacTransport

import Mathlib.Analysis.Convex.Contractible

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoPL
public import OAI.NumberTheory.Transcendence.Geo.An.Set
public import OAI.NumberTheory.Transcendence.Geo.An.Separated

/-! # PL packet of a tame family -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.TameFamily

open Set Function Topology Betti

variable {F : Farm} (G : TameFamily F) {U : F.X.X.Opens}

abbrev total := G.S.pt ratCx
abbrev part (U : F.X.X.Opens) := (G.overOpen U).pt ratCx
abbrev locus (U : F.X.X.Opens) : Set G.total :=
  copen (G.p.hom ⁻¹ᵁ U)

/-- The vanishing packet marked over the auxiliary open. -/
def packet : VanPacket G.total G.P where
  f := G.f
  good := G.good
  marked := G.locus F.W
  proper := G.proper
  sep := by infer_instance
  sep_base := by infer_instance
  move := G.move_good

abbrev Y (a : G.good) : Set G.total := G.packet.Y a

abbrev locIn (U : F.X.X.Opens) : C(G.part U,G.total) := (G.inc U).an ratCx
abbrev locOut (U : F.X.X.Opens) : C(G.part U,(F.X.openSub U).pt ratCx) :=
  (G.pOpen U).an ratCx

lemma embedding_locIn (U : F.X.X.Opens) : IsOpenEmbedding (G.locIn U) :=
  (G.inc U).isOpenEmbedding_an ratCx

lemma open_locus (U : F.X.X.Opens) : IsOpen (G.locus U) :=
  (G.embedding_locIn U).isOpen_range

lemma mem_locus (U : F.X.X.Opens) (x : G.total) :
    x ∈ G.locus U ↔ G.p.hom x.1.support ∈ U := by
  change x ∈ range ((G.inc U).an ratCx) ↔ _
  rw [SFT.Hom.range_an,SFT.mem_anSet,inc,SFT.openImm_hom,Scheme.Opens.range_ι]
  rfl

variable (R : Type) [Ring R]

lemma locOut_bijective (h : U ≤ F.U) (n : ℤ) :
    Bijective (pullH R (G.locOut U) n) :=
  pullH_bijective_triv R _ ((G.trivial' h).homeomorph _) (fun _ => rfl) n

abbrev partLocus (U : F.X.X.Opens) : G.part U ≃ₜ G.locus U :=
  (G.embedding_locIn U).isEmbedding.toHomeomorph

private lemma pencil_locus (h : U ≤ F.U) (n : ℤ) :
    Bijective (pullH R (subMap (G.packet.fst G.s) (mapsTo_preimage _ (G.locus U))) n) := by
  let p : C(G.locus U,(F.X.openSub U).pt ratCx) :=
    ⟨fun x => G.locOut U ((G.partLocus U).symm x), by fun_prop⟩
  let f : C(G.locus U,G.P) := G.f.comp (subVal _)
  have hp : IsHomeomorph (fun x => (p x,(f x).1)) := by
    convert (G.trivial' h).comp (G.partLocus U).symm.isHomeomorph using 1
    exact funext fun x => Prod.ext rfl
      (congrArg (fun z : G.locus U => (f z).1) ((G.partLocus U).apply_symm_apply x).symm)
  let e : (G.packet.fst G.s ⁻¹' G.locus U) ≃ₜ Pencil.PB f G.s := {
    toFun x := ⟨(⟨x.1.1.1,x.2⟩,x.1.1.2),x.1.2⟩
    invFun x := ⟨⟨(x.1.1.1,x.1.2),x.2⟩,x.1.1.2⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  apply (Bijective.of_comp_iff _
    (pullH_bijective_triv R p (hp.homeomorph _) (fun _ => rfl) n)).mp
  rw [← LinearMap.coe_comp, ← pullH_comp]
  apply pullH_bijective
  clear_value p
  have hpb := Pencil.homeo_PB (p := p) f.continuous hp G.s
  have hb := hpb.comp e.isHomeomorph
  exact hb

/-! ### PL -/

lemma support_specialize (a : G.P) (n : ℤ) :
    Bijective (Support.res ℚ (G.f ⁻¹' {a}) (G.locus F.U) n) :=
  CanMove.bijective_res ℚ G.f G.proper (.space a) (G.open_locus _) G.move_boundary n

lemma pencil_support (n : ℤ) :
    Bijective (subPull ℚ (G.packet.fst G.s) (mapsTo_preimage _ (G.locus F.U)) n) := by
  let k := G.packet.fst G.s
  let g := G.packet.pr G.s
  have bij := CanMove.bijective_res ℚ g (G.packet.pr_proper G.s) (.space 0)
    ((G.open_locus F.U).preimage k.continuous)
    (fun x hx => (G.move_boundary (k x) hx).pullback_subtype (Pencil.line G.s).continuous) n
  apply (Bijective.of_comp_iff' bij _).mp
  rw [Support.res,← LinearMap.coe_comp,subPull_comp]
  exact Support.bijective_of_range ℚ _ _ _
    ((G.packet.fst_embedding G.s).comp .subtypeVal)
    (G.packet.fst_range_fiber G.s 0) rfl
    (G.support_specialize _ n)

lemma connected_good : PathConnectedSpace G.good :=
  isPathConnected_iff_pathConnectedSpace.mp G.path_good

lemma sharpPencil : G.packet.SharpPencil G.s F.d G.nodes where
  toIsPencil := G.pencil
  total := (Support.bijective_pull_iff ℚ _ _ G.pencil_support).mpr
    (G.pencil_locus ℚ le_rfl)
  joined := G.connected_good

/-! ### Restriction over the goal affine -/

abbrev partY (U : F.X.X.Opens) (a : G.good) : Set (G.part U) :=
  G.locIn U ⁻¹' G.Y a

lemma bijective_restrict (a : G.good) (n : ℤ) :
    Bijective (subPull ℚ (G.locIn F.U) (mapsTo_preimage _ (G.Y a)) n) :=
  Support.bijective_of_range ℚ (G.locus F.U) _ _
    (G.embedding_locIn F.U).isEmbedding rfl rfl
    (Support.flip ℚ (G.support_specialize a.1) n)

/-- Read goal affine cohomology from total cohomology. -/
def ontoAffine (n : ℤ) : cohom R G.total n →ₗ[R] cohom R (F.A.pt ratCx) n :=
  (LinearEquiv.ofBijective _ (G.locOut_bijective R le_rfl n)).symm.toLinearMap ∘ₗ
    pullH R (G.locIn F.U) n

lemma pull_ontoAffine (n : ℤ) (x) :
    pullH R (G.locOut F.U) n (G.ontoAffine R n x) = pullH R (G.locIn F.U) n x :=
  (LinearEquiv.ofBijective _ (G.locOut_bijective R le_rfl n)).apply_symm_apply _

lemma ontoAffine_surjective (a : G.good) (n : ℤ)
    (h : Subsingleton (cohom ℚ (G.partY F.U a) n)) :
    Surjective (G.ontoAffine ℚ n ∘ₗ πH ℚ (subVal (G.Y a)) n) := by
  intro x
  obtain ⟨y,hy⟩ := (exact_πH_pullH ℚ (subVal (G.partY F.U a)) n
    (pullH ℚ (G.locOut F.U) n x)).mp (h.elim ..)
  obtain ⟨z,rfl⟩ := (G.bijective_restrict a n).2 y
  refine ⟨z, (G.locOut_bijective ℚ le_rfl n).1 ?_⟩
  erw [LinearMap.comp_apply, pull_ontoAffine, ← hy, subPull_def, πH_relPullH]

lemma low (a : G.good) {n : ℤ} (hn : n < F.r) :
    Bijective (pullH ℚ (subVal (G.Y a)) n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y,rfl⟩ := (exact_πH_pullH ℚ _ n x).mp hx
    rw [(G.sharpPencil.concentrated (n := n) (by unfold Farm.d; omega) a).elim y 0,map_zero]
  · exact fun x => (exact_pullH_δH ℚ _ rfl x).mp
      ((G.sharpPencil.concentrated (n := n+1) (by unfold Farm.d; omega) a).elim ..)

lemma connected (a : G.good) : PathConnectedSpace (G.Y a) :=
  (pathConnectedSpace_iff_bijective _ (G.low a (by have := F.lower; omega))).mpr G.path_S

end OAI.NumberTheory.Transcendence.MumfordTate.M.TameFamily
