module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Lowest
public import OAI.NumberTheory.Transcendence.Geo.Deligne.LowestWeight
public import OAI.NumberTheory.Transcendence.Geo.Deligne.OpenImage
import OAI.NumberTheory.Transcendence.Geo.Resolution.Dimension
import OAI.NumberTheory.Transcendence.Geo.Deligne.Density
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
import OAI.NumberTheory.Transcendence.Geo.Betti.CellCoprod
import OAI.NumberTheory.Transcendence.Geo.An.Set
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim

/-! # Lowest weight proof -/

open CategoryTheory Function AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Cell Betti Geo

attribute [local implicit_reducible] CategoryStruct.comp

variable {K : Type} [Field K] (s : K →+* ℂ)
    (k : Type) [Field k] [CharZero k] (i : ℤ)

section

variable [Mixed] [Poincare] [AnRegular] [Resolution]
variable (conn : ∀ B : SNC K, TopSite.ConnectedPreimageBasis (B.j.an (Sp.pt s)))
include conn

private lemma lowest_projective {d : ℕ} {X U : SchFT K} [Smooth X.π] [IsProjective X.π]
    (dx : ∀ x, X.π.rdim x = d) (j : U ⟶ X) [IsOpenImmersion j.hom] :
    (single U).W s k i i ≤ LinearMap.range (pullB (Sp.pt s) k i (singleMap j)) := by
  have : CharZero K := s.charZero
  have := IsProjective.isQuasiProjective X.π
  have := IsProjective.isProper X.π
  obtain ⟨M,p,h⟩ := Resolution.resolve j.hom X.π inferInstance
  have := h.projective_comp inferInstance
  let B := M.snPair (U := U) j.over

  have := IsProjective.isProper B.bar.π
  let f : B.bar ⟶ X := ⟨p,h.over⟩
  have db (x) : B.bar.π.rdim x = d := M.rdim_eq (fun u => by
    rw [Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, zero_add, dx]) x
  intro x hx
  obtain ⟨y, rfl⟩ := (sn_W_min_of_connected s B (conn B) k i).le hx
  obtain ⟨z,hz⟩ := range_pullH_an_le_of_modification (R := k)
    (Sp.pt s) B.j j db dx f (SFT.Hom.ext h.comm) h.preimage.le
    (LinearMap.mem_range_self _ (singleB _ k i _ y))
  obtain ⟨z,rfl⟩ := (singleB _ k i X).surjective z
  refine ⟨z, (singleB (Sp.pt s) k i U).injective ?_⟩
  exact (singleB_pullB ..).trans (hz.trans (singleB_pullB ..).symm)


private lemma lowest_pure {d : ℕ} {X U : SchFT K} [Smooth X.π] [IsQuasiProjective X.π]
    (dx : ∀ x, X.π.rdim x = d) (j : U ⟶ X) [IsOpenImmersion j.hom] :
    (single U).W s k i i ≤ LinearMap.range (pullB (Sp.pt s) k i (singleMap j)) := by
  have : CharZero K := s.charZero
  obtain ⟨M,_⟩ := Resolution.compactify X.π inferInstance
  let B := M.snPair (U := X) rfl
  have dq (x) : B.bar.π.rdim x = d := M.rdim_eq dx x
  let p : X ⟶ B.bar := B.j
  have : IsOpenImmersion p.hom := B.openImm
  have : IsOpenImmersion (j ≫ p).hom := by rw [SFT.comp_hom]; infer_instance
  intro x hx
  obtain ⟨y,rfl⟩ := lowest_projective s k i conn dq (j ≫ p) hx
  rw [singleMap_comp]
  exact ⟨_, (pullS_comp_apply _ _ _ _ _ y).symm⟩

end

-- Disjoint-piece argument as in Betti.exists_pure_pieces, also for intersections.
omit [CharZero k] in
private lemma pieces (X : SchFT K) (g : X.X → ℕ) (V : ℕ → X.X.Opens)
    (hv : ∀ d x, x ∈ V d ↔ g x = d) :
    Bijective (fun x d => pullB (Sp.pt s) k i (singleMap (X.openImm (V d))) x) := by
  let f (d) := X.openImm (V d)
  have e (d) (x : X.pt (Sp.pt s)) :
      x ∈ Set.range ((f d).an (Sp.pt s)) ↔ g x.val.support = d := by
    rw [(f d).range_an, show (f d).hom = (V d).ι from rfl, Scheme.Opens.range_ι, SFT.mem_anSet]
    exact hv ..
  refine bijective_pullS_single_of_sigma k (SFT.anFunctor (Sp.pt s)) f ?_ i
  change IsHomeomorph (fun z : (Σ d, (X.openSub (V d)).pt (Sp.pt s)) => (f z.1).an (Sp.pt s) z.2)
  refine ⟨continuous_sigma_iff.mpr fun d => ((f d).an _).continuous,
    isOpenMap_sigma.mpr fun d => ((f d).isOpenEmbedding_an _).isOpenMap, ?_, ?_⟩
  · rintro ⟨d,a⟩ ⟨d',b⟩ h
    obtain rfl : d = d' := ((e d _).mp ⟨a,h⟩).symm.trans ((e d' _).mp ⟨b,rfl⟩)
    exact congrArg _ (((f d).isOpenEmbedding_an _).injective h)
  · intro x
    obtain ⟨a,ha⟩ := (e _ x).mpr rfl
    exact ⟨⟨_,a⟩,ha⟩


variable [Mixed] [Poincare] [AnRegular] [Resolution]

private lemma lowest_qp (conn : ∀ B : SNC K, TopSite.ConnectedPreimageBasis (B.j.an (Sp.pt s)))
    {X U : SchFT K} [Smooth X.π] [IsQuasiProjective X.π]
    (j : U ⟶ X) [IsOpenImmersion j.hom] :
    (single U).W s k i i ≤ LinearMap.range (pullB (Sp.pt s) k i (singleMap j)) := by
  intro x hx
  let V (d : ℕ) : X.X.Opens := ⟨_, X.π.isLocallyConstant_rdim.isOpen_fiber d⟩
  let f d := X.openImm (V d)
  let g d := U.openImm (j.hom ⁻¹ᵁ V d)
  let r d := j.openSub _ (V d) le_rfl
  have lifts (d) :
      pullB (Sp.pt s) k i (singleMap (g d)) x ∈
        LinearMap.range (pullB (Sp.pt s) k i (singleMap (r d))) := by
    have : Smooth (X.openSub (V d)).π := by rw [← (f d).over]; infer_instance
    have : IsQuasiProjective (X.openSub (V d)).π := by
      rw [← (f d).over]
      exact IsQuasiProjective.comp_isImmersion ..
    have : IsOpenImmersion (r d).hom :=
      MorphismProperty.of_isPullback (j.isPullback_openSub (V d)).flip inferInstance
    apply lowest_pure s k i conn (d := d) _ (r d) (pullB_mem_W _ hx)
    intro y
    rw [← (f d).over, Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, zero_add]
    exact y.property

  choose z hz using fun d => (LinearMap.mem_range).mp (lifts d)
  obtain ⟨y, rfl⟩ := (pieces s k i X X.π.rdim V (fun _ _ => Iff.rfl)).surjective z
  refine ⟨y, (pieces s k i U (X.π.rdim ∘ j.hom)
    (fun d => j.hom ⁻¹ᵁ V d) (fun _ _ => Iff.rfl)).injective (funext fun d => ?_)⟩
  refine Eq.trans ?_ (hz d)
  unfold pullB
  rw [← pullS_comp_apply, ← pullS_comp_apply, ← singleMap_comp, ← singleMap_comp,
    show r d ≫ f d = g d ≫ j from j.openSub_imm ..]


public theorem Geo.Lowest.of_connected
    (conn : ∀ {K : Type} [Field K] (s : K →+* ℂ) (B : SNC K),
      TopSite.ConnectedPreimageBasis (B.j.an (Sp.pt s))) :
    Lowest where
  sn s B := sn_W_min_of_connected s B (conn s B)
  qp s _ _ _ _ j _ k _ _ i := lowest_qp s k i (conn s) j

end OAI.NumberTheory.Transcendence
