module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NSupportPD
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
public import OAI.NumberTheory.Transcendence.Geo.Point.ClosedRep
public import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-! # A class supported on a prime locus arises via push from a resolution -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back

open Betti Function

open TopologicalSpace AlgebraicGeometry.SFT

variable {X : SP} {Z U E : SchFT qbar} {a : ℕ}

section resolve
variable [Resolution]

lemma resolution [IsProjective Z.π] [ConnectedSpace U.X] [Smooth U.π]
    (u : U ⟶ Z) [IsOpenImmersion u.hom] :
    ∃ (Y : SP) (f : Y.alg ⟶ Z) (v : U ⟶ Y.alg),
      IsOpenImmersion v.hom ∧ v ≫ f = u ∧
      f.hom ⁻¹' Set.range u.hom = Set.range v.hom := by
  have := IsProjective.isQuasiProjective Z.π
  obtain ⟨M,p,h⟩ := Resolution.resolve u.hom Z.π (by rw [u.over]; infer_instance)
  have := h.projective_comp inferInstance
  have : ConnectedSpace M.Y := by
    rw [connectedSpace_iff_univ, ← M.dense.closure_range]
    exact (isConnected_range M.j.continuous).closure
  have := IsProjective.isProper M.π
  have : IsSFT M.π := {}
  let Y : SP := { alg := SFT.mk _ M.π }
  exact ⟨Y, ⟨p,h.over⟩, ⟨M.j,M.over.trans u.over⟩, M.openImm, Hom.ext h.comm, h.preimage⟩

end resolve

open Limits

lemma resolution_detect [AnRegular] [Poincare] [Analytic.Connectivity]
    [IsProjective Z.π] [ConnectedSpace U.X] [Smooth U.π]
    {Y : SP} (f : Y.alg ⟶ Z)
    {u : U ⟶ Z} (v : U ⟶ Y.alg) [IsOpenImmersion v.hom]
    (sq : v ≫ f = u)
    (r : f.hom ⁻¹' Set.range u.hom = Set.range v.hom)
    (c : E ⟶ Z) (h : TruePair c u)
    (y : cohom ℚ (Z.pt qc) (2 * Y.dim))
    (hc : pullH ℚ (c.an qc) _ y = 0) (hf : pullH ℚ (f.an qc) _ y = 0) :
    y = 0 := by
  have := h.closed
  have := paths U
  have pb := IsPullback.of_hasPullback f c
  refine top_detect ?_ ⟨h, IsProjective.isProper _, inferInstance, dim_open v⟩
    f _ pb.w sq y hc hf
  refine ⟨MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (isPullback_hom pb).flip inferInstance, inferInstance, ?_⟩
  rw [range_hom_of_isPullback pb, ← r, h.range]
  rfl

section patch

variable {C : Closeds X.alg.X}

lemma clean_patch [ProbeDetect] {p : X.alg.X} (hp : p ∈ C) (ha : Order.coheight p = a)
    (hz : X.alg.CodimGE a C) :
    ∃ (U : SchFT qbar) (u : U ⟶ X.alg.redSub C), IsOpenImmersion u.hom ∧
      ConnectedSpace U.X ∧ Smooth U.π ∧
      p ∈ Set.range (u ≫ X.alg.redImm C).hom ∧
      ∀ y, X.dim = U.π.rdim y + a := by
  obtain ⟨t, rfl⟩ := ProbeDetect.covers hz hp ha
  have := t.isOpen
  obtain ⟨y,e,hy⟩ := red_generic t.generic
  have : IrreducibleSpace _ := (irreducibleSpace_def _).mpr hy.isIrreducible
  obtain ⟨u,sq⟩ := t.u.red_sq (Z := C) rfl
  refine ⟨_, u, MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (isPullback_hom sq) t.isOpen, inferInstance, t.thom.smooth_closed, ⟨y,?_⟩, ?_⟩
  · rw [← sq.w, SFT.comp_hom, Scheme.Hom.comp_apply, e]
  · intro y
    simpa only [dim_open t.u] using t.thom.codim y

end patch

lemma boundary_codim {p : X.alg.X} (ha : Order.coheight p = a)
    (b : Z ⟶ X.alg) [IsClosedImmersion b.hom]
    (gen : IsGenericPoint p (Set.range b.hom))
    {u : U ⟶ Z} {c : E ⟶ Z} (h : TruePair c u)
    (mem : p ∈ Set.range (u ≫ b).hom) :
    ∃ W, X.alg.CodimGE (a+1) W ∧ Set.range (c ≫ b).hom = (W : Set X.alg.X) := by
  have := h.closed
  rw [SFT.comp_hom] at mem ⊢
  obtain ⟨y, rfl⟩ := mem
  rw [Scheme.Hom.comp_apply] at ha gen
  refine ⟨⟨_, (c.hom ≫ b.hom).isClosedMap.isClosed_range⟩, ?_, rfl⟩
  rintro _ ⟨x,rfl⟩
  rw [Scheme.Hom.comp_apply, Nat.cast_add, Nat.cast_one, ← ha]
  have spec := gen.specializes (y := b.hom (c.hom x)) ⟨_,rfl⟩
  refine Order.coheight_add_one_le ?_
  refine lt_of_le_not_ge ?_ (fun ge => ?_)
  · exact spec
  have eq := (spec.antisymm ge).symm
  have : u.hom y ∈ (Set.range c.hom)ᶜ := by rw [← h.range]; exact ⟨_,rfl⟩
  exact this ⟨x,b.hom.isClosedEmbedding.injective eq.eq⟩

variable [AnRegular] [Poincare] [Analytic.Connectivity] [Kit] [Resolution] [ProbeDetect]

lemma detects_prime {C : Closeds X.alg.X} {p : X.alg.X}
    (ha : Order.coheight p = a) (gen : IsGenericPoint p C) :
    ∃ (Y : SP) (g : Y.alg ⟶ X.alg), X.dim = Y.dim + a ∧
      ∀ y : X.H ℚ (2 * Y.dim),
        pb g y = 0 → pullH ℚ ((X.alg.redImm C).an qc) _ y = 0 := by
  let b := X.alg.redImm C
  have : IsProjective (X.alg.redSub C).π := by
    rw [← b.over]
    exact IsProjective.comp_isClosedImmersion ..
  obtain ⟨U,u,hu,conn,smooth,mem,dim⟩ :=
    clean_patch gen.mem ha (fun _ hx => ha.ge.trans <| Order.coheight_anti (gen.specializes hx))
  obtain ⟨Y,f,v,hv,sq,r⟩ := resolution u
  have hd := dim (Classical.ofNonempty)
  rw [dim_open v] at hd
  refine ⟨Y, f ≫ b, hd, fun y hy => ?_⟩
  let c := (X.alg.redSub C).redImm u.hom.opensRange.compl
  have tc : TruePair c u := u.truePair_vanishingIdeal
  refine resolution_detect f v sq r c tc _ ?_ (by simpa [pb, pullH_comp_apply] using hy)
  obtain ⟨W,hz,rw⟩ := boundary_codim ha b (by rwa [range_redImm]) tc mem
  have : IsClosedImmersion (c ≫ b).hom := by rw [SFT.comp_hom]; infer_instance
  rw [← pullH_comp_apply, ← SFT.comp_an]
  exact restrict_high _ rw _ hz (by omega) y

lemma prime_push {x : X.H ℚ (2 * a)} (hx : x ∈ PrimeClasses X a) :
    ∃ (Y : SP) (f : Y.alg ⟶ X.alg) (e : 0 - 2 * (Y.dim : ℤ) = 2*a - 2 * X.dim)
      (r : ℚ), x = r • pf f e (one Y) := by
  obtain ⟨p,ha,he⟩ := hx
  let C := (Cycles.prime p ha).support
  have sx : Supported C x := he.symm ▸ supported_cycle _
  have gen : IsGenericPoint p C := by dsimp [C]; rw [Cycles.support_prime]; rfl
  obtain ⟨Y,f,d,hf⟩ := detects_prime ha gen
  have h : 2 * a + 2 * (Y.dim : ℤ) = 2 * X.dim := by omega
  have : pair X h x ∈ LinearMap.range (pb f).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun y hy => (supported_iff _ (range_redImm X.alg C) h x).mp sx y (hf y hy)
  obtain ⟨ℓ,hl⟩ := this
  obtain ⟨t,rfl⟩ := (pd Y (zero_add _)).surjective ℓ
  obtain ⟨r,rfl⟩ := h0 t
  refine ⟨Y,f,by omega,r,pair_ext h (fun y => ?_)⟩
  rw [← map_smul, pf_pair, ← hl]
  rfl

end OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back
