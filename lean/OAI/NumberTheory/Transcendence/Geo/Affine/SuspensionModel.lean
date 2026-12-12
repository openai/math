module

public import OAI.NumberTheory.Transcendence.Geo.Affine.Marked
import OAI.NumberTheory.Transcendence.Geo.Blowup.Merge
import OAI.NumberTheory.Transcendence.Geo.Smooth.A1
import OAI.NumberTheory.Transcendence.Geo.Smooth.ProdOpen
import OAI.NumberTheory.Transcendence.Geo.An.SNCDense
import OAI.NumberTheory.Transcendence.Geo.PD.Smooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
import OAI.NumberTheory.Transcendence.Geo.Point.ProdKer
import OAI.NumberTheory.Transcendence.Geo.Point.ClosedRep
import OAI.NumberTheory.Transcendence.Geo.Betti.Turn
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmAn

/-! # Suspensions by blowing up the boundary

Start with X × A¹ and blow up the double stratum at zero on D.
Use the chart where the A¹ coordinate generates the exceptional.
Thus the chart contains X × Gm as a dense open. Since on D × A¹
the center pulls back to exactly the zero Cartier divisor, there
is a canonical lift of D × A¹.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine

open Scheme.IdealSheafData Set SFT

variable {K : Type} [Field K] {X Y : SchFT K}

/-- j : X × Gm → X × A¹. -/
private abbrev j (X : SchFT K) := prodMap (𝟙 X) (Gm.toA1 K)

/-- Zero on X × A¹. -/
private abbrev Z (X : SchFT K) :=
  (A1.originIdeal K).comap (snd X (A1 K)).hom

private lemma range_j (X : SchFT K) :
    range (j X).hom = ((Z X).support : Set _)ᶜ := by
  rw [range_hom_of_isPullback (isPullback_of_hom (isPullback_id_prodMap X (Gm.toA1 K))),
    A1.range_complement_originIdeal, Z, support_comap]
  rfl

private lemma cartier_Z (X : SchFT K) : (Z X).IsCartier :=
  ((A1.snc_originIdeal K).baseChange (prod_pb X (A1 K)).flip).isCartier ⟨⟩

private abbrev center (D : X.X.IdealSheafData) :=
  D.comap (fst X (A1 K)).hom ⊔ Z X

variable {D : X.X.IdealSheafData} {p : Y ⟶ X.prod (A1 K)}

private lemma lift_k (h : (center D).IsBlowupChart (Z X) p.hom) :
    ∃ k, IsPullback k (𝟙 _) p (j X) := by
  obtain ⟨k,hk⟩ := h.isPullback_off (j X).hom
    (fun z => Set.ext_iff.mp (range_j X) _ |>.mp ⟨z,rfl⟩)
  refine ⟨⟨k, ?_⟩, isPullback_of_hom hk⟩
  rw [← p.over, hk.w_assoc, Category.id_comp, (j X).over]

private lemma lift_v (h : (center D).IsBlowupChart (Z X) p.hom) :
    ∃ v, v ≫ p = prodMap (X.closedImm D) (𝟙 (A1 K)) := by
  let g := prodMap (X.closedImm D) (𝟙 (A1 K))
  have e : (center D).comap g.hom = (Z X).comap g.hom := by
    have t : D.comap (X.closedImm D).hom = ⊥ := by
      rw [comap_eq_bot_iff, ker_closedImm]
    unfold g
    rw [center, comap_sup, ← comap_comp, prodMap_fst_hom, comap_comp, t, comap_bot, bot_sup_eq]
  have c : ((Z X).comap g.hom).IsCartier := by
    unfold g
    rw [Z, ← comap_comp, prodMap_snd_hom, id_hom, Category.comp_id]
    exact cartier_Z _
  obtain ⟨v, hv⟩ := (h.universal g.hom e c).exists
  refine ⟨⟨v, ?_⟩, Hom.ext hv⟩
  rw [← p.over, ← Category.assoc, hv, g.over]


private lemma vertical {k} (hk : IsPullback k (𝟙 _) p (j X)) {v}
    (hv : v ≫ p = prodMap (X.closedImm D) (𝟙 (A1 K))) :
    j _ ≫ v = prodMap (X.closedImm D) (𝟙 (Gm K)) ≫ k := by
  have w : (j _ ≫ v) ≫ p = prodMap (X.closedImm D) (𝟙 (Gm K)) ≫ j X := by
    simp [hv, j, ← prodMap_comp]
  rw [← hk.lift_fst _ _ w]
  congr 1
  simpa using hk.lift_snd _ _ w

private lemma cover (h : (center D).IsBlowupChart (Z X) p.hom)
    {k} (hk : IsPullback k (𝟙 _) p (j X)) (y) :
    (p ≫ fst _ _).hom y ∈ range (X.closedImm D).hom ∨ y ∈ range k.hom := by
  rw [closedImm_hom, range_subschemeι, range_hom_of_isPullback hk, range_j]
  refine or_iff_not_imp_left.mpr fun hy hz => hy ?_
  have t : y ∈ ((Z X).comap p.hom).support := by rw [support_comap]; exact hz
  rw [← h.eq, support_comap, center, support_sup, support_comap] at t
  exact t.1

private lemma pathConnected_prod_gm (X : SchFT K) (s : (Sp K).pt ℂ)
    [PathConnectedSpace (X.pt s)] :
    PathConnectedSpace ((X.prod (Gm K)).pt s) := by
  let e := (Gm.anHomeomorph s).symm
  have := e.surjective.pathConnectedSpace e.continuous
  let H := (prodPtHomeo X (Gm K) s).symm
  exact H.surjective.pathConnectedSpace H.continuous

private lemma finish [CharZero K] (s : K →+* ℂ) [PathConnectedSpace (X.pt (Sp.pt s))]
    {ι : Type} (D : ι → X.X.IdealSheafData) (i : ι) {E : ι → Y.X.IdealSheafData}
    (h : (center (D i)).IsBlowupChart (Z X) p.hom) (aff : IsAffine Y.X) (sn : Y.π.SNC E)
    (e : E i = (Z X).comap p.hom)
    (hE : ∀ j ≠ i, E j = ((D j).comap (fst X (A1 K)).hom).comap p.hom) :
    ∃ (S : Suspension (X.closedImm (D i))) (E : ι → S.space.X.IdealSheafData),
      IsAffine S.space.X ∧ PathConnectedSpace (S.space.pt (Sp.pt s)) ∧
      S.space.π.SNC E ∧ range S.k.hom = ((E i).support : Set S.space.X)ᶜ ∧
      ∀ j ≠ i, ((E j).support : Set S.space.X) = S.q.hom ⁻¹' (D j).support := by
  obtain ⟨k,hk⟩ := lift_k h
  obtain ⟨v,hv⟩ := lift_v h
  have kop : IsOpenImmersion k.hom :=
    MorphismProperty.of_isPullback (isPullback_hom hk).flip inferInstance
  let S : Suspension (X.closedImm (D i)) := {
    space := Y
    q := p ≫ fst _ _
    k := k
    v := v
    k_q := by rw [hk.w_assoc]; simp [j]
    v_q := by rw [← Category.assoc, hv, prodMap_fst]
    vertical := vertical hk hv
    cover := cover h hk }
  have r : range k.hom = ((E i).support : Set Y.X)ᶜ := by
    rw [range_hom_of_isPullback hk, e, support_comap, range_j]; rfl
  refine ⟨S,E,aff,?_,sn,r,fun j hj => ?_⟩
  · have := pathConnected_prod_gm X (Sp.pt s)
    refine pathConnectedSpace_pt_of_snc sn k (fun x hx => ?_) (Sp.pt s)
    rw [r]
    exact hx i
  · change ((E j).support : Set Y.X) = _
    have ej : E j = ((D j).comap (fst X (A1 K)).hom).comap p.hom := hE j hj
    rw [ej, ← comap_comp, support_comap]
    rfl

theorem SuspensionModel.assemblyStep : SuspensionModel := by
  intro K _ _ s X _ _ ι D hD i
  have := prod_isAffine X (A1 K)
  obtain ⟨Y,p,E,h,aff,sn,e,hE⟩ := exists_affine_blowup_merge _
    (prodDivisor_snc hD (A1.snc_originIdeal K))
    ((A1.hasGenerator_originIdeal K).comap _) i
  exact finish s D i (p := p) h aff sn e hE

private lemma center_smooth (i : Y ⟶ X) [IsClosedImmersion i.hom]
    [Smooth Y.π] [Smooth X.π] :
    (X.prod (A1 K)).π.SmoothIdeal (center i.hom.ker) := by
  have : Smooth ((A1 K).closedSub (A1.originIdeal K)).π :=
    (Scheme.Hom.smoothIdeal_iff.mp ((A1.snc_originIdeal K).smoothIdeal_mem ())).1
  have e := ker_prodMap i ((A1 K).closedImm (A1.originIdeal K))
  rw [ker_closedImm] at e
  rw [center, Z, ← e, Scheme.Hom.smoothIdeal_ker_iff, Hom.over]
  exact ⟨inferInstance, fun _ => Scheme.Hom.smoothAt _ _⟩

/-- One suspension along a smooth center of any codimension. -/
lemma suspension_of_smooth [CharZero K] (s : K →+* ℂ)
    (i : Y ⟶ X) [IsClosedImmersion i.hom] [Smooth Y.π] [Smooth X.π]
    [IsAffine X.X] [PathConnectedSpace (X.pt (Sp.pt s))] :
    ∃ (S : Suspension (X.closedImm i.hom.ker)),
      IsAffine S.space.X ∧ Smooth S.space.π ∧
      PathConnectedSpace (S.space.pt (Sp.pt s)) := by
  have := prod_isAffine X (A1 K)
  obtain ⟨B,q,hq⟩ := (center i.hom.ker).exists_isBlowup
  let U := hq.chart le_sup_right
  have aff : IsAffine U.toScheme := hq.isAffineOpen_chart le_sup_right
    ((A1.hasGenerator_originIdeal K).comap _)
  have sn := (hq.snc_singleton (center_smooth i) Unit).precomp U.ι
  rw [← Category.assoc] at sn
  let p := U.ι ≫ q
  let r := p ≫ (X.prod (A1 K)).π
  have : Smooth r := sn.smooth
  have : IsSFT r := { }
  let A : SchFT K := ⟨_, r⟩
  let f : A ⟶ X.prod (A1 K) := ⟨p,rfl⟩
  have h := hq.isBlowupChart le_sup_right
  obtain ⟨S,_,ha,hc,hs,-⟩ := finish s (fun _ => i.hom.ker) () (p := f) h aff sn
    (by rw [← comap_comp]; exact h.eq) (by simp)
  exact ⟨S,ha,hs.smooth,hc⟩

end OAI.NumberTheory.Transcendence.TopAffine
