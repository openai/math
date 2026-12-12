module

public import OAI.NumberTheory.Transcendence.Geo.Katz.Fiber
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkClosedCenter

/-!
# Center of the disk comparison

Compatibility with tying. Assemble solutions conditional on
base change and comparison to sheaf cohomology for the spaces
on the disk and over the center.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

namespace CDGACoeffs.ConstMap

open Coeffs

variable {J : Type*} [Category* J] {S : Sites J} {T : Sites J}
  {R : Type*} [CommRing R] {A : CDGACoeffs S}

private abbrev mark (S : Sites J) (R : Type*) [CommRing R] : (S.constants R).UnitMark :=
  Hom.const S (Cx.single.map 0 (Int.castAddHom R))

private lemma aligned (c : A.ConstMap R) :
    c.single.arrow.Aligned (mark S R) A.unitMark := by
  have e := (maps_of_int (default : A.ConstMap ℤ) c (Int.castRingHom R) (.id A)).single
  unfold Coeffs.Arrow.Aligned
  simp only [CDGACoeffs.Arrow.id_cx, Coeffs.Arrow.id_comp] at e
  refine e.symm.trans ?_
  simp

lemma tied_restrict (c : A.ConstMap R) {W : Cell J} {i : ℤ} {g : T.Map S}
    (x : S.H W R i) (z : T.hcellZ W i) (t : R)
    (h : g.restrict W R i x = (Sites.Map.id T).contra W i (Int.castAddHom R) z) :
    letI := c.scalar
    A.tied g t z (c.single.arrow.hcell W i x) := by
  let := c.scalar
  have ht : MumfordTate.M.Tied g (mark S R) t z x := by
    refine MumfordTate.M.Tied.of_pull (Coeffs.Arrow.const g (.id _)) rfl
      (Coeffs.Arrow.isPull_const_id g _) (Coeffs.Arrow.linear_const g Cx.Hom.linear_id)
      (Coeffs.Arrow.aligned_of_stalk _ _ (mark T R) (fun _ _ => Cx.Hom.id_comp _)) ?_
    rw [← Coeffs.Hom.hcell_arrow]
    change SmulCong t (g.restrict W R i x) ((Sites.Map.id T).contra W i _ z)
    rw [h]
  change A.tied g t z _
  rw [Coeffs.Hom.hcell_arrow]
  exact ht.map_hom _ (aligned c) c.single_linear

end CDGACoeffs.ConstMap

namespace Katz.Disk

open LogFam Topology Betti

attribute [local irreducible]
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg
  DR hcoeff Tied
attribute [local instance] algScalar

variable (D : Disk)

lemma total_sft (j : D.J) : IsSFT (D.π j) := by
  have := isAffineHom_of_isAffine (Sp.map D.g)
  have : IsAffineHom D.p.hom := by rw [← D.base]; infer_instance
  have := D.h j
  have := D.smooth j
  exact ⟨⟩

lemma betti_regular [AnRegular] (j : D.J) : BettiRegular (D.Z.obj j) := by
  have := D.total_sft j
  let X : SchFT D.k := ⟨_, D.π j⟩
  exact (X.bettiRegular D.pt).of_isOpenEmbedding (D.isOpenEmbedding_incl j)

/-! ## Centering -/

variable (z : D.U) {v : D.S.X.pt ℂ} (hv : D.e z = v)

abbrev slice (v : D.S.X.pt ℂ) := D.sft ⋙ SFT.anFunctor v

lemma betti_regular_slice [AnRegular] (j : D.J) : BettiRegular ((D.slice v).obj j) :=
  (D.sft.obj j).bettiRegular v

lemma range_ev (j : D.J) :
    Set.range ((D.ev z hv).app j) = D.y ⁻¹' {z} := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr (fun _ => rfl)) ?_
  intro w hw
  change D.y w = z at hw
  refine ⟨⟨D.x w, show (D.F.obj j).π.hom.pt (D.x w) = v from by rw [D.xy, hw, hv]⟩, ?_⟩
  exact Subtype.ext (Prod.ext rfl hw.symm)

lemma isClosedEmbedding_ev (j : D.J) : IsClosedEmbedding ((D.ev z hv).app j) where
  toIsEmbedding := .of_comp ((D.ev z hv).app j).hom.continuous
    (D.continuous_x j) (.subtypeVal)
  isClosed_range := by
    rw [D.range_ev]
    exact isClosed_singleton.preimage continuous_subtype_val.snd

abbrev inc : (topSites.pre (D.slice v)).Map (topSites.pre D.Z) :=
  topSites.preMap (D.ev z hv)

local instance relScalar : D.rel.cx.Scalar (HolFunc D.U) := D.c.scalar

lemma centered (hz : (z : ℂ) = 0) (W : Cell D.J) :
    MumfordTate.M.Centered (D.inc z hv) D.rel.cx (HolFunc.X D.U) W := by
  refine D.over.centered_of_closed (fun j => .mk (D.isClosedEmbedding_ev z hv j)) ?_ W
  intro j w hw
  rw [D.scalar_X, Analytic.HolRing.isUnit_iff, D.value_coord]
  intro h
  exact hw (show w ∈ Set.range ((D.ev z hv).app j) from by
    rw [D.range_ev]
    exact Subtype.ext (h.trans hz.symm))

lemma support_inc (j : D.J) :
    (D.arrow.base.comp (D.inc z hv)).app j =
      TopSite.map ((D.F.obj j).π.hom.anSupport v) := by
  exact (TopSite.map_comp ..).symm

/-! ## Two ways of tying -/

variable {T : Sites.{0} D.J} {g : T.Map (sites D.F)}
  (a : (topSites.pre (D.slice v)).Map T)
  {W : Cell D.J} {i : ℤ} {ζ : T.hcellZ W i}

lemma tied_compare (sq : ∀ j, (g.comp a).app j =
      TopSite.map ((D.F.obj j).π.hom.anSupport v))
    {n : ℕ} {y} (hy : Tied D.F D.α g (D.t^n) ζ y) :
    D.rel.tied (D.inc z hv) (HolFunc.X D.U ^ n) (a.hcellZ W i ζ) (D.compare W i y) := by
  let := (constMap D.F D.α).scalar
  rw [D.compare_apply, ← D.disk.map_coord, ← map_pow]
  exact CDGACoeffs.tied.map hy.toCoeffs _ _
    (Sites.Map.ext (funext fun j => (D.support_inc z hv j).trans (sq j).symm))
    D.maps.semilinear

lemma tied_betti (x : W.HSh D.Z ℂ i)
    (hx : (D.inc z hv).restrict W ℂ i x = a.contra W i (Int.castAddHom ℂ) ζ)
    (q : HolFunc D.U) :
    D.rel.tied (D.inc z hv) q (a.hcellZ W i ζ) (D.betti W i x) := by
  let j := (algebraMap ℂ (HolFunc D.U)).toAddMonoidHom
  refine D.c.tied_restrict ((Sites.Map.id _).contra W i j x)
    (a.restrict W ℤ i ζ) q ?_
  rw [Sites.Map.restrict_contra, Sites.Map.id_comp,
    ← Sites.Map.comp_id (D.inc z hv),
    ← Sites.Map.contra_restrict, hx,
    ← Sites.Map.contra_comp_apply,
    Sites.Map.contra_restrict,
    show j.comp (Int.castAddHom ℂ) = Int.castAddHom (HolFunc D.U) from
      AddMonoidHom.ext (map_intCast (algebraMap ℂ _))]

attribute [local irreducible] Disk.compare betti

/-! ## Solution -/

theorem solution [AnRegular] {ι : Type} [Fintype ι]
    (h : D.BC W i) (b : HBasis D.F D.α W i ι) (x : D.B W i)
    (x' : W.HSh D.Z ℂ i) (hx : Cell.Zig (W.mapS D.sft _ ℂ i x) x') :
    Solution D.F D.h D.p D.w D.t D.d D.σ D.e b x (h.solution b x') where
  horizontal l := h.horizontal b x' l
  specialize z {u} {Y} a c hc hz :=
    Special.period ⟨z, u, Y, a, c, hc, hz⟩ W i h b x x' hx
  tied {z} hz {v} hv {_} {_} a sq {ζ} hζ {n} {y} hy l := by
    have e : (D.inc z hv).restrict W ℂ i x' = a.contra W i (Int.castAddHom ℂ) ζ := by
      rw [D.mapS_evB] at hζ
      have hg := W.zigs (D.slice v) ℂ i D.betti_regular_slice
      exact ((hg.betSh_eq _ _).mpr (hx.nat (D.ev z hv))).symm.trans
        ((hg.betSh_eq _ _).mpr hζ)
    obtain ⟨u, hu⟩ := ((D.centered z hv hz W).pow n).reflects
      (D.tied_betti z hv a x' e _) (D.tied_compare z hv a sq hy)
    exact h.congr b x' y _ u hu l

theorem solve [AnRegular] {ι : Type} [Fintype ι]
    (h : D.BC W i) (b : HBasis D.F D.α W i ι) (x : D.B W i) :
    ∃ f, Solution D.F D.h D.p D.w D.t D.d D.σ D.e b x f :=
  ⟨_, D.solution h b x _ ((W.zigs D.Z ℂ i D.betti_regular).zig_betSh _)⟩

theorem theorem_of_bc [AnRegular]
    (h : ∀ (D : Disk) (W : Cell D.J) (i : ℤ), D.BC W i) : DiskTheorem where
  solve {k R} _ _ {S p w J} _ {F} tr proj adm smooth {s} _ {g t d} base deriv
      {κ U σ} ball disk {e} he {W i _} _ b hf x :=
    let D : Disk :=
      { k, R, S, p, w, J, F, h := hf, tr, proj, adm, smooth, s, g, t, d, base, deriv, κ,
        U, σ, ball, disk, e, he }
    D.solve (h D W i) b x

end Katz.Disk

end OAI.NumberTheory.Transcendence
