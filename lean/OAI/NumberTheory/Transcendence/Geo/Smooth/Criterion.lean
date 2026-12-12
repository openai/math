module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingCriterion
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim

/-! # Smooth coordinates, charts and the tangent criterion

* Every partial coordinate system is finite and can be extended to a chart:
  `Coord.finite`, `Coord.exists_chart`. In particular a smooth morphism
  has étale coordinates locally: `SmoothAt.exists_chart`, `SmoothAt.exists_affineSpace`.
  Relative dimension is locally constant.
* At a smooth point, the coordinate property is equivalent to surjectivity
  on tangent spaces, the chart property to bijectivity. Similarly for
  smoothness and étaleness of any morphism between smooth schemes,
  `smoothAt_iff_surjective_relD`, `etaleAt_iff_bijective_relD`.
  These tests work even with points valued in a local ring.
-/

@[expose] public section
noncomputable section

open CategoryTheory Filter Topology

namespace RingHom
open Function

variable {R A B K : Type*} [CommRing R] [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] [Field K]
    {f : R →+* A} {ι : Type*} {z : ι → A}

lemma formalCoord_iff_surjective_evalPi (hf : f.FormallySmooth) (ft : f.EssFiniteType)
    (x : A →+* B) [IsLocalHom x] :
    f.FormalCoord z ↔ Surjective (Tangent.evalPi f x z) := by
  refine ⟨fun h => h.surjective_evalPi x, fun h => ?_⟩
  algebraize [f, x]
  have : IsLocalHom (algebraMap A B) := ‹IsLocalHom x›
  refine FormalCoord.of_linearMap (R := R) (S := B) hf fun v => ?_
  obtain ⟨d, hd⟩ := h v
  obtain ⟨l, rfl⟩ := (Tangent.cotangentEquiv R A B).surjective d
  exact ⟨l, fun i => (Tangent.cotangentEquiv_apply ..).symm.trans (congrFun hd i)⟩

lemma unramCoord_iff_injective_evalPi (ft : f.EssFiniteType)
    (x : A →+* K) [IsLocalHom x] :
    f.UnramCoord z ↔ Injective (Tangent.evalPi f x z) := by
  refine ⟨fun h _ _ e => h.ext_tangent (congrFun e), fun h => ?_⟩
  algebraize [f, x]
  have : IsLocalHom (algebraMap A K) := ‹IsLocalHom x›
  refine UnramCoord.of_linearMap (R := R) (K := K) fun l hl =>
    (Tangent.cotangentEquiv R A K).injective (h ?_)
  rw [map_zero, map_zero]
  exact funext fun i => (Tangent.cotangentEquiv_apply l (z i)).trans (hl i)

lemma formalChart_iff_bijective_evalPi (hf : f.FormallySmooth) (ft : f.EssFiniteType)
    (x : A →+* B) [IsLocalHom x] :
    f.FormalChart z ↔ Bijective (Tangent.evalPi f x z) := by
  refine ⟨fun h => h.bijective_evalPi x, fun h => ?_⟩
  have hc := (formalCoord_iff_surjective_evalPi hf ft x).mpr h.surjective
  have := hc.finite ft
  let := Fintype.ofFinite ι
  refine hc.chart ft ?_
  rw [← hf.finrank_tangent ft x, (LinearEquiv.ofBijective _ h).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

lemma formallyUnramified_iff_subsingleton_tangent (ft : f.EssFiniteType)
    (x : A →+* K) [IsLocalHom x] :
    f.FormallyUnramified ↔ Subsingleton (f.Tangent x) := by
  rw [← unramCoord_empty (z := Empty.elim), unramCoord_iff_injective_evalPi ft x]
  exact ⟨fun h => ⟨fun _ _ => h (Subsingleton.elim ..)⟩, fun _ _ _ _ => Subsingleton.elim ..⟩

end RingHom

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S Y : Scheme.{u}} {f : X ⟶ S} {x : X}
  {ι : Type*} {z : ι → X.Os x}

lemma Coord.injective (h : f.Coord x z) : Function.Injective z :=
  h.formal.injective

lemma Coord.finite (h : f.Coord x z) : Finite ι :=
  h.formal.finite h.fpAt.essFiniteType

lemma Coord.card_le (h : f.Coord x z) : Nat.card ι ≤ f.rdim x :=
  h.formal.card_le h.fpAt.essFiniteType

lemma Coord.exists_chart (h : f.Coord x z) :
    ∃ t : Fin (f.rdim x - Nat.card ι) → X.Os x, f.Chart x (Sum.elim z t) := by
  obtain ⟨t, ht⟩ := h.formal.exists_chart h.fpAt.essFiniteType
  exact ⟨t, h.fpAt, ht⟩

lemma Coord.chart (h : f.Coord x z) (hle : f.rdim x ≤ Nat.card ι) : f.Chart x z :=
  ⟨h.fpAt, h.formal.chart h.fpAt.essFiniteType hle⟩

lemma Chart.rdim_eq (h : f.Chart x z) : f.rdim x = Nat.card ι :=
  h.formal.rdim_eq

lemma SmoothAt.exists_chart (h : f.SmoothAt x) :
    ∃ z : Fin (f.rdim x) → X.Os x, f.Chart x z := by
  obtain ⟨z, hz⟩ := h.formal.exists_chart h.fpAt.essFiniteType
  exact ⟨z, h.fpAt, hz⟩

lemma SmoothAt.etaleAt (h : f.SmoothAt x) (h0 : f.rdim x = 0) : f.EtaleAt x :=
  chart_empty.mp (((coord_empty (z := Empty.elim)).mpr h).chart (by simp [h0]))

lemma etaleAt_iff_rdim : f.EtaleAt x ↔ f.SmoothAt x ∧ f.rdim x = 0 :=
  ⟨fun h => ⟨h.smoothAt, h.rdim⟩, fun h => h.1.etaleAt h.2⟩

lemma SmoothAt.exists_chart_raw (h : f.SmoothAt x) :
    ∃ z : Fin (f.rdim x) → X.Raw,
      (∀ i, X.RegAt x (z i)) ∧ f.Chart x (fun i => z i x) := by
  obtain ⟨z, hz⟩ := h.exists_chart
  choose t ht et using fun i => X.exists_regAt (z i)
  exact ⟨t, ht, by simpa only [et]⟩

lemma Coord.exists_chart_raw (h : f.Coord x z) :
    ∃ t : Fin (f.rdim x - Nat.card ι) → X.Raw, (∀ i, X.RegAt x (t i)) ∧
      f.Chart x (Sum.elim z fun i => t i x) := by
  obtain ⟨t, ht⟩ := h.exists_chart
  choose z hz ez using fun i => X.exists_regAt (t i)
  exact ⟨z, hz, by simpa only [ez]⟩

lemma SmoothAt.eventually_rdim (h : f.SmoothAt x) :
    ∀ᶠ y in 𝓝 x, f.rdim y = f.rdim x := by
  obtain ⟨z, hz, hc⟩ := h.exists_chart_raw
  exact (hc.eventually z hz).mono fun y hy => hy.rdim.trans (Nat.card_fin _)

lemma isLocallyConstant_rdim (f : X ⟶ S) [Smooth f] :
    IsLocallyConstant f.rdim :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun x => (f.smoothAt x).eventually_rdim

lemma _root_.AlgebraicGeometry.AffineSpace.rdim {n : Type u} [Finite n]
    (x : 𝔸(n; S)) : (𝔸(n; S) ↘ S).rdim x = Nat.card n :=
  (AffineSpace.chart x).rdim

lemma SmoothAt.exists_affineSpace (h : f.SmoothAt x) :
    ∃ U : X.Opens, x ∈ U ∧
      ∃ a : U.toScheme ⟶ 𝔸(ULift.{u} (Fin (f.rdim x)); S),
        Etale a ∧ a ≫ 𝔸(ULift.{u} (Fin (f.rdim x)); S) ↘ S = U.ι ≫ f := by
  obtain ⟨z, hz⟩ := h.exists_chart
  obtain ⟨U, hx, a, ha, he, -⟩ := (hz.reindex Equiv.ulift).exists_affineSpace
  exact ⟨U, hx, a, ha, he⟩

variable {A K : Type u} [CommRing A] [IsLocalRing A] [Field K]

lemma coord_iff_surjective_tangentEval (x : X.pt A) (h : f.SmoothAt x.support)
    (z : ι → X.Os x.support) :
    f.Coord x.support z ↔ Function.Surjective (f.tangentEval x z) :=
  ⟨Coord.surjective_tangentEval, fun surj => ⟨h.fpAt,
    (RingHom.formalCoord_iff_surjective_evalPi h.formal h.fpAt.essFiniteType x.evalOs).mpr surj⟩⟩

lemma chart_iff_bijective_tangentEval (x : X.pt A) (h : f.SmoothAt x.support)
    (z : ι → X.Os x.support) :
    f.Chart x.support z ↔ Function.Bijective (f.tangentEval x z) :=
  ⟨Chart.bijective_tangentEval, fun bij => ⟨h.fpAt,
    (RingHom.formalChart_iff_bijective_evalPi h.formal h.fpAt.essFiniteType x.evalOs).mpr bij⟩⟩

variable {a : X ⟶ Y} {g : Y ⟶ S}

lemma smoothAt_iff_surjective_relD {x : X.pt A} {y : Y.pt A}
    (h : a ≫ g = f) (hx : a.pt x = y) (hf : f.SmoothAt x.support)
    (hg : g.SmoothAt y.support) :
    a.SmoothAt x.support ↔ Function.Surjective (a.relD h hx) := by
  refine ⟨fun ha => ha.surjective_relD h hx, fun surj => ?_⟩
  obtain ⟨z, -, hc⟩ := hg.exists_chart_raw
  generalize g.rdim y.support = n at z hc
  have he : y.support = a x.support := hx ▸ Scheme.pt.support_pt a x
  have hc' : g.Chart (a x.support) (fun i => z i (a x.support)) := by rwa [← he]
  subst f
  refine Coord.smoothAt_of_comp ((coord_iff_surjective_tangentEval x hf _).mpr ?_) hc'
  intro t
  obtain ⟨w, hw⟩ := hc.coord.surjective_tangentEval t
  obtain ⟨v, rfl⟩ := surj w
  exact ⟨v, funext fun i => (relD_raw a rfl hx v (z i)).symm.trans (congrFun hw i)⟩

lemma etaleAt_iff_bijective_relD {x : X.pt A} {y : Y.pt A}
    (h : a ≫ g = f) (hx : a.pt x = y) (hf : f.SmoothAt x.support)
    (hg : g.SmoothAt y.support) :
    a.EtaleAt x.support ↔ Function.Bijective (a.relD h hx) := by
  refine ⟨fun ha => ha.bijective_relD h hx, fun bij => ?_⟩
  have ha := (smoothAt_iff_surjective_relD h hx hf hg).mpr bij.surjective
  have hd := (LinearEquiv.ofBijective _ bij).finrank_eq
  rw [hf.finrank_tangent, hg.finrank_tangent] at hd
  subst f y
  rw [Scheme.pt.support_pt] at hg hd
  rw [ha.rdim_comp hg] at hd
  exact ha.etaleAt (by omega)

lemma formallyUnramified_iff_subsingleton_tangent (x : X.pt K)
    (ft : (f.mapOs x.support).EssFiniteType) :
    (f.mapOs x.support).FormallyUnramified ↔ Subsingleton (f.Tangent x) :=
  RingHom.formallyUnramified_iff_subsingleton_tangent ft x.evalOs

lemma formallyUnramified_iff_injective_relD {x : X.pt K} {y : Y.pt K}
    (h : a ≫ g = f) (hx : a.pt x = y) (ft : (a.mapOs x.support).EssFiniteType) :
    (a.mapOs x.support).FormallyUnramified ↔ Function.Injective (a.relD h hx) := by
  refine ⟨injective_relD h hx, fun inj =>
    (formallyUnramified_iff_subsingleton_tangent x ft).mpr
      (subsingleton_of_forall_eq 0 fun v => vertIncl_injective a g h x (inj ?_))⟩
  rw [map_zero, map_zero]
  exact (exact_vertIncl_relD a g h hx _).mpr ⟨v, rfl⟩

lemma rdim_of_standard {n : ℕ} {U : S.Opens} {V : X.Opens} {e : V ≤ f ⁻¹ᵁ U}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hx : x ∈ V)
    (h : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n) :
    f.rdim x = n := by
  obtain ⟨g, hg, he⟩ := h.exists_etale_mvPolynomial
  have hc : (f.appLE U V e).hom.FormalChart (g ∘ MvPolynomial.X) := by
    rw [← hg]
    exact (RingHom.formalChart_X _ _).postcomp he.formallyEtale
  have hc' := hc.postcomp (hV.formallyEtale_germOs hx)
  rw [← f.comp_germOs_appLE e hx] at hc'
  exact (hc'.of_precomp
    (hU.formallyEtale_germOs _).formallyUnramified).rdim_eq.trans (Nat.card_fin _)

lemma smoothOfRelativeDimension_iff_rdim {n : ℕ} :
    SmoothOfRelativeDimension n f ↔ Smooth f ∧ ∀ x, f.rdim x = n := by
  constructor
  · intro h
    refine ⟨SmoothOfRelativeDimension.smooth n f, fun x => ?_⟩
    obtain ⟨U, hU, V, hV, hx, e, hh⟩ := h.exists_isStandardSmoothOfRelativeDimension x
    exact rdim_of_standard hU hV hx hh
  · rintro ⟨_, hd⟩
    refine ⟨fun x => ?_⟩
    obtain ⟨U, hU, V, hV, hx, e, ⟨⟨_, _, _, _, ⟨P⟩⟩⟩⟩ := Smooth.exists_isStandardSmooth f x
    let := (f.appLE U V e).hom.toAlgebra
    have hs : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension _ :=
      P.isStandardSmoothOfRelativeDimension rfl
    rw [← hd x, rdim_of_standard hU hV hx hs]
    exact ⟨U, hU, V, hV, hx, e, hs⟩

end AlgebraicGeometry.Scheme.Hom
