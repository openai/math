module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Incidence
public import OAI.NumberTheory.Transcendence.Geo.Proj.General
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Spectral.Basic
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line

/-!
# Transverse Bertini with first-jet separation

For an SNC pair over a field and a linear system separating tangent vectors,
a general section (plus any fixed section) is transverse.
The method is a dimension count on the bad incidence locus,
or more precisely a codimension count at points over a generic parameter.

* `SNC.bertini`: global
* `bertiniOn`: on any specified open
-/

public section
noncomputable section

open OAI.NumberTheory.Transcendence CategoryTheory Limits Filter

namespace AlgebraicGeometry.Scheme.Hom

open IdealSheafData

variable {K : Type} [Field K] {X U P : Scheme.{0}}
  {f : X ⟶ Sp K} {g : P ⟶ Sp K} {q : U ⟶ X} {r : U ⟶ P}

namespace Incidence

/-- The dimension contradiction: over a generic point the codimension upstairs
is bounded above by the relative dimension, so the bad incidence is impossible. -/
private theorem not_cuts (sq : IsPullback q r f g) {y : U} (hy : IsMax (r y))
    (hg : g.SmoothAt (r y)) (hf : f.SmoothAt (q y)) :
    ¬ Cuts (q ≫ f) y (f.rdim (q y) + 1) := by
  rintro ⟨_, _, e, hc, hz⟩
  have := hc.smoothAt.isRegularLocalRing
  have := hg.isRegularLocalRing
  have dim := (hf.baseChange sq).relative_dimension
  rw [Order.coheight_eq_zero.mpr hy, zero_add, hf.rdim_baseChange sq] at dim
  have h := (hc.card_le_coheight_of_regular hz).trans (le_self_add.trans_eq dim.symm)
  rw [e, Nat.cast_le] at h
  omega

open Spectral

/-- Spreading an open condition on a fiber at a generic point. -/
theorem eventually_generic (r : U ⟶ P) [QuasiCompact r] [LocallyOfFiniteType r]
    [AlgebraicGeometry.IsNoetherian P] {v w : Set U} (hv : IsOpen v) (hw : IsOpen w)
    {p : P} (hp : IsMax p) (h : ∀ y, r y = p → y ∈ v → y ∈ w) :
    ∀ᶠ p' in nhds p, ∀ y, r y = p' → y ∈ v → y ∈ w := by
  have := QuasiCompact.compactSpace_of_compactSpace r
  have := LocallyOfFiniteType.isLocallyNoetherian r
  have : AlgebraicGeometry.IsNoetherian U := ⟨⟩
  have : SpectralSpace (↥P) := ⟨⟩
  have : SpectralSpace (↥U) := ⟨⟩
  have hn : p ∉ closure (r '' (v ∩ wᶜ)) := by
    have patch := (isPatchClosed_of_isOpen hv (TopologicalSpace.NoetherianSpace.isCompact _)).inter
      (isPatchClosed_of_isClosed hw.isClosed_compl)
    intro hm
    obtain ⟨_, ⟨y, ⟨hy, hn⟩, rfl⟩, e⟩ := (patch.image r.isSpectralMap).mem_closure_iff.mp hm
    exact hn (h y (Specializes.antisymm e (hp (show p ≤ r y from e))).eq hy)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with p' hp' y he hy
  exact by_contra fun hn => hp' (subset_closure ⟨y, ⟨hy, hn⟩, he⟩)

variable {ι κ : Type} [Fintype ι] {D : κ → X.IdealSheafData}

private theorem fiber (sq : IsPullback q r f g)
    {t : Sp K ⟶ P} (ht : t ≫ g = 𝟙 _) {p : P} (hp : ∀ z, t z = p)
    {v : Set X} (a : ι → P.Raw) (b : X.Raw) (s : ι → X.Raw)
    {J : U.IdealSheafData}
    (hJ : ∀ y, J.stalk y = Ideal.span
      {(q.rawMap b + ∑ i, r.rawMap (a i) * q.rawMap (s i)) y})
    (h : ∀ y, r y = p → q y ∈ v → r.SNCAt y
      (Option.elim · J (fun i => (D i).comap q))) :
    ∃ I : X.IdealSheafData, (∀ x, I.stalk x = Ideal.span
        {(b + ∑ i, f.rawMap (t.rawMap (a i)) * s i) x}) ∧
      ∀ x ∈ v, f.SNCAt x (Option.elim · I D) := by
  let j := sq.lift (𝟙 X) (f ≫ t) (by simp [ht])
  have hj : j ≫ q = 𝟙 X := sq.lift_fst ..
  have cart : IsPullback j f r t := .of_right (by rw [hj, ht]; exact .id_horiz _)
    (sq.lift_snd ..) sq
  refine ⟨J.comap j, fun x => ?_, fun x hx => ?_⟩
  · rw [stalk_comap, hJ, Ideal.map_span, Set.image_singleton, ← rawMap_apply]
    simp only [map_add, map_sum, map_mul, ← RingHom.comp_apply, ← comp_rawMap,
      hj, cart.w, id_rawMap, RingHom.id_apply]
  · have e : r (j x) = p := by rw [← comp_apply, cart.w, comp_apply, hp]
    have e' : q (j x) ∈ v := by rw [← comp_apply, hj]; exact hx
    have := (h _ e e').baseChange cart
    convert this using 1
    funext i
    obtain _ | i := i
    · rfl
    · simp [← comap_comp, hj]

variable {L : X.Line} {b : X.Raw} {s : ι → X.Raw} {v : Set X}

private theorem family (sq : IsPullback q r f g) [QuasiCompact r] [LocallyOfFiniteType r]
    [AlgebraicGeometry.IsNoetherian P]
    {p : P} (hp : IsMax p)
    {a : ι → P.Raw} (ha : ∀ i z, P.RegAt z (a i))
    (hc : g.Coord p (fun i => a i p))
    (hv : IsOpen v) (h : ∀ x ∈ v, f.SNCAt x D)
    (hb : L.Reg b) (hs : ∀ i, L.Reg (s i))
    (hj : ∀ x ∈ v, f.JetSeparatesAt x s) :
    ∀ᶠ p' in nhds p, ∀ (t : Sp K ⟶ P), t ≫ g = 𝟙 _ → (∀ z, t z = p') →
      ∃ I : X.IdealSheafData, (∀ x, I.stalk x = Ideal.span
        {(b + ∑ i, f.rawMap (t.rawMap (a i)) * s i) x}) ∧
        ∀ x ∈ v, f.SNCAt x (Option.elim · I D) := by
  have reg : (q.lineMap L).Reg (q.rawMap b + ∑ i, r.rawMap (a i) * q.rawMap (s i)) := by
    refine (hb.pull q).add (LineBundle.reg_sum fun i _ y => ?_)
    exact ((hs i).pull q y).left_mul' ((ha i _).map r y)
  obtain ⟨J, hJ⟩ := exists_ideal_line reg
  refine (eventually_generic r (q.continuous.isOpen_preimage v hv) isOpen_sncAt hp ?_).mono
    (fun _ hf t ht e => fiber sq ht e a b s hJ hf)
  rintro y rfl hy
  have hk := h _ hy
  refine (hk.baseChange sq).option ((fg_line reg hJ).fgAt y) (hJ y) ?_
  by_contra hn
  exact not_cuts sq hp hc.smoothAt hk.smoothAt (bad_sliceAt sq hk hc b (hj _ hy) hn)

end Incidence

variable {ι κ : Type} [Fintype ι] {D : κ → X.IdealSheafData}
  {L : X.Line} {b : X.Raw} {s : ι → X.Raw}

open MvPolynomial in
theorem bertiniOn [QuasiCompact f] [LocallyOfFiniteType f]
    {v : Set X} (hv : IsOpen v) (h : ∀ x ∈ v, f.SNCAt x D)
    (hb : L.Reg b) (hs : ∀ i, L.Reg (s i))
    (hj : ∀ x ∈ v, f.JetSeparatesAt x s) :
    ∀ᶠ c in generalCoefficients ι K,
      ∃ I : X.IdealSheafData, (∀ x, I.stalk x = Ideal.span
        {(b + ∑ i, f.spCoord (c i) * s i) x}) ∧
        ∀ x ∈ v, f.SNCAt x (Option.elim · I D) := by
  let p : Sp (MvPolynomial ι K) := genericPoint _
  have hp : IsMax p := fun z _ => genericPoint_specializes z
  filter_upwards [(tendsto_eval_support p).eventually (Incidence.family
    (IsPullback.of_hasPullback f (Sp.map C)) hp (fun i => Sp.regAt_raw (MvPolynomial.X i))
    (Sp.chart_mvPolynomial p).coord hv h hb hs hj)] with c hc
  have ec : (eval c).comp C = RingHom.id _ := RingHom.ext fun _ => eval_C _
  have ht : Sp.map (eval c) ≫ Sp.map C = 𝟙 _ := by rw [← Sp.map_comp, ec, Sp.map_id]
  obtain ⟨I, hI, e⟩ := hc _ ht (fun z => congrArg (Sp.map (eval c)) (Subsingleton.elim z _))
  refine ⟨I, ?_, e⟩
  have e' (i) : f.rawMap ((Sp.map (eval c)).rawMap (Sp.raw (MvPolynomial.X i))) =
      f.spCoord (c i) := by
    rw [← RingHom.comp_apply, ← comp_rawMap, ← spCoord_def, spCoord_comp_map, eval_X]
  simpa only [e'] using hI

theorem SNC.bertini [QuasiCompact f] (h : f.SNC D)
    (hb : L.Reg b) (hs : ∀ i, L.Reg (s i))
    (hj : ∀ x, f.JetSeparatesAt x s) :
    ∀ᶠ c in generalCoefficients ι K,
      ∃ I : X.IdealSheafData, (∀ x, I.stalk x = Ideal.span
        {(b + ∑ i, f.spCoord (c i) * s i) x}) ∧
        f.SNC (Option.elim · I D) := by
  have := h.smooth
  have := h.finite
  simpa only [snc_iff, Set.mem_univ, forall_true_left] using
    bertiniOn isOpen_univ (fun x _ => h.sncAt x) hb hs (fun x _ => hj x)

theorem reg_sum_spCoord {R : Type} [CommRing R] (f : X ⟶ Sp R)
    (hs : ∀ i, L.Reg (s i)) (c : ι → R) :
    L.Reg (∑ i, f.spCoord (c i) * s i) :=
  LineBundle.reg_sum fun i _ x => (hs i x).left_mul' (f.regAt_spCoord _ x)

end AlgebraicGeometry.Scheme.Hom
