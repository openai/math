module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.InductionProof
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic

/-! # The smooth chart facts for SchFT induction

Complete an SNC coordinate to a full étale chart. This exhibits the smooth
scheme, locally near the divisor, as étale over the line over a smooth
scheme of lower dimension; the divisor complements the inverse image of
the punctured line.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Filter Topology

namespace OAI.NumberTheory.Transcendence.SchFTInduction

open AffineSpace

section
variable (a b : Type) (S : Scheme.{0})

private def splitA : 𝔸(a ⊕ b; S) ⟶ 𝔸(a; 𝔸(b; S)) :=
  homOfVector (reindex Sum.inr S) (fun i => coord S (.inl i))

@[reassoc] private lemma splitA_over :
    splitA a b S ≫ 𝔸(a; 𝔸(b; S)) ↘ 𝔸(b; S) = reindex Sum.inr S :=
  homOfVector_over ..

private lemma splitA_coord (i : a) :
    (splitA a b S).appTop (coord 𝔸(b; S) i) = coord S (.inl i) :=
  homOfVector_appTop_coord ..

private lemma isIso_splitA : IsIso (splitA a b S) := by
  refine ⟨homOfVector
    (𝔸(a; 𝔸(b; S)) ↘ 𝔸(b; S) ≫ 𝔸(b; S) ↘ S)
    (Sum.elim (coord _) (fun j => (𝔸(a; 𝔸(b; S)) ↘ 𝔸(b; S)).appTop (coord S j))),
    ?_, ?_⟩
  · apply AffineSpace.hom_ext
    · rw [Category.assoc, homOfVector_over, splitA_over_assoc,
        reindex_over, Category.id_comp]
    · intro i
      rw [Scheme.Hom.comp_appTop_apply, homOfVector_appTop_coord,
        Scheme.Hom.id_appTop_apply]
      cases i with
      | inl i => exact splitA_coord ..
      | inr j =>
        rw [Sum.elim_inr, ← Scheme.Hom.comp_appTop_apply, splitA_over,
          reindex_appTop_coord]
  · apply AffineSpace.hom_ext
    · rw [Category.assoc, splitA_over, Category.id_comp]
      apply AffineSpace.hom_ext
      · rw [Category.assoc, reindex_over, homOfVector_over]
      intro j
      rw [Scheme.Hom.comp_appTop_apply, reindex_appTop_coord,
        homOfVector_appTop_coord, Sum.elim_inr]
    · intro i
      rw [Scheme.Hom.comp_appTop_apply, splitA_coord, homOfVector_appTop_coord,
        Sum.elim_inl, Scheme.Hom.id_appTop_apply]

end

open Scheme.Hom

variable {X S : Scheme.{0}} {f : X ⟶ S} {x : X}

private lemma of_raw_chart {a : Type} [Finite a]
    (I : X.IdealSheafData) (i : a) (z : a → X.Raw)
    (hz : ∀ j, X.RegAt x (z j))
    (hc : f.Chart x (fun j => z j x))
    (hi : ∀ᶠ y in 𝓝 x, I.stalk y = Ideal.span {z i y}) :
    ∃ (W : X.Opens) (p : W.toScheme ⟶ 𝔸(a; S)), x ∈ W ∧ Etale p ∧
      p ≫ 𝔸(a; S) ↘ S = W.ι ≫ f ∧
      W.ι ⁻¹ᵁ I.support.compl =
        W.toScheme.basicOpen (p.appTop (coord S i)) := by
  have hr : ∀ᶠ y in 𝓝 x, ∀ j, X.RegAt y (z j) :=
    eventually_all.mpr fun j => (hz j).eventually
  obtain ⟨V, hW, hV, hx⟩ := mem_nhds_iff.mp
    (hr.and ((hc.eventually z hz).and hi))
  let W : X.Opens := ⟨V, hV⟩
  obtain ⟨p, hp, w, h⟩ := exists_affineSpace_on_of_chart (f := f) W z
    (fun j y hy => (hW hy).1 j) (fun y hy => (hW hy).2.1)
  refine ⟨W, p, hx, hp, w, ?_⟩
  ext y
  refine Iff.trans ?_ (W.toScheme.mem_basicOpen (U := ⊤) _ y trivial).symm
  change W.ι y ∉ I.support ↔ IsUnit (W.toScheme.germOs ⊤ y trivial (p.appTop (coord S i)))
  rw [← AffineSpace.rawMap_apply, h, Scheme.Hom.rawMap_apply, isUnit_map_iff,
    I.mem_support_iff_stalk_ne_top, not_ne_iff,
    (hW (show W.ι y ∈ W from y.property)).2.2, Ideal.span_singleton_eq_top]

private lemma sum_chart {ι : Type} {D : ι → X.IdealSheafData}
    (h : f.SNCAt x D) (i : active x D) :
    ∃ (b : Type) (_ : Finite b) (W : X.Opens)
      (p : W.toScheme ⟶ 𝔸(Unit ⊕ b; S)),
      Nat.card b < f.rdim x ∧ x ∈ W ∧ Etale p ∧
      p ≫ 𝔸(Unit ⊕ b; S) ↘ S = W.ι ≫ f ∧
      W.ι ⁻¹ᵁ (D i).support.compl =
        W.toScheme.basicOpen (p.appTop (coord S (.inl ()))) := by
  obtain ⟨z, hz⟩ := h.exists_raw
  have hc : f.Coord x (fun _ : Unit => z i x) :=
    hz.self_of_nhds.1.restrict (e := fun _ => i) (fun _ _ _ => rfl)
  let b := Fin (f.rdim x - Nat.card Unit)
  obtain ⟨t, ht, hct⟩ := hc.exists_chart_raw
  let zz : Unit ⊕ b → X.Raw := Sum.elim (fun _ => z i) t
  have he : Sum.elim (fun _ : Unit => z i x) (fun j => t j x) =
      (fun j => zz j x) := by funext j; cases j <;> rfl
  rw [he] at hct
  have hr : ∀ j, X.RegAt x (zz j) := by
    rintro (j|j)
    · exact (hz.self_of_nhds.2.1 i).1
    · exact ht j
  obtain ⟨W, p, hp⟩ := of_raw_chart (D i) (.inl ()) zz hr hct
    (by
      rw [show zz (.inl ()) = z i from rfl]
      exact hz.mono fun _ hy => (hy.2.1 i).2)
  refine ⟨b, inferInstance, W, p, ?_, hp⟩
  rw [hct.rdim, Nat.card_sum]
  change Nat.card b < Nat.card Unit + Nat.card b
  simp

public theorem ChartFacts.assemblyStep : ChartFacts where
  lc X _ := X.π.isLocallyConstant_rdim.continuous
  etale f _ _ x := by
    rw [← f.over, Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, zero_add]
  chart {K} _ X _ _ snc i x hx := by
    obtain ⟨b, _, W, p, hb, hx, hp, w, e⟩ := sum_chart (snc.sncAt x) ⟨i, hx⟩
    have := isIso_splitA Unit b (Sp K)
    have : IsSFT (𝔸(b; Sp K) ↘ Sp K) := {}
    refine ⟨⟨_, 𝔸(b; Sp K) ↘ Sp K⟩, W, p ≫ splitA Unit b (Sp K),
      inferInstanceAs (Smooth (𝔸(b; Sp K) ↘ Sp K)), ?_, hx, ?_, ?_, ?_⟩
    · intro t
      change (𝔸(b; Sp K) ↘ Sp K).rdim t < _
      rwa [AffineSpace.rdim]
    · exact inferInstanceAs (Etale (p ≫ splitA Unit b (Sp K)))
    · dsimp only
      rw [Category.assoc, splitA_over_assoc, reindex_over, w]
    · dsimp only
      rw [Scheme.Hom.comp_appTop_apply, splitA_coord]
      exact e

end OAI.NumberTheory.Transcendence.SchFTInduction
