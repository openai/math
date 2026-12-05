module

public import OAI.Yamabe.Degree.GaugeDegree
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import OAI.Yamabe.Degree.Linearization
import OAI.Yamabe.Degree.UpperCompactness
import OAI.Yamabe.Gauge.OrbitSpace
import OAI.Yamabe.Degree.ParameterRegularity
import OAI.Yamabe.Degree.SliceOrientation
import OAI.Yamabe.Cohomology.PoincareDuality
import OAI.Yamabe.Cohomology.SupportedHomotopy

namespace OAI

/-!
# Invariance along paths of a transverse link

Pull the link back to the real line along a fold map. This avoids manifolds with
boundary: the moduli space is now an oriented 1-manifold with proper time map `p`.
At either endpoint the signed count equals, over the rationals,

    tr (p* (thom t))

by local compatibility of orientations. The Thom cochains for the two times
are cohomologous with compact support (as are their pullbacks by `p`), so these
counts agree. Here we reuse the trace and Alexander–Spanier API also used in
higher dimensions elsewhere in the proof.

For finiteness at a single regular isolated solution set we apply part of the same argument to
the constant link.
-/

set_option autoImplicit false

noncomputable section

namespace Yamabe.Degree.PathInvariance

open Set Filter Topology Function
open scoped ContDiff

section Graph

open TopologicalSpace Yamabe.Cohomology.AlexanderSpanier Yamabe.Fredholm

variable {B : Type} [TopologicalSpace B] (k : ℝ → Set B)

private abbrev Graph := { z : ℝ × B // z.2 ∈ k z.1 }

-- Generic graph argument. The application will have B = gauge quotient of the source.
private theorem graph_count [MetrizableSpace B]
    (T : TraceAtlas 1 (Graph k))
    (hk : ∀ K : Set ℝ, IsCompact K →
      IsCompact {z : ℝ × B | z.1 ∈ K ∧ z.2 ∈ k z.1})
    (o : LinearOrientation ℝ) (s : ℝ → B → ℤˣ)
    (hp : ∀ z : Graph k, z.1.1 = 0 ∨ z.1.1 = 1 →
      T.positive (s z.1.1 z.1.2 • o) (fun w => w.1.1) z) :
    (k 0).Finite ∧
    (∑ᶠ x ∈ k 0, (s 0 x : ℤ)) = (∑ᶠ x ∈ k 1, (s 1 x : ℤ)) := by
  let : MetrizableSpace (Graph k) := IsEmbedding.subtypeVal.metrizableSpace
  let p : C(Graph k, ℝ) := ⟨fun z => z.1.1, continuous_subtype_val.fst⟩
  let q : Graph k → B := fun z => z.1.2
  have prop (K : Set ℝ) (hK : IsCompact K) : IsCompact (p ⁻¹' K) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    convert hk _ hK using 1
    ext z
    simp [p]

  have count (t : ℝ) (ht : t = 0 ∨ t = 1) :
      (k t).Finite ∧
      T.trace (cochainComplex.pull p (thom o t)) = (((∑ᶠ x ∈ k t, (s t x : ℤ)) : ℤ) : ℚ) := by
    have pos (z : Graph k) (hz : p z = t) :
        T.positive (s t (q z) • o) p z := by
      subst t
      exact hp z ht

    -- Signed trace formula needs finiteness; this follows from local charts and compactness.
    have hf : (p ⁻¹' {t}).Finite := by
      apply (prop {t} isCompact_singleton).finite
      rw [isDiscrete_iff_forall_mem_exists_isOpen]
      intro z hz
      obtain ⟨U, op, zu, emb⟩ := T.chart (pos z hz)
      refine ⟨U, op, subset_antisymm ?_ (singleton_subset_iff.mpr ⟨zu, hz⟩)⟩
      rintro w ⟨wu, hw⟩
      exact congrArg Subtype.val (emb.injective (a₁ := ⟨w, wu⟩) (a₂ := ⟨z, zu⟩)
        ((show p w = t from hw).trans (show p z = t from hz).symm))

    have range : q '' (p ⁻¹' {t}) = k t := by
      ext
      simp [p, q]
    have ft : (k t).Finite := range ▸ hf.image q
    refine ⟨ft, ?_⟩
    rw [T.tr_signed p o t (fun z => s t (q z)) hf pos,
      finsum_mem_eq_finite_toFinset_sum _ ft, Int.cast_sum]
    refine Finset.sum_bij (fun z _ => q z) ?_ ?_ ?_ (by simp)
    · intro z hz
      have hz : p z = t := hf.mem_toFinset.mp hz
      exact ft.mem_toFinset.mpr (hz ▸ z.2)
    · intro z hz w hw eq
      have hz : p z = t := hf.mem_toFinset.mp hz
      have hw : p w = t := hf.mem_toFinset.mp hw
      exact Subtype.ext (Prod.ext (hz.trans hw.symm) eq)
    · intro x hx
      exact ⟨⟨(t, x), ft.mem_toFinset.mp hx⟩, hf.mem_toFinset.mpr rfl, rfl⟩

  -- The two Thom representatives differ by a coboundary supported over [0,1].
  obtain ⟨b, hb, db⟩ := (thom_move o 0 1).pull p
  have c : IsCompact (segment ℝ (0 : ℝ) 1) := by
    rw [segment_eq_Icc zero_le_one]
    exact isCompact_Icc
  have h := T.tr_d (a := b) ((prop _ c).of_isClosed_subset (isClosed_supp _) hb)
  obtain ⟨hf, h0⟩ := count 0 (.inl rfl)
  rw [db, map_sub, h0, (count 1 (.inr rfl)).2, sub_eq_zero] at h
  exact ⟨hf, Int.cast_injective h⟩

end Graph

section Fold

-- Smooth map into [0,1], with only critical points 0 and 1.
def foldTime (t : ℝ) := t ^ 2 / (t ^ 2 + (1 - t) ^ 2)

private theorem den (t : ℝ) : 0 < t ^ 2 + (1 - t) ^ 2 := by
  nlinarith [sq_nonneg (t - 1 / 2)]

lemma foldTime_mem (t : ℝ) : foldTime t ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (sq_nonneg _) (den t).le, (div_le_one (den t)).mpr
    (le_add_of_nonneg_right (sq_nonneg _))⟩

@[local simp] lemma foldTime_zero : foldTime 0 = 0 := by simp [foldTime]
@[local simp] lemma foldTime_one : foldTime 1 = 1 := by simp [foldTime]

lemma foldTime_contDiff : ContDiff ℝ ∞ foldTime :=
  (contDiff_id.pow 2).div ((contDiff_id.pow 2).add
    ((contDiff_const.sub contDiff_id).pow 2)) (fun t => (den t).ne')

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma total_surj_of_vertical
    (f : ℝ → X → Y) (t : ℝ) (x : X)
    (sm : ContDiffAt ℝ ∞ (uncurry f) (t, x))
    (hv : Surjective (fderiv ℝ (f t) x)) :
    Surjective (fderiv ℝ (uncurry f) (t, x)) := by
  let g : X → ℝ × X := fun y => (t, y)
  have dg : DifferentiableAt ℝ g x :=
    (differentiableAt_const _).prodMk differentiableAt_id
  change Surjective (fderiv ℝ (uncurry f ∘ g) x) at hv
  rw [fderiv_comp x (sm.differentiableAt (by simp)) dg] at hv
  exact Surjective.of_comp (g := fderiv ℝ g x) hv

-- Total regularity survives pullback to ℝ, using vertical regularity at the endpoints.
lemma foldTime_surjective (f : ℝ → X → Y) (t : ℝ) (x : X)
    (sm : ContDiffAt ℝ ∞ (uncurry f) (foldTime t, x))
    (ht : Surjective (fderiv ℝ (uncurry f) (foldTime t, x)))
    (hv : foldTime t = 0 ∨ foldTime t = 1 → Surjective (fderiv ℝ (f (foldTime t)) x)) :
    ContDiffAt ℝ ∞ (uncurry (f ∘ foldTime)) (t, x) ∧
    Surjective (fderiv ℝ (uncurry (f ∘ foldTime)) (t, x)) := by
  have smg : ContDiffAt ℝ ∞ (uncurry (f ∘ foldTime)) (t, x) :=
    sm.comp (g := uncurry f) (t, x)
      ((foldTime_contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
  refine ⟨smg, ?_⟩
  by_cases h : t = 0 ∨ t = 1
  · exact total_surj_of_vertical _ _ _ smg (hv (by rcases h with rfl | rfl <;> simp))
  push Not at h
  let c := 2 * t * (1 - t) / (t ^ 2 + (1 - t) ^ 2) ^ 2
  have cn : c ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h.1)
      (sub_ne_zero.mpr (Ne.symm h.2))) (pow_ne_zero _ (den t).ne')
  have hc : HasDerivAt foldTime c t := by
    have p := (hasDerivAt_id' t).pow 2
    convert! p.div (p.add (((hasDerivAt_id' t).const_sub 1).pow 2)) (den t).ne' using 1
    simp [c]
    ring

  have hmap := hc.hasFDerivAt.prodMap (t, x) (hasFDerivAt_id x)
  change Surjective (fderiv ℝ (uncurry f ∘ Prod.map foldTime id) _)
  rw [((sm.differentiableAt (by simp)).hasFDerivAt.comp (t, x) hmap).fderiv]
  refine ht.comp ?_
  rintro ⟨r, y⟩
  refine ⟨(r / c, y), ?_⟩
  simp [cn]

end Fold

open Yamabe.Gauge Yamabe.Manifolds Yamabe.Fredholm

variable {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace X] [CompleteSpace Y]
  {a : AffineAction G X} {b : SmoothRepresentation G Y}

-- Invariance along paths when already extended to ℝ.
private theorem result
    {f : ℝ → X → Y} {K : ℝ → Set X} {o : ∀ t, OrientationField a (f t)}
    (h : ∀ t, OrientedFamilyAt a b f K o t)
    (ht : ∀ t, ∀ x ∈ K t,
      ContDiffAt ℝ ∞ (uncurry f) (t, x) ∧
      Surjective (fderiv ℝ (uncurry f) (t, x)))
    (he : ∀ t, t = 0 ∨ t = 1 → RegularZero (f t) (K t)) :
    (a.orbitProjection '' K 0).Finite ∧
    signedCount a (f 0) (K 0) (o 0) = signedCount a (f 1) (K 1) (o 1) := by
  have ha := (h 0).aGood
  let k t := a.orbitProjection '' K t
  let M := Graph k
  let i : M → ℝ × a.OrbitSpace := (↑)
  have mem {t : ℝ} {x : X} (hx : (t, a.orbitProjection x) ∈ range i) : x ∈ K t := by
    have : a.orbitProjection x ∈ k t := by
      obtain ⟨m, hm⟩ := hx
      have := m.2
      change (i m).2 ∈ k (i m).1 at this
      rwa [hm] at this
    rw [← (h t).stable.preimage_image]
    exact this

  -- The zero-set graph inherits an oriented atlas. Orientation-continuity and
  -- index are carried by h.sound; total regularity comes from ht.
  have ho : OrientedFamily a b f 0 i o := by
    refine {
      aGood := ha
      bGood := (h 0).bGood
      equiv := fun t => (h t).equiv
      embedding := IsEmbedding.subtypeVal
      reg := ?_
      plim := fun m x hx => ((h _).sound x (mem hx)).self_of_nhds.plim
      respects := fun m x hx => ((h _).sound x (mem hx)).self_of_nhds.respects }
    intro m x hx
    have mx := mem hx
    obtain ⟨sm, tr⟩ := ht _ x mx
    have snd := ((h _).sound x mx).self_of_nhds
    refine ⟨(h _).zero _ mx, (h _).free _ mx, sm, snd.fredholm, snd.index, tr, ?_⟩
    filter_upwards [(h _).isol_joint _ mx] with z hz
    exact fun h0 => ⟨⟨_, z.2, hz h0, rfl⟩, rfl⟩
  let oR : LinearOrientation ℝ := LinearOrientation.pos _
  let s t (x : a.OrbitSpace) : ℤˣ :=
    (linearization a (f t) x.out).crossSign (o t x.out)
  have := ha.metrizableSpace
  refine graph_count k (ho.atlas oR (by simp))
    (fun _ hK => UpperCompact.compact_graph hK (fun t _ => (h t).upper)) oR s ?_
  -- At the endpoints the signed time projection is an oriented chart.
  intro z hz
  have hz' : i z = ((i z).1, a.orbitProjection (i z).2.out) :=
    Prod.ext rfl (Quotient.out_eq _).symm
  exact ho.positive_proj oR (by simp) rfl hz' (he _ hz _ (mem ⟨z, hz'⟩))

public theorem valid_finite
    {f : X → Y} {K : Set X} {o : OrientationField a f}
    (h : OrientedEquation a b f K o) (hr : RegularZero f K) :
    (a.orbitProjection '' K).Finite := by
  have rr := result (fun t : ℝ => h.const t) (by
    intro t x hx
    have sx := (h.soundAt hx).sm
    have su : ContDiffAt ℝ ∞ (uncurry (fun _ : ℝ => f)) (t, x) :=
      sx.comp (t, x) contDiffAt_snd
    exact ⟨su, total_surj_of_vertical _ _ _ su (hr x hx)⟩)
    (fun _ _ => hr)
  exact rr.1

public theorem count_eq
    {f : ℝ → X → Y} {K : ℝ → Set X} {o : ∀ t, OrientationField a (f t)}
    (h : SmoothPath a b f K o)
    (ht : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K t,
      Surjective (fderiv ℝ (Function.uncurry f) (t, x)))
    (h0 : RegularZero (f 0) (K 0)) (h1 : RegularZero (f 1) (K 1)) :
    signedCount a (f 0) (K 0) (o 0) = signedCount a (f 1) (K 1) (o 1) := by
  have rr := result (f := f ∘ foldTime) (K := K ∘ foldTime) (o := fun t => o (foldTime t))
    (fun t => (h.fam (foldTime_mem t)).comp foldTime_contDiff.continuous)
    (by
      intro t x hx
      apply foldTime_surjective f t x
        (h.smooth _ (foldTime_mem t) x hx).self_of_nhds
        (ht _ (foldTime_mem t) x hx)
      intro e
      change x ∈ K (foldTime t) at hx
      rcases e with e | e
      · rw [e] at hx ⊢
        exact h0 x hx
      · rw [e] at hx ⊢
        exact h1 x hx)
    (by rintro t (rfl | rfl) <;> simp [foldTime_zero, foldTime_one, h0, h1])
  let c t := signedCount a (f t) (K t) (o t)
  have H : c (foldTime 0) = c (foldTime 1) := rr.2
  rw [foldTime_zero, foldTime_one] at H
  exact H

end Yamabe.Degree.PathInvariance

end

end OAI
