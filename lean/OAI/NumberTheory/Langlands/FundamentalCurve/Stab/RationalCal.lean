module

public import OAI.NumberTheory.Langlands.Stabilizers
import OAI.NumberTheory.Langlands.ClosureHom.Coset
import OAI.NumberTheory.Langlands.Place.Prolongation
import OAI.NumberTheory.Langlands.AbsGal.Unique
import OAI.NumberTheory.Langlands.FinPlace.Residue
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import OAI.NumberTheory.Langlands.LocalWeil.Dense

/-!
# From rational calibration to field orbits

Here is an abstract form of a part of fc:orb:stabilizers: given
compact open orbits indexed by rational places, and that stabilizers lift
the local Weil image at a suitable prolongation, construct labels and
all Weil projections.

The criterion on the lifted image will in turn follow by finite levels.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Stab

open Langlands

open Langlands.LocalWeil _root_.NumberField

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    {X : Type} [TopologicalSpace X] [MulAction (TimeGroup K) X]

/-- The graph criterion at a point. -/
@[expose] public def Calibrates (x : X) {p : Place ℚ} (g : ClosureHom ℚ p.Comp) : Prop :=
  ∀ (t : Multiplicative ℝ) (σ : AbsGal ℚ),
    (∃ z, z • x = x ∧ z.1 = t ∧ TimeGroup.gal K z = σ) ↔
    (∃ w, ntime _ w = t ∧ g.galMap (toGalois _ w) = σ)

/-- Inputs. -/
public structure Rational (r : X → Place ℚ) : Prop where
  surj : Function.Surjective r
  orbit (x y) : r x = r y ↔ ∃ z : TimeGroup K, z • x = y
  openOrbit (x : X) : IsOpenMap (fun z : TimeGroup K => z • x)
  compact (p) : IsCompact {x | r x = p}
  loc (x) : ∃ g : ClosureHom ℚ (r x).Comp, Calibrates K x g

variable {K}
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

public lemma time_iff (v : Place F) (t : Multiplicative ℝ) :
    t.toAdd ∈ v.times ↔ ∃ w, ntime v.Comp w = t := by
  cases v with
  | infinite v =>
    exact ⟨fun _ => (exists_toGalois_ntime_arch 1 t).imp (fun _ => And.right), fun _ => trivial⟩
  | finite v =>
    constructor
    · rintro ⟨n, hn⟩
      obtain ⟨w, hw⟩ := surjective_degree v.Comp (.ofAdd n)
      refine ⟨w, Multiplicative.toAdd.injective ?_⟩
      rw [ntime_apply_na, hw, v.resCard_comp, ← hn]
      exact (zsmul_eq_mul ..).symm
    · rintro ⟨w, rfl⟩
      rw [ntime_apply_na, v.resCard_comp]
      exact ⟨_, zsmul_eq_mul ..⟩

lemma exists_ne_one (p : Place ℚ) : ∃ w, toGalois p.Comp w ≠ 1 := by
  cases p with
  | finite v =>
    obtain ⟨w, hw⟩ := surjective_degree v.Comp (.ofAdd 1)
    refine ⟨w, fun h => ?_⟩
    have : w = 1 := injective_toGalois _ (by simpa using h)
    rw [this, map_one] at hw
    exact zero_ne_one (α := ℤ) (congrArg Multiplicative.toAdd hw)
  | infinite v =>
    obtain ⟨w, hw⟩ := surjective_toGalois_arch v.Comp (AbsGal.archConj _)
    refine ⟨w, hw ▸ ?_⟩
    apply AbsGal.archConj_ne_one
    apply absDegree_eq_one_of_dense
    change DenseRange (Rat.castHom _)
    rw [Subsingleton.elim (Rat.castHom _) (algebraMap ℚ v.Comp)]
    exact v.toPlace.denseRange

omit [TopologicalSpace X] in
public theorem Calibrates.unique {x : X} {p : Place ℚ} {g : ClosureHom ℚ p.Comp}
    (h : Calibrates K x g)
    {b : AbsoluteValue (AlgClosure ℚ) ℝ} {v : Place ℚ}
    (hb : ∀ r, b (algebraMap ℚ _ r) = v.abv r)
    (stable : ∀ z, z • x = x → ∀ a, b (TimeGroup.gal K z a) = b a)
    (a) : b a = ‖g.bar a‖ := by
  have hb' : g.base = algebraMap ℚ _ := Subsingleton.elim ..
  have hd : DenseRange g.base := by rw [hb']; exact p.denseRange
  obtain ⟨w, hn⟩ := exists_ne_one p
  obtain ⟨z, hz, -, he⟩ := (h ..).mpr ⟨w, rfl, rfl⟩
  have hn' : TimeGroup.gal K z ≠ 1 := by
    rw [he, Ne, ← map_one g.galMap, (g.galMap_injective_of_denseRange hd).eq_iff]
    exact hn
  suffices b = (NormedField.toAbsoluteValue _).comp g.bar.injective from DFunLike.congr_fun this a
  refine AbsGal.abv_unique hn' (w := p) hb ?_ (stable z hz) ?_
  · intro r
    change ‖g.bar _‖ = _
    rw [g.commutes, hb', norm_algebraMap'', p.norm_algebraMap]
  · exact ((g.mem_range_galMap_iff_norm hd _).mp ⟨_,he.symm⟩)

namespace Rational
variable {r : X → Place ℚ} (h : Rational K r)

def g (x : X) := (h.loc x).choose

lemma cal (x : X) : Calibrates K x (h.g x) := (h.loc x).choose_spec

lemma base (x : X) : (h.g x).base = algebraMap ℚ (r x).Comp := Subsingleton.elim ..

lemma dense (x : X) : DenseRange (h.g x).base := by
  rw [h.base]; exact (r x).denseRange

def abv (x : X) : AbsoluteValue (AlgClosure ℚ) ℝ :=
  (NormedField.toAbsoluteValue _).comp (h.g x).bar.injective

lemma abv_eq (x : X) (a) : h.abv x a = ‖(h.g x).bar a‖ := rfl

lemma abv_rat (x : X) (a) : h.abv x (algebraMap ℚ _ a) = (r x).abv a := by
  rw [h.abv_eq, (h.g x).commutes, h.base, norm_algebraMap'', (r x).norm_algebraMap]

lemma stable (x : X) (z) (hz : z • x = x) (a) :
    h.abv x (TimeGroup.gal K z a) = h.abv x a := by
  obtain ⟨w, -, hw⟩ := (h.cal x ..).mp ⟨z, hz, rfl, rfl⟩
  exact ((h.g x).mem_range_galMap_iff_norm (h.dense x) _).mp ⟨_, hw⟩ a

lemma smul (z) (x : X) (a) :
    h.abv (z • x) (TimeGroup.gal K z a) = h.abv x a := by
  let b := (h.abv (z • x)).comp
    (TimeGroup.gal K z).toRingEquiv.toRingHom.injective
  refine (h.cal x).unique (v := r (z • x)) (b := b) ?_ ?_ a
  · intro t
    change h.abv _ (TimeGroup.gal K z _) = _
    rw [(TimeGroup.gal K z).commutes, h.abv_rat]
  · intro y hy t
    change h.abv _ (TimeGroup.gal K z _) = _
    rw [← AlgEquiv.mul_apply, ← map_mul, show z * y = z * y * z⁻¹ * z by group,
      map_mul, AlgEquiv.mul_apply]
    exact h.stable _ _ (by rw [mul_smul, inv_smul_smul, mul_smul, hy]) _

def place (x : X) := ι.locPlace (h.g x) 1

lemma abv_place (x : X) (a) :
    (h.place ι x).abv a = h.abv x (ι.emb ι.finite a) := by
  rw [place, ClosureHom.abv_locPlace, ClosureHom.locEmb_apply]; rfl

lemma restrict_place (x : X) : (h.place ι x).restrict ι.base = r x := by
  rw [place, ClosureHom.restrict_locPlace, h.base, Place.ofLocal_comp]

lemma inv_place (z) (x : X) :
    h.place ι (z⁻¹ • x) = ι.locPlace (h.g x) (TimeGroup.gal K z) := by
  refine Place.ext fun a => ?_
  rw [h.abv_place, ← h.smul z, smul_inv_smul, ClosureHom.abv_locPlace,
    ClosureHom.locEmb_apply]; rfl

lemma surjective : Function.Surjective (h.place ι) := by
  intro v
  obtain ⟨x, hx⟩ := h.surj (v.restrict ι.base)
  obtain ⟨σ, hσ⟩ := ι.exists_locPlace (h.g x) (h.dense x) v
    (by rw [h.base, Place.ofLocal_comp, hx])
  obtain ⟨z, rfl⟩ := TimeGroup.gal_surjective K σ
  exact ⟨_, (h.inv_place ..).trans hσ⟩

lemma place_eq (x y : X) :
    h.place ι x = h.place ι y ↔ ∃ z, ZF.subtype K ι z • x = y := by
  constructor
  · intro e
    obtain ⟨z, hz⟩ := (h.orbit y x).mp (by rw [← h.restrict_place ι y, ← h.restrict_place ι x, e])
    rw [← inv_smul_eq_iff.mpr hz.symm, h.inv_place, place] at e
    obtain ⟨τ, σ, he⟩ := (ι.locPlace_eq_iff _ (h.dense x)).mp e
    rw [mul_one] at he
    have ho := (ι.isOpen_range ι.finite).preimage
      (continuous_const (y := (TimeGroup.gal K z)⁻¹) |>.mul (h.g x).galMap.continuous)
    obtain ⟨w, hw⟩ := (denseRange_toGalois _).exists_mem_open ho
      ⟨τ, σ, (inv_mul_eq_iff_eq_mul.mpr he).symm⟩
    obtain ⟨u, hu, -, hg⟩ := (h.cal x ..).mpr ⟨w, rfl, rfl⟩
    have hk : (z⁻¹ * u).2 ∈ KF K ι := by
      rw [mem_KF]
      change TimeGroup.gal K (z⁻¹ * u) ∈ _
      rw [map_mul, map_inv, hg]
      exact hw
    refine ⟨((z⁻¹ * u).1, ⟨_, hk⟩), ?_⟩
    change (z⁻¹ * u) • x = y
    rw [mul_smul, hu, inv_smul_eq_iff, hz]
  · rintro ⟨z, hz⟩
    rw [← inv_smul_eq_iff.mpr hz.symm, h.inv_place, ← ZF.galMap_gal]
    exact ι.locPlace_congr _ (t := 1) (σ := ZF.gal K ι z) (by simp)

lemma isOpen (v) : IsOpen {x | h.place ι x = v} := by
  obtain ⟨x, rfl⟩ := h.surjective ι v
  have : {y | h.place ι y = h.place ι x} =
      Set.range ((fun z => z • x) ∘ ZF.subtype K ι) :=
    Set.ext fun y => eq_comm.trans (h.place_eq ..)
  rw [this]
  exact ((h.openOrbit x).comp (ZF.subtype_isOpenEmbedding K ι).isOpenMap).isOpen_range

lemma isCompact (v) : IsCompact {x | h.place ι x = v} := by
  refine (h.compact (v.restrict ι.base)).of_isClosed_subset ?_
    (by rintro x (rfl : h.place ι _ = _); exact (h.restrict_place ι x).symm)
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  exact ⟨_, fun y hy he => hx (Eq.trans (Eq.symm hy) he), h.isOpen ι (h.place ι x), rfl⟩

lemma loc_exists (x : X) :
    ∃ l : ClosureHom F (h.place ι x).Comp, l.base = algebraMap F _ ∧
      ∀ a, h.abv x a = ‖l.bar (ι.bar a)‖ := by
  let j := (ι.barEquiv ι.finite).symm.toRingHom
  obtain ⟨l, hl, he⟩ := (h.place ι x).exists_loc ((h.abv x).comp j.injective)
    (fun a => (h.abv_place ι x a).symm)
  refine ⟨l, hl, fun a => ?_⟩
  rw [he]
  change _ = h.abv x ((ι.barEquiv ι.finite).symm (ι.bar a))
  rw [ClosureHom.barEquiv_symm_bar]

lemma square {x : X} {v : Place F} (hv : h.place ι x = v)
    (l : ClosureHom F v.Comp) (he : ∀ a, h.abv x a = ‖l.bar (ι.bar a)‖) :
    ∃ j : ClosureHom (r x).Comp v.Comp, Continuous j.base ∧ j.comp (h.g x) = l.comp ι := by
  have hr : v.restrict ι.base = r x := hv ▸ h.restrict_place ι x
  let b := Place.mapBar _ hr
  have hb : Continuous b.base := (Place.mapBar_isometry _ hr).continuous
  obtain ⟨σ, hσ⟩ := (b.comp (h.g x)).exists_auto (l.comp ι) (Subsingleton.elim ..)
  have hs : σ ∈ Set.range (h.g x).galMap := by
    rw [(h.g x).mem_range_galMap_iff_norm (h.dense x)]
    intro a
    rw [← h.abv_eq x a, he, show l.bar (ι.bar a) = (l.comp ι).bar a from rfl, ← hσ]
    exact ((b.isometry_bar hb).norm_map_of_map_zero (map_zero _) _).symm
  obtain ⟨τ, rfl⟩ := hs
  refine ⟨b.comp (.auto τ), hb, ?_⟩
  rw [ClosureHom.comp_assoc, ClosureHom.auto_comp, ← ClosureHom.comp_assoc, hσ]

lemma field {x : X} {v : Place F} (hv : h.place ι x = v)
    (l : ClosureHom F v.Comp) (he : ∀ a, h.abv x a = ‖l.bar (ι.bar a)‖)
    (τ : AbsGal v.Comp) (t) :
    (∃ z, ZF.subtype K ι z • x = x ∧ z.1 = t ∧ ZF.gal K ι z = l.galMap τ) ↔
    (∃ w, ntime _ w = t ∧ toGalois _ w = τ) := by
  obtain ⟨j, hj, hsq⟩ := h.square ι hv l he
  have hτ : (h.g x).galMap (j.galMap τ) = ι.galMap (l.galMap τ) := by
    rw [← ClosureHom.comp_galMap_apply, hsq, ClosureHom.comp_galMap_apply]
  constructor
  · rintro ⟨z, hz, rfl, hg⟩
    obtain ⟨w, ht, hw⟩ := (h.cal x ..).mp ⟨_, hz, rfl, rfl⟩
    rw [← ZF.galMap_gal, hg, ← hτ, ((h.g x).galMap_injective_of_denseRange
      (h.dense x)).eq_iff] at hw
    have hm : w ∈ (map j hj).range := by
      rw [range_map]
      exact ⟨τ, hw.symm⟩
    obtain ⟨w', rfl⟩ := (show w ∈ Set.range (map j hj) from hm)
    rw [ntime_map] at ht
    rw [toGalois_map] at hw
    exact ⟨w', ht, j.injective_galMap (j.base.finite_of_continuous_local hj) hw⟩
  · rintro ⟨w, rfl, rfl⟩
    obtain ⟨z, hz, ht, hg⟩ := (h.cal x ..).mpr ⟨map j hj w, ntime_map .., rfl⟩
    rw [toGalois_map, hτ] at hg
    have hk : z.2 ∈ KF K ι := (mem_KF ..).mpr ⟨_, hg.symm⟩
    refine ⟨(z.1, ⟨_, hk⟩), hz, ht, (ι.injective_galMap ι.finite) ?_⟩
    rw [ZF.galMap_gal]; exact hg

def labels : PlaceLabels K X where
  abv := h.abv
  place ι := h.place ι
  equivariant := h.smul
  label ι := {
    surjective := h.surjective ι
    compact := h.isCompact ι
    isOpen := h.isOpen ι
    orbit := h.place_eq ι
    compatible := by
      intro x a b hb
      rw [h.abv_place, show ι.emb ι.finite a = b by
        apply ι.bar.injective; rw [ClosureHom.bar_emb, hb]]
    time := by
      intro x t
      refine (time_iff (h.place ι x) (.ofAdd t)).trans ?_
      obtain ⟨l, hl, he⟩ := h.loc_exists ι x
      constructor
      · rintro ⟨w, hw⟩
        obtain ⟨z, hz, ht, -⟩ := (h.field ι rfl l he ..).mpr ⟨w, hw, rfl⟩
        exact ⟨z, hz, congrArg Multiplicative.toAdd ht⟩
      · rintro ⟨z, hz, rfl⟩
        have hd : DenseRange l.base := hl ▸ (h.place ι x).denseRange
        have hm : ZF.gal K ι z ∈ Set.range l.galMap := by
          rw [l.mem_range_galMap_iff_norm hd]
          intro r
          obtain ⟨a, rfl⟩ := (ι.bijective_bar ι.finite).surjective r
          rw [← ι.bar_galMap, ZF.galMap_gal, ← he, ← he, h.stable x _ hz]
        obtain ⟨τ, hτ⟩ := hm
        exact ((h.field ι rfl l he ..).mp ⟨z, hz, rfl, hτ.symm⟩).imp fun _ => And.left
  }

public theorem produces [T2Space X] [ContinuousSMul (TimeGroup K) X]
    (h : Rational K r) : ∃ l : PlaceLabels K X, l.Projects := by
  refine ⟨h.labels, ?_⟩
  let := h.labels.stabilizers
  constructor
  intro F _ _ ι v P
  have H := h.field ι (x := P.pt) P.place P.loc P.abv
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    obtain ⟨w, ht, hg⟩ := (H ..).mp ⟨z, z.property, rfl, (P.galMap_toGal z).symm⟩
    exact ⟨w, Prod.ext hg ht⟩
  · rintro _ ⟨w, rfl⟩
    obtain ⟨z, hz, ht, hg⟩ := (H ..).mpr ⟨w, rfl, rfl⟩
    exact ⟨⟨z, hz⟩, Prod.ext
      (P.galMap_loc_injective ((P.galMap_toGal _).trans hg)) ht⟩

end Rational

end OAI.NumberTheory.Langlands.FundamentalCurve.Stab
