module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Labels.RecoveryInput

import OAI.NumberTheory.Langlands.ImaginaryQuadratic
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.Basic
import OAI.NumberTheory.Langlands.ExteriorSpectra

/-!
# Recovery by detection and exterior powers

Here we assume the inputs of `RecoveryInput`. After passing to an enlarged
base field, the detection lemma applies to recover minima; then we recover
the full polygons by applying this to exterior powers.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Labels

open ArithmeticGeometry.Langlands Extensions

open Multiset _root_.NumberField _root_.Filter

variable {p : ℕ} [Fact p.Prime]
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]

local notation "Rep(" L ")" => FRep (QpBar p) (AbsGal L)

lemma card_slopes (X : Rep(F)) (v : FinPlace F) (t : Test p) :
    (slopes X v t).card = X.dim := by
  rw [slopes, card_map, FRep.aFrobRoots, FRep.card_roots]

lemma slopes_tensor (X Y : Rep(F)) (v : FinPlace F) (t : Test p) :
    slopes (X.tensor Y) v t = (slopes X v t).crossSum (slopes Y v t) := by
  rw [slopes, FRep.aFrobRoots, FRep.roots_tensor]
  exact map_log_tensor _ (fun _ _ ↦ padSlope_mul _ _) (X.zero_notMem_roots _) (Y.zero_notMem_roots _)

lemma slopes_exterior (X : Rep(F)) (m) (v : FinPlace F) (t : Test p) :
    slopes (X.exterior m) v t = (slopes X v t).exteriorSum m := by
  rw [slopes, FRep.aFrobRoots, FRep.roots_exterior]
  exact map_log_exterior _ (fun _ _ ↦ padSlope_mul _ _) (X.zero_notMem_roots _) _


lemma slopes_ext (i : F →+* K) {X : Rep(F)} {Y : Rep(K)}
    (h : ∀ᶠ w in splitGenericPlaces K, Y.aFrobRoots w = X.aFrobRoots (w.restrict i)) :
    ∀ᶠ w in splitGenericPlaces K, slopes Y w = slopes X (w.restrict i) := by
  filter_upwards [h, eventually_split_splitGenericPlaces] with w he hs
  funext t
  rw [slopes, slopes, he, hs.q_eq_p, (hs.restrict i).q_eq_p, FinPlace.p_restrict]

variable [PeriodRings] [RecoveryInput]

private lemma lower {X : Rep(F)} (hg : X.Geometric) (hd : 0 < X.dim)
    (h : ∀ τ, 0 ≤ (X.ht τ).firstStat) :
    ∀ᶠ v in splitGenericPlaces F, ∀ t, v.p = t.q → 0 ≤ (slopes X v t).firstStat := by
  have he : X.Effective := fun τ _ hi ↦ (h τ).trans (firstStat_le hi)
  filter_upwards [(RecoveryInput.laws hg).integral he] with v hi t _
  have hm := firstStat_mem (s := slopes X v t) (by rwa [card_slopes])
  obtain ⟨x, hx, e⟩ := mem_map.mp hm
  exact (padSlope_nonneg_of_integer v t.P (hi x hx)).trans_eq e

private noncomputable def geoFamily :
    Family p F { X : Rep(F) // X.Geometric ∧ 0 < X.dim } where
  ht X τ := (X.1.ht τ).firstStat
  slope X v t := (slopes X.1 v t).firstStat

  add := by
    rintro ⟨X, hx, dx⟩ ⟨Y, hy, dy⟩
    have lx := RecoveryInput.laws hx
    have ly := RecoveryInput.laws hy
    obtain ⟨hz, ht⟩ := lx.tensor hy
    refine ⟨⟨X.tensor Y, hz, by rw [FRep.dim_tensor]; exact mul_pos dx dy⟩, ?_ , ?_⟩
    · intro τ
      dsimp only
      rw [ht]
      exact firstStat_crossSum (by rwa [lx.card]) (by rwa [ly.card])
    · exact Eventually.of_forall fun v t _ ↦ by
        dsimp only
        rw [slopes_tensor]
        exact firstStat_crossSum (by rwa [card_slopes]) (by rwa [card_slopes])
  conj := by
    rintro ⟨X, hx, dx⟩ g
    obtain ⟨Y, hy, dy, ht, he⟩ := (RecoveryInput.laws hx).extension g.toRingHom
    exact ⟨⟨Y, hy, by rwa [dy]⟩, fun τ ↦ congrArg _ (ht τ),
      (slopes_ext _ he).mono fun _ h t _ ↦ congrArg _ (congrFun h t)⟩
  line hf := by
    obtain ⟨X, hx, dx, ht, hs⟩ := RecoveryInput.line hf
    exact ⟨⟨X, hx, by rw [dx]; exact Nat.zero_lt_one⟩,
      funext fun τ ↦ (congrArg firstStat (ht τ)).trans (firstStat_singleton _),
      hs.mono fun _ h t et τ ht ↦
        (congrArg firstStat (h t et τ ht)).trans (firstStat_singleton _)⟩
  nonneg X := lower X.2.1 X.2.2
  attain := by
    rintro ⟨X, hx, dx⟩ h ⟨τ, hz⟩
    have lx := RecoveryInput.laws hx
    have he : X.Effective := fun σ _ hi ↦ (h σ).trans (firstStat_le hi)
    have hz' : 0 ∈ X.ht τ := hz ▸ firstStat_mem (by rwa [lx.card])
    filter_upwards [lx.attain he hz', lower hx dx h] with v ha hb
    obtain ⟨t, et, ht⟩ := ha
    exact ⟨t, et, (firstStat_le ht).antisymm (hb t et)⟩


private def Minima (X : Rep(F)) (τ : F →+* QpBar p) : Prop :=
  ∀ᶠ v in splitGenericPlaces F, ∀ t : Test p, v.p = t.q → τ ∈ v.labelFiber t.P →
    (slopes X v t).firstStat = (X.ht τ).firstStat

omit [RecoveryInput] in
private lemma descend (i : F →+* K) {X : Rep(F)} {Y : Rep(K)}
    (ht : ∀ σ, Y.ht σ = X.ht (σ.comp i))
    (he : ∀ᶠ w in splitGenericPlaces K, Y.aFrobRoots w = X.aFrobRoots (w.restrict i))
    (hy : ∀ σ, Minima Y σ) (τ) :
    Minima X τ := by
  obtain ⟨σ, rfl⟩ := exists_extension_emb i τ
  rw [Minima, eventually_splitGenericPlaces_iff]
  filter_upwards [eventually_splitGenericPlaces_iff.mp (hy σ),
    eventually_splitGenericPlaces_iff.mp (slopes_ext i he)] with q hm hs v hv t et hτ
  obtain ⟨w, ew, hσ⟩ := FinPlace.exists_mem_labelFiber t.P σ
  have hw : w.p = t.q := Subtype.ext ew
  have eq := hw.trans (et.symm.trans hv)
  have ev : v = w.restrict i := FinPlace.eq_of_mem_labelFiber hτ
    (FinPlace.comp_mem_labelFiber i hσ)
  rw [ev, ← hs w eq, hm w eq t hw hσ, ht]


variable [splitGeneric.NeBot]

private lemma minima_rational {M : Type} [Field M] [NumberField M] [IsCMField M]
    [IsGalois ℚ F] (im : M →+* F)
    {ι : AlgClosure ℚ →+* QpBar p} {D : IntermediateField ℚ (AlgClosure ℚ)} (j : D →+* F)
    {X : Rep(F)} (hx : X.Geometric) (dx : 0 < X.dim)
    (hr : ∀ᶠ v in splitGenericPlaces F, RootsOver ι D (X.aFrobRoots v))
    (τ : F →+* QpBar p) :
    Minima X τ := by
  refine geoFamily.recover im ⟨X, hx, dx⟩ ?_ τ
  filter_upwards [hr, (RecoveryInput.laws hx).cm, eventually_split_splitGenericPlaces] with v hr' hm hs
  rintro ⟨q, P⟩ ⟨q', Q⟩ et eu
  change v.p = q at et
  change v.p = q' at eu
  subst q q'
  intro σ hσ μ hμ he
  exact congrArg firstStat (hr'.slopes_eq_cm j hm hs rfl hσ hμ he)



private lemma minima {X : Rep(F)} (hx : X.Geometric) (dx : 0 < X.dim)
    (τ : F →+* QpBar p) :
    Minima X τ := by
  let ι : AlgClosure ℚ →+* QpBar p := (IsAlgClosed.lift (R := ℚ)).toRingHom
  obtain ⟨D, _, hr⟩ := (RecoveryInput.laws hx).field ι
  obtain ⟨M, _, _, -⟩ := exists_split_imaginary_quadratic p D
  let : NumberField D := {}
  let : NumberField M := {}
  obtain ⟨L, _, _, -, ⟨d⟩, ⟨m⟩⟩ := exists_galois_enlargement D M
  obtain ⟨K, _, _, _, ⟨i⟩, ⟨j⟩⟩ := exists_galois_enlargement F L
  obtain ⟨Y, hy, dy, ht, he⟩ := (RecoveryInput.laws hx).extension i
  refine descend i ht he (minima_rational (ι := ι) (j.comp m) (j.comp d) hy (dy ▸ dx) ?_) τ
  filter_upwards [he, (tendsto_splitGenericPlaces_restrict i).eventually hr] with w e h
  rwa [e]


private lemma lows {X : Rep(F)} (hx : X.Geometric)
    (τ : F →+* QpBar p) (m : ℕ) (hm : m ≤ X.dim) :
    ∀ᶠ v in splitGenericPlaces F, ∀ t : Test p, v.p = t.q → τ ∈ v.labelFiber t.P →
      (slopes X v t).lowSum m = ((X.ht τ).map Int.cast).lowSum m := by
  obtain ⟨hy, e⟩ := (RecoveryInput.laws hx).exterior m
  have dy : 0 < (X.exterior m).dim := by
    rw [FRep.dim_exterior]
    exact Nat.choose_pos hm
  apply (minima hy dy τ).mono
  intro v hv t et ht
  specialize hv t et ht
  rw [slopes_exterior, e, firstStat_exteriorSum (by rwa [card_slopes]),
    firstStat_exteriorSum (by rwa [(RecoveryInput.laws hx).card])] at hv
  exact hv.trans (lowSum_map (Int.castAddHom ℝ) Int.cast_mono _ _).symm

lemma recovery {X : Rep(F)} (hx : X.Geometric) :
    ∀ᶠ v in splitGenericPlaces F, ∀ τ t, v.p = t.q → τ ∈ v.labelFiber t.P →
      slopes X v t = (X.ht τ).map Int.cast := by
  refine eventually_all.mpr fun τ ↦ ?_
  filter_upwards [eventually_all.mpr (fun i : Fin (X.dim + 1) ↦
    lows hx τ i (Nat.le_of_lt_succ i.2))] with v h t et ht
  refine ext_lowSum (by rw [card_slopes, card_map, (RecoveryInput.laws hx).card]) ?_
  rw [card_slopes]
  exact fun m hm ↦ h ⟨m, Nat.lt_succ_of_le hm⟩ t et ht

end OAI.NumberTheory.Langlands.WeightMonodromy.Labels
