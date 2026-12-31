module

public import OAI.NumberTheory.Langlands.MGL.TW.RootDecay
public import OAI.NumberTheory.Langlands.MGL.ArchAPI
public import OAI.NumberTheory.Langlands.MGL.MirabolicAPI
import OAI.NumberTheory.Langlands.MGL.TW.Diagonal

/-!
# Rapid decay of cusps

Apply the ratio estimates to the Whittaker coefficient.
Then use the growth estimate for the series and the mirabolic expansion,
choosing a singleton row test (at a short vector).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.MGL.TW

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" n:max => MGL n (Adele F)
local notation "Row" => Fin n → Adele F
open scoped Matrix

/-- Further inputs: characters, Minkowski and compactness. -/
public class Extras (F : Type) [Field F] [NumberField F] : Prop where
  cond {ψ : AddCharacter (Adele F)} : ψ.IsGlobal → Cond ψ
  exists_psi : ∃ ψ : AddCharacter (Adele F), ψ.IsGlobal
  short {n : ℕ} (hn : 0 < n) :
    ∃ S : Set (Fin n → Adele F), IsCompact S ∧
      ∀ g : MGL n (Adele F), detNorm g = 1 →
        ∃ ξ : Fin n → F, ξ ≠ 0 ∧ (algebraMap F _ ∘ ξ) ᵥ* g.val ∈ S
  compact {n : ℕ} : IsCompact (adelK n F : Set (MGL n (Adele F)))
  vector {n : ℕ} : Continuous (Adele.vecHeight : (Fin n → Adele F) → ℝ)

open Classical in
def test (S : Set (Row)) (x : Row) : ℂ :=
  if x ∈ S then 1 else 0

theorem test_rapid [Extras F] {S : Set (Row)} (hs : IsCompact S) :
    Adele.Rapid (test S) := by
  intro d
  obtain ⟨c, hc⟩ := (hs.image (Extras.vector.pow d)).bddAbove
  refine ⟨max 1 c, zero_lt_one.trans_le (le_max_left ..), fun x => ?_⟩
  rw [test]
  split
  · rename_i hx
    rw [norm_one, one_mul]
    exact (hc (Set.mem_image_of_mem _ hx)).trans (le_max_right ..)
  · rw [norm_zero, zero_mul]
    exact zero_le_one.trans (le_max_left ..)

theorem test_mono {S : Set (Row)} {y : Row} (hy : y ∈ S) (x) :
    ‖test {y} x‖ ≤ ‖test S x‖ := by
  by_cases h : x = y
  · simp [test, h, hy]
  · simp [test, h]

theorem test_single (g : G n) (ξ : Fin n → F) (hne : ξ ≠ 0) :
    ∑' η : {η : Fin n → F // η ≠ 0},
      test {(algebraMap F _ ∘ ξ) ᵥ* g.val} ((algebraMap F _ ∘ η.val) ᵥ* g.val) = 1 := by
  rw [tsum_eq_single ⟨ξ, hne⟩]
  · simp [test]
  intro η h
  refine ite_eq_right fun he => h (Subtype.ext (funext fun i => (algebraMap F (Adele F)).injective ?_))
  have he' := congrArg (fun x => x ᵥ* g⁻¹.val) (Set.mem_singleton_iff.mp he)
  simp only [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one] at he'
  exact congrFun he' i

theorem family [HaveMirabolic F] [Geometry F] [HaveUnipotentDHaar F] [Extras F]
    (hn : 0 < n) {ψ : AddCharacter (Adele F)} (hψ : ψ.IsGlobal)
    {ι : Type} {f : ι → G n → ℂ} (hc : ∀ i, Continuous (f i))
    (hr : ∀ i γ g, f i (rat γ * g) = f i g) (hu : ∀ i, IsCuspidal (f i))
    (hd : FamilyDecay (fun i => whittakerCoeff ψ (f i))) (d : ℕ) :
    ∃ C, 0 < C ∧ ∀ i g, detNorm g = 1 → ‖f i g‖ * qheight g ^ d ≤ C := by
  let W i := whittakerCoeff ψ (f i)
  have hw i : IsGoodWhittaker ψ (W i) :=
    ⟨HaveMirabolic.coeff_continuous ψ (hc i) (hr i),
      HaveMirabolic.coeff_whittaker hψ (hc i) (hr i), hd.one i⟩
  obtain ⟨s, h⟩ := uniform hd (fun i => (hw i).whittaker) d
  obtain ⟨S, hs, hshort⟩ := Extras.short (F := F) hn
  obtain ⟨C, hc', he⟩ := h s le_rfl _ (test_rapid hs)
  refine ⟨C, hc', fun i g hg => ?_⟩
  obtain ⟨ξ, hξ, hξ'⟩ := hshort g hg
  let y := (algebraMap F _ ∘ ξ) ᵥ* g.val
  have eq := HaveMirabolic.expansion_theta hn hψ (hc i) (hr i) (hu i) (hw i)
    (test_rapid (isCompact_singleton (x := y))) g
  rw [test_single _ _ hξ, mul_one] at eq
  have le : ∀ x, ‖W i x * test {y} (lastRow x)‖ ≤ ‖W i x * test S (lastRow x)‖ := by
    intro x
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (test_mono hξ' _) (norm_nonneg _)
  have hbound := (he i).2 g
  rw [hg, Real.one_rpow, mul_one] at hbound
  rw [mul_comm, ← eq]
  refine (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (qheight_pos _).le _)).trans hbound
  exact (((he i).1.of_le le).norm_le g).trans ((he i).1.nSeriesAbs_le le g)

variable [HaveMirabolic F] [Geometry F] [HaveUnipotentDHaar F] [Extras F]
variable {ι : Type} {ψ : AddCharacter (Adele F)}

omit [HaveMirabolic F] [Extras F] in
lemma coeff_bound (ψ : AddCharacter (Adele F)) (d : ℕ) {C : ℝ} (hc : 0 < C) :
    ∃ B, 0 < B ∧ ∀ f : G n → ℂ, (∀ γ g, f (rat γ * g) = f g) →
      (∀ g, ‖f g‖ ≤ C * height g ^ d) →
      ∀ g, ‖whittakerCoeff ψ f g‖ ≤ B * height g ^ d := by
  have hp := (Blocks.ones n).isPeriod_unipotent F
  obtain ⟨K, hK, hrep⟩ := hp.reps
  obtain ⟨b, hb⟩ := (hK.image (Geometry.height_cont.comp continuous_subtype_val)).bddAbove
  have hmx : 0 < max 1 b := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨C * (max 1 b)^d, by positivity, fun f hr h g => hp.bounded_integral (fun u => ?_)⟩
  rw [norm_mul, norm_inv, ψ.norm_whit, inv_one, mul_one, mul_assoc, ← mul_pow]
  obtain ⟨_, ⟨γ, rfl⟩, hγ⟩ := hrep u
  rw [← hr γ.val, ← mul_assoc]
  refine (h _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (height_pos _).le ?_ _) hc.le)
  exact (Geometry.height_mul ..).trans (mul_le_mul_of_nonneg_right
    ((hb (Set.mem_image_of_mem _ hγ)).trans (le_max_right ..)) (height_pos _).le)

lemma decay {V : Type} [TopologicalSpace V] [AddCommGroup V]
    [Module ℝ V] [ContinuousConstSMul ℝ V]
    {ρ : ArchGL n F → V → V} (hρ : Flow ρ)
    (hψ : ψ.IsGlobal)
    (f : ι → V → G n → ℂ)
    (ha : ∀ i v v', f i (v + v') = f i v + f i v')
    (hs : ∀ i (c : ℝ) v, f i (c • v) = (c : ℂ) • f i v)
    (he : ∀ i v g u, f i v (g * ofArch u) = f i (ρ u v) g)
    (hr : ∀ i v γ g, f i v (rat γ * g) = f i v g)
    (hc : ∀ i, Continuous (Function.uncurry (f i)))
    (hl : ∃ d, 0 < d ∧ ∀ i v g, ∀ k ∈ levelK n F d,
      f i v (g * k) = f i v g)
    (hg : ∃ d : ℕ, ∀ S : Set V, IsCompact S →
      ∃ C, 0 < C ∧ ∀ i, ∀ v ∈ S, ∀ g, ‖f i v g‖ ≤ C * height g ^ d)
    {S : Set V} (hS : IsCompact S) :
    FamilyDecay (fun p : ι × S => whittakerCoeff ψ (f p.1 p.2)) := by
  have hc' i v : Continuous (f i v) :=
    (hc i).comp (continuous_const.prodMk continuous_id)
  let L i (g : G n) : V →L[ℝ] ℂ := {
    toFun v := whittakerCoeff ψ (f i v) g
    map_add' v v' := by
      rw [ha, HaveMirabolic.coeff_add ψ (hc' i v) (hr i v) (hc' i v') (hr i v')]
      rfl
    map_smul' c v := by rw [hs, whittakerCoeff_smul]; simp
    cont := (HaveMirabolic.coeff_continuous_family ψ (hc i) (hr i)).comp
      (continuous_id.prodMk continuous_const)
  }
  have h : RapidData ψ ρ L := by
    refine ⟨hρ, fun i v => HaveMirabolic.coeff_whittaker hψ (hc' i v) (hr i v), ?_, ?_, ?_⟩
    · intro i g u v
      exact (congrArg (fun f => whittakerCoeff ψ f g)
        (funext (fun x => (he i v x u).symm))).trans (whittakerCoeff_right ψ _ _ _)
    · obtain ⟨d, hd, hm⟩ := hl
      refine ⟨d, hd, fun i g v k hk => ?_⟩
      exact (whittakerCoeff_right ψ (f i v) g k).symm.trans
        (congrArg (fun f => whittakerCoeff ψ f g) (funext (fun x => hm i v x k hk)))
    · obtain ⟨d, hd⟩ := hg
      refine ⟨d, fun T ht => ?_⟩
      obtain ⟨C, hc, hf⟩ := hd T ht
      obtain ⟨_, hb, hb'⟩ := coeff_bound (n := n) ψ d hc
      exact ⟨_, hb, fun i g v hv => hb' _ (hr i v) (hf i v hv) g⟩
  obtain ⟨d, hd⟩ := h.decay (Extras.cond hψ) Extras.compact hS
  refine ⟨d, fun J => ?_⟩
  obtain ⟨_, hb, hb'⟩ := hd J
  exact ⟨_, hb, fun p => hb' p.1 p.2 p.2.property⟩

variable {N m : ℕ} {π : HilbRep (MGL N (Adele F))}
variable {φ : ArchGL n F →ₜ* ArchGL N F}
variable {f : ι → π.ASmooth → MGL n (Adele F) → ℂ}

/-- Smooth vectors input. -/
public class SmoothFlow (F : Type) [Field F] [NumberField F] : Prop where
  flow {n N : ℕ} (π : HilbRep (MGL N (Adele F))) (m : ℕ)
      (φ : ArchGL n F →ₜ* ArchGL N F) :
    Flow (fun u (v : π.aLevel m) => (⟨π.aρ (ofArch (φ u)) v,
      π.aρ_ofArch_mem _ v.property⟩ : π.aLevel m))

omit [HaveMirabolic F] [Geometry F] [HaveUnipotentDHaar F] [Extras F] in
lemma packet_cont (hp : ArchPacket π m φ f) (i : ι)
    {v : π.ASmooth} (hv : v ∈ π.aLevel m) : Continuous (f i v) :=
  (hp.continuous i).comp ((show Continuous (fun _ : G n =>
    (⟨v, hv⟩ : π.aLevel m)) from continuous_const).prodMk continuous_id)

variable [SmoothFlow F]

lemma packet_decay (hp : ArchPacket π m φ f) (hψ : ψ.IsGlobal)
    {S : Set (π.aLevel m)} (hS : IsCompact S) :
    FamilyDecay (fun p : ι × S => whittakerCoeff ψ (f p.1 p.2.val)) := by
  have : ContinuousConstSMul ℝ (π.aLevel m) := ⟨fun c =>
    continuous_induced_rng.mpr (continuous_induced_rng.mpr
      (show Continuous (fun v : π.aLevel m => c • v.val.val) from
        (continuous_const_smul c).comp (continuous_subtype_val.comp continuous_subtype_val)))⟩
  refine decay (SmoothFlow.flow π m φ) hψ (fun i v => f i v)
    (fun i v v' => hp.add i v v') ?_ (fun i v => hp.equiv i v)
    (fun i v => hp.rational i v) hp.continuous ?_ hp.growth hS
  · intro i c v
    change f i (c • v.val) = _
    simpa using hp.smul i (c : ℂ) v
  · obtain ⟨d, hd, hl⟩ := hp.level
    exact ⟨d, hd, fun i v => hl i v v.property⟩

variable (F)

public theorem arch_main : HaveArchDecay F := by
  constructor
  · intro n N m _ ι π φ f hp ψ hψ i v hv
    exact ⟨HaveMirabolic.coeff_continuous ψ (packet_cont hp i hv) (hp.rational i v),
      HaveMirabolic.coeff_whittaker hψ (packet_cont hp i hv) (hp.rational i v),
      (packet_decay hp hψ (isCompact_singleton (x := ⟨v, hv⟩))).one (i, ⟨_, rfl⟩)⟩
  · intro n N m hn ι π φ f hp hu d S hS
    obtain ⟨ψ, hψ⟩ := Extras.exists_psi (F := F)
    obtain ⟨C, hc, he⟩ := family hn hψ (f := fun p : ι × S => f p.1 p.2.val)
      (fun p => packet_cont hp _ p.2.val.property)
      (fun p => hp.rational _ _) (fun p => hu p.1 _ p.2.val.property)
      (packet_decay hp hψ hS) d
    exact ⟨C, hc, fun i v hv => he (i, ⟨v, hv⟩)⟩

end OAI.NumberTheory.Langlands.MGL.TW
