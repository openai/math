module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Ground
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ArchFloor
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.Char
import OAI.NumberTheory.Langlands.ParamBasic
import OAI.NumberTheory.Langlands.CMSqrt

/-!
# Plain pressure for arbitrary pairs by decomposition into simple blocks

Put the square root of the dimension ratio on each occurrence.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
open GlobalLanglandsGroup
open scoped ComplexConjugate

variable [PeriodRings]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
    {X Y : FRep (QpBar ℓ) (AbsGal F)}

variable (K e ι) in
structure Basket (X : FRep (QpBar ℓ) (AbsGal F)) where
  I : Type
  [fin : Fintype I]
  Z : I → FRep (QpBar ℓ) (AbsGal F)
  cool i : Cool ι (Z i)
  simple i : (Z i).Simple
  dim : ∑ i, (Z i).dim = X.dim
  char : ∑ i, (Z i).char = X.char
  ht τ : ∑ i, (Z i).ht τ = X.ht τ
  autSum : ∑ i, aut K e ι (Z i) = aut K e ι X

attribute [instance] Basket.fin

namespace Basket

lemma exists_basket [LiftAPI K] [SatakeAPI K] [GeoAPI]
    (g : Ground K e ι) (hx : Cool ι X) : Nonempty (Basket K e ι X) := by
  induction X using FRep.ses_induction with
  | zero X hz =>
    refine ⟨{
      I := Empty
      Z := Empty.elim
      cool := fun i => i.elim
      simple := fun i => i.elim
      dim := by simp [hz]
      char := ?_
      ht := fun τ => ?_
      autSum := ?_
    }⟩
    · rw [Fintype.sum_empty, (X.iso_zero_iff.mpr hz).char, FRep.char_zero]
    · rw [Fintype.sum_empty]
      exact (Multiset.card_eq_zero.mp ((hx.geom.ht_card τ).trans hz)).symm
    · rw [Fintype.sum_empty]
      exact ((Param.dim_eq_zero_iff _).mp ((g.dim hx).trans hz)).symm
  | step S X Y ex hs ih =>
    obtain ⟨h, hy⟩ := hx.ses ex
    obtain ⟨B⟩ := ih hy
    let f : Option B.I → FRep (QpBar ℓ) (AbsGal F)
      | none => S
      | some i => B.Z i
    exact ⟨{
      I := Option B.I
      Z := f
      cool := by rintro (_|i); exact h; exact B.cool i
      simple := by rintro (_|i); exact hs; exact B.simple i
      dim := by simpa [Fintype.sum_option, f, B.dim] using ex.dim.symm
      char := by simpa [Fintype.sum_option, f, B.char] using ex.char.symm
      ht := fun τ => by simpa [Fintype.sum_option, f, B.ht] using (ex.ht hx.geom τ).symm
      autSum := by simpa [Fintype.sum_option, f, B.autSum] using (g.ses h hy ex).symm
    }⟩

variable (B : Basket K e ι X)

def coeff (i : B.I) : ℂ := Real.sqrt (B.Z i).dim / (Real.sqrt X.dim : ℂ)

lemma coeff_cm (i) : B.coeff i ∈ maximalCM ℂ :=
  (maximalCM ℂ).div_mem (sqrt_natCast_mem_maximalCM _) (sqrt_natCast_mem_maximalCM _)

lemma sq (i) : ‖B.coeff i‖ ^ 2 = (B.Z i).dim / (X.dim : ℝ) := by
  simp [coeff, div_pow]

lemma unit (hne : X.dim ≠ 0) : ∑ i, ‖B.coeff i‖ ^ 2 = 1 := by
  simp_rw [B.sq, ← Finset.sum_div, ← Nat.cast_sum, B.dim]
  exact div_self (by exact_mod_cast hne)

lemma pair (t : B.I → ℂ) :
    ∑ i, conj (B.coeff i) * B.coeff i * (t i / (fieldMask.view e (B.Z i)).dim) =
      (∑ i, t i) / X.dim := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ * (t i / (B.Z i).dim) = _
  have hn : ((B.Z i).dim : ℂ) ≠ 0 := by exact_mod_cast (B.simple i).dim_pos.ne'
  rw [Complex.conj_mul', ← Complex.ofReal_pow, B.sq]
  push_cast
  field_simp

lemma chord (c : fieldMask e) :
    (∑ i, ι ((fieldMask.view e (B.Z i)).char c)) = ι (X.char (fieldMask.toAbs e c)) := by
  rw [← B.char, Finset.sum_apply, map_sum]
  rfl

lemma counts (τ) (n) :
    (∑ i, (((B.Z i).ht τ).count n : ℂ)) = (X.ht τ).count n := by
  rw [← Nat.cast_sum, ← B.ht]
  unfold Finset.sum
  rw [Multiset.count_sum]

lemma mem_ht (τ i n) (hn : n ∈ (B.Z i).ht τ) : n ∈ X.ht τ := by
  rw [← B.ht, Multiset.mem_sum]
  exact ⟨i, Finset.mem_univ _, hn⟩

variable (C : Basket K e ι Y)

def list : B.I ⊕ C.I → FRep (QpBar ℓ) (AbsGal F) := Sum.elim B.Z C.Z

abbrev probe (k : ℕ) : ProbeData ι (fieldMask e) where
  I := B.I
  J := C.I
  V i := fieldMask.view e (B.list C i)
  x _ := B.coeff
  y _ := C.coeff
  k := k
  sharp := true

variable {k : ℕ}

lemma incidence (he : X.dim = Y.dim) (a) (t)
    (ht : (∑ i, t (Sum.inl i)) = ∑ j, t (Sum.inr j)) :
    (B.probe C k).Incidence a a t :=
  (B.pair (fun i => t (.inl i))).trans <| (by rw [ht, he] : _ = (∑ j, t (.inr j)) / Y.dim).trans
    (C.pair (fun j => t (.inr j))).symm

lemma seed (he : X.dim = Y.dim) (hne : X.dim ≠ 0) (hf : FaceOff e ι k X Y) :
    (B.probe C k).Seed (B.list C) where
  rep _ := rfl
  cool := Sum.rec B.cool C.cool
  simple := Sum.rec B.simple C.simple
  lc_x := .of_constant _ (fun _ _ => rfl)
  lc_y := .of_constant _ (fun _ _ => rfl)
  cm_x _ := B.coeff_cm
  cm_y _ := C.coeff_cm
  unit_x _ := B.unit hne
  unit_y _ := C.unit (he ▸ hne)
  chord_invar _ := ⟨fun _ => rfl, fun _ => rfl⟩
  chord {c} hc a := B.incidence C he _ _
    ((B.chord c).trans ((congrArg ι (hf.chord hc)).trans (C.chord c).symm))
  interval τ := by
    obtain ⟨b, hb⟩ := hf.interval τ
    refine ⟨b, ?_⟩
    rintro (i|j) n hn
    · exact hb n (B.mem_ht _ i _ hn)
    · exact hb n (by rw [hf.ht]; exact C.mem_ht _ j _ hn)
  profile _ τ n a := B.incidence C he _ _
    ((B.counts τ n).trans (by rw [hf.ht]; exact (C.counts τ n).symm))

abbrev posts (k : ℕ) (i : (B.probe C k).I ⊕ (B.probe C k).J) :=
  aut K e ι (B.list C i)

lemma pair_price (he : X.dim = Y.dim) (i j) :
    (‖B.coeff i‖ ^ 2 * ‖C.coeff j‖ ^ 2) * (B.probe C k).price (B.posts C k) i j =
      score (aut K e ι (B.Z i) * (aut K e ι (C.Z j)).dual) / (X.dim : ℝ)^2 := by
  rw [B.sq, C.sq, he, ProbeData.price]
  change _ * (score (aut K e ι (B.Z i) * (aut K e ι (C.Z j)).dual) /
    ((B.Z i).dim * ((C.Z j).dim : ℝ))) = _
  have hi : ((B.Z i).dim : ℝ) ≠ 0 := by exact_mod_cast (B.simple i).dim_pos.ne'
  have hj : ((C.Z j).dim : ℝ) ≠ 0 := by exact_mod_cast (C.simple j).dim_pos.ne'
  field_simp

variable [GammaLaws K]

omit [PeriodRings] in
lemma score_add (P Q : Param (ZF K e)) : score (P + Q) = score P + score Q := by
  simp [score, shifts_add, tally_add_left, add_div]

omit [PeriodRings] in
lemma score_zero : score (0 : Param (ZF K e)) = 0 := by
  simpa using (score_add (0 : Param (ZF K e)) 0).symm

omit [PeriodRings] in
lemma score_sum {I : Type} [Fintype I] (P : I → Param (ZF K e)) :
    score (∑ i, P i) = ∑ i, score (P i) :=
  map_sum (⟨⟨score, score_zero⟩, score_add⟩ : Param (ZF K e) →+ ℝ) _ _

lemma mix_price (he : X.dim = Y.dim) (a) :
    (B.probe C k).mix a ((B.probe C k).price (B.posts C k)) =
      score (aut K e ι X * (aut K e ι Y).dual) / (X.dim : ℝ)^2 := by
  rw [← B.autSum, ← C.autSum, Param.dual_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, score_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => B.pair_price C he i j

end Basket

variable [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
    [LiftAPI K] [SatakeAPI K] [GeoAPI] [GammaLaws K] [Plant K]

public theorem faceBound (L : ∀ q, Port K q) [ArchPressure L] : FaceBound K := by
  refine ⟨?_⟩
  intro F _ _ e ℓ _ ι k X Y g hf
  by_cases hn : X.dim = 0
  · have h0 := (Param.dim_eq_zero_iff _).mp ((g.dim hf.left).trans hn)
    simp [h0, hn, Basket.score_zero]
  have he : X.dim = Y.dim := by
    inhabit F →+* ℂ
    let τ := ι.symm.toRingHom.comp (default : F →+* ℂ)
    rw [← hf.left.geom.ht_card τ, ← hf.right.geom.ht_card τ, hf.ht]
  obtain ⟨B⟩ := Basket.exists_basket g hf.left
  obtain ⟨C⟩ := Basket.exists_basket g hf.right
  have hp : (B.probe C k).Primed (B.posts C k) := Plant.primed g (B.seed C he hn hf)
  have hb := (ArchPressure.pressed (L := L) hp (fun a => (B.mix_price C he a).ge)).plain
  rw [mul_comm _ (rate k true)]
  exact (div_le_iff₀ (by positivity)).mp hb

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
