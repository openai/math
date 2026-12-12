module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.BitCost
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Grid
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Recovery
import OAI.NumberTheory.Transcendence.Schanuel.VolumeComparison.Translations

/-!
# Bridge geometry

If a translation-invariant additive imbalance pays for every braid,
it pays for every spread, with no overhead even for non-binary dimensions.

Adapted (modified) from `Schanuel.ThermalPrice.Grid` (grid trick),
using also `Schanuel.VolumeComparison.Translations` for the bit padding.

Also records the local arithmetic of crossings, especially the exact dyadic gain.
Adapted (modified) from `Schanuel.ThermalPrice.Crossings`, `Schanuel.ThermalPrice.Crossing` and `Schanuel.ThermalPrice.Recovery` and the earlier comparison of local weights.

Modified: allow variable gaps throughout (also as needed to get
OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.JointArchimedeanPadicPrices via these estimates), like the above sources.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison

open ExactCosts Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open scoped Classical
open GridMoves

variable {K : Type} [Field K]

/-- An amplifier with variable gap: rate r(g) per crossing. -/
structure Shuttle (K : Type) [Field K] (r : ℝ → ℝ) where
  tally {X : Type} [Fintype X] [Nonempty X] (L L' : Layout Plane X) (x : X → K) : ℝ
  amplify {X : Type} [Fintype X] [Nonempty X] (L L' : Layout Plane X) {x : X → K} (hx : x ≠ 0)
    {Y : Type} [Fintype Y] [DecidableEq Y] (z : Y → Plane) :
    tally (spread z L) (spread z L') (tpi (fun _ => x)) =
      Fintype.card Y * tally L L' x
  pay {X : Type} [Fintype X] [Nonempty X] {L L' : Layout Plane X} {x : X → K} (hx : x ≠ 0)
    {I : Type} [Fintype I] (D : Braid L L' I) :
    ∑ i, r (D.gap i) ≤ tally L L' x

variable {X : Type} {g : ℝ} {r : ℝ → ℝ} (M : Shuttle K r)
variable {L L' : Layout Plane X}

lemma tpi_copies_ne (Y : Type) [Fintype Y] {x : X → K} (hx : x ≠ 0) :
    tpi (fun _ : Y => x) ≠ 0 := by
  obtain ⟨i, hi : x _ ≠ 0⟩ := Function.ne_iff.mp hx
  exact Function.ne_iff.mpr ⟨fun _ => i, Finset.prod_ne_zero_iff.mpr (fun _ _ => hi)⟩

lemma Shuttle.weave [Fintype X] [Nonempty X]
    {x : X → K} (hx : x ≠ 0)
    {J : Type} [Fintype J] (d a b : J → Plane) (A B : J → X → Bool)
    (at_ab : ∀ i, d i ≠ 0 ∧ L.At (a i) (A i) ∧ L.At (b i) (B i))
    (exit_hr : ∀ s x y, L.rel s x y →
      (∀ i, a i + d i = s → A i x = A i y) →
      (∀ i, b i - d i = s → B i x = B i y) → L'.rel s x y) :
    ∑ i, r ‖d i‖ ≤ M.tally L L' x := by
  refine le_of_forall_lt_imp_le_of_dense fun δ hd => ?_
  let dir := Sum.elim a (fun j => b j - d j)
  obtain ⟨n,hn,weight⟩ := GridMoves.size (J ⊕ J) hd
  let : NeZero n := ⟨hn.ne'⟩
  let Y := J ⊕ J → Fin n
  let z : Y → Plane := loc dir
  let W := J ⊕ J → Fin (n+1)
  let p : W → Plane := loc dir
  let q i w := p w + d i
  have ps i (y : Y) : p (step (.inl i) y) = z y + a i := slide dir y _
  have qs i (y : Y) : q i (step (.inr i) y) = z y + b i := by
    simp [q,p,z,dir,slide,add_assoc]
  let D : Braid (spread z L) (spread z L') (W × J) := {
    p := fun e => p e.1
    q := fun e => q e.2 e.1
    pos := fun e => by simpa [q] using (at_ab e.2).1
    read := fun e x => (post (Sum.inl e.2) (A e.2) e.1 x, post (Sum.inr e.2) (B e.2) e.1 x)
    loc := fun e =>
      (posted (at_ab e.2).2.1 (ps e.2) e.1).local_atom.prod
        (posted (at_ab e.2).2.2 (qs e.2) e.1).local_atom
    exit := by
      intro s x x' hr ha hb y s' es
      subst s
      refine exit_hr s' _ _ (hr y s' rfl) ?_ ?_
      · rintro i rfl
        have e : q i (step (.inl i) y) = _ :=
          (congrArg (· + d i) (ps i y)).trans (add_assoc _ _ _)
        simpa only [post_step] using ha (step (.inl i) y,i) e
      · rintro i rfl
        have e : p (step (.inr i) y) = z y + (b i - d i) := slide dir y _
        simpa only [post_step] using hb (step (.inr i) y,i) e }
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card Y by positivity)
  rw [← M.amplify L L' hx z]
  refine le_trans ?_ (M.pay (tpi_copies_ne Y hx) D)
  have gaps w i : D.gap (w,i) = ‖d i‖ := by simp [Braid.gap,D,q]
  rw [Fintype.sum_prod_type]
  simp_rw [gaps,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simpa only [← Nat.card_eq_fintype_card] using weight

variable {d : ℕ}

private lemma pad (b : ExactCosts.Band L d) (hd : 0 < d) (n : ℕ)
    {m : ℕ}
    (hm : n * (Real.log d / Real.log 2) + Fintype.card b.I ≤ m) :
    ∃ (a : Fin m → Plane) (A : Fin m → (Fin n → X) → Bool),
    (∀ i, (L.pow n).At (a i) (A i)) ∧
    (∀ s x y, (∀ i, a i = s → A i x = A i y) →
      ∀ j i, b.src i = s → b.msg i (x j) = b.msg i (y j)) := by
  let Y := ∀ i, b.A i
  have hc : Fintype.card Y = d := by rw [Fintype.card_pi]; exact b.card
  have : Nonempty Y := Fintype.card_pos_iff.mp (hc.symm ▸ hd)
  let P : Layout Plane Y := Layout.pi fun i => Layout.atom (b.src i) (b.A i)
  let V := Finset.univ.image b.src
  have hV : (P.pow n).supp ⊆ (V : Set Plane) := by
    rintro s ⟨x,y,h⟩
    by_contra hn
    refine h fun j i e => False.elim (hn ?_)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, e.symm⟩
  have bit : bits (Fin n → Y) = n * (Real.log d / Real.log 2) := by
    rw [bits,Nat.card_eq_fintype_card,Fintype.card_fun,hc,Fintype.card_fin,
      Nat.cast_pow, Real.logb,Real.log_pow, mul_div_assoc]
  have hm' : bits (Fin n → Y) + V.card ≤ m := by
    rw [bit]
    refine le_trans (add_le_add le_rfl ?_) hm
    exact_mod_cast Finset.card_image_le
  obtain ⟨a,A,hA,h⟩ := OAI.NumberTheory.Transcendence.Schanuel.VolumeComparison.exists_bit_encoding (P.pow n) hV hm'
  let f (x : Fin n → X) : Fin n → Y := fun j i => b.msg i (x j)
  have hf : (L.pow n).Local (P.pow n) f := by
    intro s x y hxy j i e
    subst s
    exact b.reads i _ _ (hxy j)
  exact ⟨a, fun i => A i ∘ f, fun i => (hA i).pull hf,
    fun s x y h' j i e => h s (f x) (f y) h' j i e.symm⟩

theorem Shuttle.bound [Fintype X] [Nonempty X] {x : X → K} (hx : x ≠ 0)
    (hd : 0 < d) (hg : 0 < g) (h : Spread L L' g d) :
    Real.log d / Real.log 2 * r g ≤ M.tally L L' x := by
  obtain ⟨u,left,right,hu,hm⟩ := h
  let w := Real.log d / Real.log 2
  have hw : 0 ≤ w := div_nonneg (Real.log_nonneg (by exact_mod_cast hd)) (Real.log_nonneg (by norm_num))
  let c : ℝ := max (Fintype.card left.I : ℝ) (Fintype.card right.I)
  have hc : 0 ≤ c := by unfold c; positivity
  by_contra! hn
  obtain ⟨n, h'⟩ := exists_nat_gt ((c+1)*|r g| / (w*r g - M.tally L L' x))
  have hn := (div_lt_iff₀ (show 0 < w*r g - M.tally L L' x from sub_pos.mpr hn)).mp h'
  let m := ⌈n*w+c⌉₊
  have hlow : n*w+c ≤ m := Nat.le_ceil _
  obtain ⟨a,A,hA,ea⟩ := pad right hd n ((add_le_add le_rfl (le_max_right _ _)).trans hlow)
  obtain ⟨b,B,hB,eb⟩ := pad left hd n ((add_le_add le_rfl (le_max_left _ _)).trans hlow)
  have braid :
      Fintype.card (Fin m) * r g ≤ M.tally (L.pow n) (L'.pow n) (tpi fun _ => x) := by
    rw [show (Fintype.card (Fin m):ℝ) * r g = ∑ _ : Fin m, r ‖u‖ by simp [hu]]
    refine M.weave (tpi_copies_ne _ hx) (fun _ => u) a b A B
      (fun i => ⟨norm_pos_iff.mp (hu.symm ▸ hg), hA i, hB i⟩) ?_
    intro s x y hxy ea' eb' j
    refine hm s (x j) (y j) (hxy j) ?_ ?_
    · intro i h
      exact eb (left.src i) x y (fun k e => eb' k (by rwa [e])) j i rfl
    · intro i h
      exact ea (right.src i) x y (fun k e => ea' k (by rwa [e])) j i rfl
  have amp := M.amplify L L' hx (fun _ : Fin n => 0)
  simp only [spread,show (0+·) = (id : Plane → Plane) from funext zero_add,
    Layout.map_id,Fintype.card_fin] at amp
  have h1 : 0 ≤ m - n*w := by linarith only [hlow,hc]
  have h2 : m - n*w ≤ c+1 := by
    have : (m : ℝ) < n*w+c+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [this]
  rw [Fintype.card_fin, amp] at braid
  have key := (mul_le_mul_of_nonneg_left (neg_le_abs (r g)) h1).trans
    (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
  linarith only [key, braid, hn]

/-! ## Columns -/

open Crossing

namespace Zap

private lemma phase_cases (u : Frame) : phase K u = 1 ∨ phase K u = -1 := by
  unfold phase sign; split_ifs <;> simp

variable {I : Type} [Fintype I]
variable (D : Braid L L' I)

/-- The turned tensor. -/
def out (x : X → K) (z : X × (I → Bool)) : K :=
  x z.1 * tpi (fun _ => phase K) (D.key z)

lemma out_ne {x : X → K} (hx : x ≠ 0) : out D x ≠ 0 := by
  intro h
  refine hx (funext fun i => ?_)
  simpa [out,tpi,Braid.key,phase,sign] using congrFun h (i,fun _ => false)

/-- Non-archimedean tail: costs nothing in norm. -/
lemma nu_out [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue K] (x) (z) :
    OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν (out D (K := K) x z) = OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν (x z.1) := by
  simp [out,tpi,phase,sign,map_prod,apply_ite OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν]

variable [Fintype X] [Nonempty X]

private abbrev Full := (⊤ : Subfield ℂ)

private lemma lift_phase (σ : K →+* ℂ) (u) :
    Full.subtype (strike Full u) = σ (phase K u) := by
  unfold phase sign strike bell
  split_ifs <;> simp

lemma recovery (B : ConicProfile K) {x} (hx : x ≠ 0) :
    B.log L' x ≤ B.log D.deck (out D x) +
      ∑ i, D.gap i * Real.log 2 := by
  let y (i) : Full := ⟨B.incl (x i), trivial⟩
  have heq : Full.subtype ∘ D.turn y = B.incl ∘ out D x := by
    funext i
    simp only [Function.comp_apply, Braid.turn,out,tpi,map_mul,map_prod]
    simp_rw [lift_phase B.incl]
    rfl
  change Real.log (B.ρ L' x) ≤ Real.log (B.ρ _ _) + _
  rw [← Finset.sum_mul, ← Real.exp_le_exp,Real.exp_add,
    Real.exp_log (B.pos _ hx),Real.exp_log (B.pos _ (out_ne D hx))]
  change cold B.z L' y ≤ B.z.ρ _ _ * _
  rw [← heq, two_exp]
  refine (cold_mono B.z (D.unturn y)).trans ?_
  rw [cold_tmul]
  exact mul_le_mul_of_nonneg_left (D.cold_boards B.z (fun _ => cold_bend _ _ _ B.tight)) (cold_nn ..)

open scoped Matrix
variable {t : ℝ}

private lemma measure (K : Type) [Field K] :
    let n : ℝ := Fintype.card I
    let f := tpi (fun _ : I => phase K)
    let J := Matrix.of fun z j => f (D.key z) * if z.1 = j then 1 else 0
    (∀ B : ConicProfile K, B.ρ (D.deck.prod L) (vec J) ≤ 2 ^ (∑ i, D.gap i)) ∧
    (∀ (σ : K →+* ℂ) (u : X → ℂ), eu ((J.map σ) *ᵥ u) ^ 2 = (2^(n/2))^2 * eu u ^ 2) ∧
    ∀ (σ : K →+* ℂ) (x), σ ∘ out D x = J.map σ *ᵥ (σ ∘ x) := by
  intro n f J
  refine ⟨?_, ?_, ?_⟩
  · intro B
    have board := D.cold_boards B.z (K := Full) (fun _ => cold_strike _ _ _ B.tight)
    unfold ConicProfile.ρ
    unfold OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.cold at board
    have hs : Full.subtype ∘ tpi (fun _ : I => strike Full) = B.incl ∘ f := by
      funext i
      simp only [Function.comp_apply, f, tpi, map_prod, lift_phase B.incl]
    have e : B.incl ∘ vec J = fun u => (B.incl ∘ f) (D.key u.1) *
        if u.1.1 = u.2 then 1 else 0 := by
      funext u
      simp [J,vec,apply_ite B.incl]
    rw [e]
    rw [hs] at board
    refine (B.z.mono ?_).trans board
    have here' := D.deck.local_fst L
    exact Layout.res_pull_mul _ (D.here.comp here')
      (Layout.pure_eq ((L.local_fst D.spine).comp here') (D.deck.local_snd L))
  · intro σ u
    have mag r : ‖σ (f r)‖ = 1 := by
      unfold f tpi
      rw [map_prod,norm_prod]
      exact Finset.prod_eq_one fun i _ => by rcases phase_cases (K := K) (r i) with h|h <;> simp [h]
    have out' z : ‖((J.map σ) *ᵥ u) z‖ = ‖u z.1‖ := by
      simp [Matrix.mulVec,dotProduct,J,apply_ite σ,mag]
    simp_rw [eu_sq,out']
    rw [sq, ← Real.rpow_add (by norm_num : (0:ℝ)<2),add_halves,Fintype.sum_prod_type]
    simp [n,Finset.mul_sum]
  · intro σ x
    funext z; simp [Matrix.mulVec,dotProduct,J,apply_ite σ, out,f,mul_comm]

lemma post_log {x : X → K} (hx : x ≠ 0) (σ : K →+* ℂ) :
    Real.log (eu (σ ∘ out D x)) =
      Real.log (eu (σ ∘ x)) + Fintype.card I * (Real.log 2 / 2) := by
  have hx' : σ ∘ x ≠ 0 := fun e =>
    hx (funext fun z => σ.injective ((congrFun e z).trans (map_zero σ).symm))
  have h := (measure D K).2.1 σ (σ ∘ x)
  rw [← (measure D K).2.2 σ x] at h
  have l := congrArg Real.log h
  rw [Real.log_mul (by positivity) (pow_ne_zero _ (eu_pos hx').ne'),
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_rpow (by norm_num)] at l
  norm_num at l
  linarith only [l]

lemma arch (B : ConicProfile K) {x} (hx : x ≠ 0)
    (σ : K →+* ℂ) (P : Thermal t) (hp : PriceBounds B none σ P) :
    P.log D.deck (σ ∘ out D x) ≤
      (∑ i, cost t (D.gap i) none) + P.log L (σ ∘ x) := by
  let n : ℝ := Fintype.card I
  let f := tpi (fun _ : I => phase K)
  let J := Matrix.of fun z j => f (D.key z) * if z.1 = j then 1 else 0
  have cold : B.ρ (D.deck.prod L) (vec J) ≤ 2 ^ (∑ i, D.gap i) := (measure D K).1 B
  have op : VolumeComparison.opNorm none (J.map σ) ≤ 2^(n/2) :=
    (op_iff _ _).mp (Op.of_sq (by positivity) (fun u => ((measure D K).2.1 σ u).le))
  have inj {Z : Type} {y : Z → K} (h : y ≠ 0) : σ ∘ y ≠ 0 :=
    fun e => h (funext fun z => σ.injective ((congrFun e z).trans (map_zero σ).symm))
  have out' : σ ∘ out D x = J.map σ *ᵥ (σ ∘ x) := (measure D K).2.2 σ x
  have cost' : ∑ i, cost t (D.gap i) none =
      (∑ i, D.gap i) * Real.log 2 + ((n/2) * Real.log 2) * t := by
    simp [n,cost,dyadic,Finset.sum_add_distrib,← Finset.sum_mul]
    ring
  rw [← Real.exp_le_exp, Real.exp_add, P.exp_log _ (inj (out_ne D hx)), P.exp_log _ (inj hx),
    cost', out', Real.exp_add,two_exp,Real.exp_mul, two_exp]
  refine (hp.kernel D.deck L J (σ ∘ x)).trans (mul_le_mul_of_nonneg_right ?_ (P.nonneg ..))
  exact mul_le_mul cold (Real.rpow_le_rpow (VolumeComparison.opNorm_nonneg ..) op P.tpos.le)
    (Real.rpow_nonneg (VolumeComparison.opNorm_nonneg ..) _) (by positivity)

/-- Exact dyadic soft sum (compare Coin.crossing zinc_soft).
Also use with e=0 away from two. -/
private lemma soft (t e : ℝ) (hg : 0 < g) :
    1 + ((Real.exp (-e))^t)^(g/2)⁻¹ =
      Real.exp ((g * Real.log 2 + (-t*e + g * Real.log (Real.cosh (t*e/g)))) / 2) ^ (g/2)⁻¹ := by
  let a := t*e/g
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul,
    show -e * t * (g/2)⁻¹ = -a + -a by unfold a; ring,
    show ((g * Real.log 2 + (-t*e + g * Real.log (Real.cosh (t*e/g)))) / 2) * (g/2)⁻¹ =
        Real.log 2 + (-a + Real.log (Real.cosh a)) by unfold a; field_simp]
  rw [Real.exp_add (Real.log 2),Real.exp_add (-a) (Real.log _),Real.exp_log (by norm_num),
    Real.exp_log (Real.cosh_pos _)]
  calc
    _ = Real.exp (-a) * (Real.exp a + Real.exp (-a)) := by
      rw [mul_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Real.exp_add]
    _ = _ := by rw [Real.cosh_eq]; ring

variable [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue K] (P : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice K t) (v : RPlace)
  (hv : v ≠ none) (h₂ : v = dyadic → OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν (2 : K) = (2:ℝ)⁻¹)
include hv h₂

private lemma half {p q} (hg : 0 < g) (h : dist p q = g/2) :
    P.ρ (ends p q) (sign K) ≤ Real.exp (cost t g v / 2) := by
  let e := if v = dyadic then Real.log 2 else 0
  have eq : cost t g v = g * Real.log 2 + (-t*e + g * Real.log (Real.cosh (t*e/g))) := by
    by_cases he : v = dyadic <;> simp only [cost,ite_eq_right hv,e] <;> simp [he]
  have low : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν (2 : K) ≤ Real.exp (-e) := by
    unfold e
    split
    · rename_i he; rw [h₂ he, Real.exp_neg, Real.exp_log (by norm_num)]
    · simpa [one_add_one_eq_two] using OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ultrametric (1:K) 1
  let L := ends p q
  have one : P.ρ L 1 ≤ 1 := by
    rw [P.pure (show L.Pure (1 : Ends → K) from L.pure_const 1)]
    exact Real.rpow_le_one (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_nonneg _) (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_le zero_le_one (by simp)) P.tpos.le
  have eqn : sign K = 1 + Pi.single (true,true) (-2) := by
    ext ⟨_|_,_|_⟩ <;> norm_num [sign,Pi.single_apply]
  apply (Real.rpow_le_rpow_iff (P.nonneg ..) (by positivity) (inv_pos.mpr (half_pos hg))).mp
  rw [eqn,eq,← soft t e hg]
  refine (P.add L (by simp) (ends_supp p q) (half_pos hg) (by rw [Cap.width_pair,h]) 1 _).trans ?_
  rw [P.single,AbsoluteValue.map_neg]
  exact add_le_add (Real.rpow_le_one (P.nonneg ..) one (by positivity))
    (Real.rpow_le_rpow (Real.rpow_nonneg (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν.nonneg _) _)
      (Real.rpow_le_rpow (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν.nonneg _) low P.tpos.le) (by positivity))

private lemma full {p q} (hg : 0 < g) (h : dist p q = g) :
    P.ρ (stage p q) (phase K) ≤ Real.exp (cost t g v) := by
  let m := midpoint ℝ p q
  have loc : (stage p q).Local ((ends p m).prod (ends q m))
      (fun u => ((u.1.1,u.2), (u.1.2,u.2))) :=
    fun _ _ _ e => ⟨⟨e.1.1,e.2⟩,⟨e.1.2,e.2⟩⟩
  refine (P.pull_le loc (tmul (sign K) (sign K))).trans ?_
  rw [P.mul]
  have l : dist p m = g/2 := h ▸ Crossing.left p q
  have r : dist q m = g/2 := h ▸ Crossing.right p q
  refine (mul_le_mul (half P v hv h₂ hg l) (half P v hv h₂ hg r)
    (P.nonneg ..) (by positivity)).trans ?_
  rw [← Real.exp_add, add_halves]

lemma finite {x} (hx : x ≠ 0) :
    P.log D.deck (out D x) ≤ (∑ i, cost t (D.gap i) v) + P.log L x := by
  rw [← Real.exp_le_exp, Real.exp_add,P.exp_log _ hx,P.exp_log _ (out_ne D hx)]
  have loc : D.deck.Local (L.prod D.boards) (fun z => (z.1,D.key z)) :=
    (L.local_fst _).prod D.here
  refine (P.pull_le loc (tmul x (tpi (fun _ => phase K)))).trans ?_
  rw [P.mul,P.prod,mul_comm,Real.exp_sum]
  apply mul_le_mul_of_nonneg_right _ (P.nonneg ..)
  exact Finset.prod_le_prod₀ (fun _ _ => P.nonneg ..)
    (fun i _ => full P v hv h₂ (dist_pos.mpr (D.pos i)) rfl)

omit hv h₂

theorem matchRates : MatchRates where
  soft t e g hg := soft t e hg
  rates {K X I} _ _ _ _ L L' g hg p q h bits loc exit := by
    let D : Braid L L' I :=
      ⟨p,q,bits,fun i => dist_pos.mp ((h i).symm ▸ hg),loc,exit⟩
    have gap : ∀ i, D.gap i = g := h
    refine ⟨?_, (measure D K).2.1, fun _ hx =>
      ⟨fun B => ?_, fun v _ P hv h₂ => ?_⟩⟩
    · simpa only [gap, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using! (measure D K).1
    · simpa only [gap, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using! recovery D B hx
    · simpa only [gap, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using!
        finite D P v hv h₂ hx

end Zap

end OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison
