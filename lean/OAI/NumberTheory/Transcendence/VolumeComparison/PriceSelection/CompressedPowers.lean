module

public import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.LaurentDetection
import all OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison.BoundedTensorBases
import all OAI.Analysis.BoundedBasis
import OAI.NumberTheory.Transcendence.Tensor.Flat.Profile
import OAI.NumberTheory.Transcendence.TateAlgebra.ScalarFunctions
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Mesh

/-!
# Interpolation by compressed powers

Credits in particular Steam Packed (and, underlying that,
Haar Dictionary); import all above for private `compress`.
Also credits Coin.Disk, Spot.Power.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection

open Puiseux Tensor Filter Bornology

/-! ## Compress the sample cloud -/

variable {E I : Type} [NontriviallyNormedField E] [CompleteSpace E] [Fintype I]

/-- Domination of every scalar observation by sample observations
implies finite reconstruction; combine Auerbach pivots with
vanishing transfer. -/
private lemma flash {A : Set (I → E)} (hb : IsBounded A) (y : I → E)
    (h : ∀ (r : I → E) (m : ℝ),
      (∀ x ∈ A, ‖r ⬝ᵥ x‖ ≤ m) → ‖r ⬝ᵥ y‖ ≤ m) :
    ∃ (L : Type) (_ : Fintype L), Fintype.card L ≤ Fintype.card I ∧
      ∃ (x : L → I → E) (c : L → E), (∀ l, x l ∈ A) ∧
      (∀ l, ‖c l‖ ≤ 2) ∧ y = ∑ l, c l • x l := by
  classical
  obtain ⟨L,_,_,card,x,hx,dual,span⟩ := OAI.Analysis.exists_spanning_family_norm_coeff_le_two hb
  rw [Module.finrank_fintype_fun_eq_card] at card
  choose r hr using dual
  refine ⟨L, inferInstance, card, x, fun l => r l ⬝ᵥ y, hx, fun l => ?_, ?_⟩
  · apply h
    intro z hz
    obtain ⟨c,hc,rfl⟩ := span z hz
    simpa [dotProduct_sum, dotProduct_smul, hr] using hc l
  · funext i
    let d : I → E := Pi.single i 1 - ∑ l, x l i • r l
    have val (z : I → E) : d ⬝ᵥ z = z i - (∑ l, (r l ⬝ᵥ z) • x l) i := by
      simp [d, sub_dotProduct, sum_dotProduct, smul_dotProduct, mul_comm]
    rw [← sub_eq_zero, ← val]
    refine norm_le_zero_iff.mp (h d _ fun z hz => ?_)
    obtain ⟨c,_,rfl⟩ := span z hz
    simp [val, dotProduct_sum, dotProduct_smul, hr]

/-! ## Interpolating Auerbach-wise -/

variable {K J : Type} [Field K] [Fintype J]
    {σ : K →+* E} {z : J → E} {S : Set (J → E)}

@[expose] public def viewAt (σ : K →+* E) (z : J → E) (G : I → Puiseux J K)
    (u : J → E) (i : I) : E :=
  eval σ (z * u) (G i)

omit [CompleteSpace E] [Fintype I] in
private lemma view_eq (G : I → Puiseux J K) (u i) :
    viewAt σ z G u i = photo (term σ z (G i)) u := by
  unfold viewAt eval photo term mon
  simp [mul_zpow, Finset.prod_mul_distrib, mul_assoc]

omit [CompleteSpace E] in
private lemma abs_turn {g} (hg : Absolute σ z g) {u} (hu : u ∈ torus J E) :
    Absolute σ (z * u) g where
  regular i hi j hj := hg.regular i hi j ((mul_eq_zero.mp hj).resolve_right <|
    norm_ne_zero_iff.mp ((hu j).symm ▸ one_ne_zero))
  summable := by
    simpa [term, mon, mul_zpow, Finset.prod_mul_distrib, mul_assoc]
      using photo_spots hg.summable hu

omit [CompleteSpace E] [Fintype I] in
private lemma view_bounded {G : I → Puiseux J K} (hg : ∀ i, Absolute σ z (G i))
    (hS : S ⊆ torus J E) : IsBounded (viewAt σ z G '' S) := by
  let ball (i) := Metric.closedBall (0 : E) (∑' k, ‖term σ z (G i) k‖)
  have hb : IsBounded (Set.univ.pi ball) :=
    isBounded_pi.mpr (.inr fun _ => Metric.isBounded_closedBall)
  apply hb.subset
  rintro _ ⟨u, hu, rfl⟩ i _
  rw [view_eq, photo]
  dsimp only [ball]
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (norm_tsum_le_tsum_norm (photo_spots (hg i).summable (hS hu))).trans ?_
  simp [mon_light (hS hu)]

/-- Either a Laurent coefficient or an evaluation. -/
@[expose] public def Exposure (σ : K →+* E) (z : J → E) (f : Puiseux J K → E) : Prop :=
  (∃ a, f = fun g => term σ z g a) ∨
    ∃ u ∈ torus J E, f = eval σ (z * u)

private lemma observes {G : I → Puiseux J K} (hg : ∀ i, Absolute σ z (G i))
    (hS : Sees S) {f} (hf : Exposure σ z f) (r : I → E) (m : ℝ)
    (h : ∀ x ∈ viewAt σ z G '' S, ‖r ⬝ᵥ x‖ ≤ m) :
    ‖r ⬝ᵥ (f ∘ G)‖ ≤ m := by
  let c := fun a => ∑ i, r i * term σ z (G i) a
  have hc : Summable fun a => ‖c a‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun _ => norm_sum_le ..) ?_
    exact summable_sum fun i _ => by simpa using (hg i).summable.mul_left ‖r i‖
  have see (u) (hu : u ∈ torus J E) : photo c u = r ⬝ᵥ viewAt σ z G u := by
    unfold photo
    apply HasSum.tsum_eq
    simp only [c, Finset.sum_mul, mul_assoc]
    refine hasSum_sum fun i _ => HasSum.mul_left _ ?_
    rw [view_eq]
    exact (photo_spots (hg i).summable hu).of_norm.hasSum
  have det := hS.detect (r := m) hc fun u hu =>
    (see u (hS.unit hu)).symm ▸ h _ ⟨u,hu,rfl⟩
  rcases hf with ⟨a,rfl⟩ | ⟨u, hu, rfl⟩
  · exact det.1 a
  · change ‖r ⬝ᵥ viewAt σ z G u‖ ≤ _
    rw [← see u hu]
    exact det.2 _ hu

/-! ## Histogram compression -/

variable {X : Type} [Fintype X] {F : X → Puiseux J K}

omit [CompleteSpace E] [Fintype X] in
private lemma raised (hF : ∀ x, Absolute σ z (F x)) (l w) :
    Absolute σ z (tpow F l w) :=
  (absoluteRing σ z).prod_mem fun _ _ => hF _

omit [Fintype X] in
private lemma raised_eval (hF : ∀ x, Absolute σ z (F x)) (l : ℕ)
    {u} (hu : u ∈ torus J E) :
    viewAt σ z (tpow F l) u = tpow (viewAt σ z F u) l := by
  let x (i) : absoluteRing σ (z * u) := ⟨F i, abs_turn (hF i) hu⟩
  funext w
  have h := map_prod (evalRingHom σ (z * u)) (fun i => x (w i)) Finset.univ
  change eval _ _ ((absoluteRing σ (z * u)).subtype _) = _ at h
  rw [map_prod] at h
  exact h

private lemma encode (hF : ∀ x, Absolute σ z (F x)) (hS : Sees S)
    (l : ℕ) {f} (hf : Exposure σ z f) :
    ∃ (L : Type) (_ : Fintype L), Fintype.card L ≤ (l+1)^Fintype.card X ∧
      ∃ (u : L → J → E) (c : L → E),
      (∀ i, u i ∈ S) ∧ (∀ i, ‖c i‖ ≤ 2) ∧
      f ∘ tpow F l = ∑ i, c i • tpow (viewAt σ z F (u i)) l := by
  classical
  let idx := Set.range (@wordType X l)
  choose rep hr using fun i : idx => i.property
  let label (w) : idx := Set.rangeFactorization _ w
  let G i := tpow F l (rep i)
  have back w : G (label w) = tpow F l w := by
    obtain ⟨e,he⟩ := perm_of_wordType_eq (g := w) (hr (label w))
    change (∏ i, F (rep (label w) i)) = ∏ i, F (w i)
    simpa only [he] using Equiv.prod_comp e (fun i => F (w i))
  have hg : ∀ i, Absolute σ z (G i) := fun _ => raised hF ..
  obtain ⟨L,_,card,x,c,hx,hc,eq⟩ :=
    flash (view_bounded hg hS.unit) _ (observes hg hS hf)
  choose u hu ex using hx
  refine ⟨L, inferInstance, card.trans ?_, u, c, hu, hc, ?_⟩
  · simpa using (Fintype.card_subtype_le (fun a => a ∈ idx))
  funext w
  have hi (i) : tpow (viewAt σ z F (u i)) l w = x i (label w) := by
    rw [← raised_eval hF _ (hS.unit (hu i)), ← ex]
    unfold viewAt; rw [back]
  simpa only [Function.comp_apply, back, Finset.sum_apply, Pi.smul_apply, hi]
    using congrFun eq (label w)

/-! ## Paying -/

namespace ModelSequence

variable (P : ModelSequence E X)

omit [CompleteSpace E] [Fintype X] in
private lemma cost_nn (l) (x) : 0 ≤ P.cost l x := by
  rcases eq_or_ne x 0 with e|e
  · exact (e.symm ▸ (P.zero _).ge)
  exact (P.positive l e).le

omit [CompleteSpace E] [Fintype X] in
public lemma fee_nn (x) : 0 ≤ P.fee x := by
  simpa [P.power] using P.cost_nn 1 (tpow x 1)

public lemma pay (hF : ∀ x, Absolute σ z (F x)) (hS : Sees S)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ u ∈ S, P.fee (viewAt σ z F u) ≤ r)
    {f} (hf : Exposure σ z f) (l : ℕ) :
    P.cost l (f ∘ tpow F l) ≤ ((l:ℝ)+1) ^ P.loss * r ^ l := by
  classical
  by_cases l0 : l = 0
  · subst l
    have simple : f 1 = 0 ∨ f 1 = 1 := by
      rcases hf with ⟨i,rfl⟩ | ⟨_,_,rfl⟩
      · by_cases i0 : i = 0 <;> simp [term, i0]
      · exact .inr eval_one
    have s (w) : (f ∘ tpow F 0) w = f 1 := by simp
    rcases simple with hf0|hf1
    · rw [show f ∘ tpow F 0 = 0 from funext fun w => (s w).trans hf0, P.zero]; positivity
    · have e : f ∘ tpow F 0 = tpow (0 : X → E) 0 := by
        funext w; rw [s, hf1]; simp
      simp [e, P.power]
  obtain ⟨L,_,card,u,c,hu,hc,eq⟩ := encode hF hS l hf
  rw [eq]
  rcases isEmpty_or_nonempty L with hem|hne
  · rw [Finset.univ_eq_empty, Finset.sum_empty, P.zero]
    positivity
  rw [loss, Real.rpow_add (by positivity), mul_comm (_ ^ P.t), mul_assoc,
    Real.rpow_natCast_mul (by positivity)]
  refine (P.batch _ _ (r := ((l:ℝ)+1)^P.t * r^l) (fun i => ?_)).trans ?_
  · rw [P.scale, P.power]
    have hi := (hc i).trans (show 2 ≤ (l:ℝ) + 1 by
      exact_mod_cast (by omega : 2 ≤ l + 1))
    exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hi P.t_pos.le)
      (pow_le_pow_left₀ (P.fee_nn _) (h _ (hu i)) l)
      (pow_nonneg (P.fee_nn _) _) (by positivity)
  · exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast card) P.c_nn)
      (by positivity)

public lemma max_principle (hF : ∀ x, Absolute σ z (F x)) (hS : Sees S)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ u ∈ S, P.fee (viewAt σ z F u) ≤ r)
    (u) (hu : u ∈ torus J E) :
    P.fee (viewAt σ z F u) ≤ r := by
  classical
  have hc : 0 ≤ P.loss :=
    add_nonneg P.t_pos.le (mul_nonneg (Nat.cast_nonneg _) P.c_nn)
  apply Flat.Profile.le_of_slow Unit hr hc
  intro l
  rw [← P.power, ← raised_eval hF _ hu, mul_comm P.loss,
    Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), rpow_bits,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_unit, pow_one,
    Nat.cast_add, Nat.cast_one, mul_comm (r^l)]
  exact P.pay hF hS hr h (.inr ⟨u, hu, rfl⟩) l

/-! ### Supremum -/

omit [CompleteSpace E] in
private lemma fee_bounded {A : Set (X → E)} (hb : IsBounded A) :
    BddAbove (P.fee '' A) := by
  classical
  obtain ⟨m,mp,mh⟩ := hb.exists_pos_norm_le
  let I := Fin 1 → X
  let δ (i : I) : I → E := Pi.single i 1
  obtain ⟨B,hB⟩ := (Set.finite_range fun i => P.cost 1 (δ i)).bddAbove
  refine ⟨max 0 ((Fintype.card I : ℝ) ^ P.c * (m ^ P.t * B)), ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [← pow_one (P.fee x), ← P.power]
  have eq : tpow x 1 = ∑ i, tpow x 1 i • δ i := by
    funext j
    simp [δ, Pi.single_apply]
  rw [eq]
  rcases isEmpty_or_nonempty I with hem|hne
  · rw [Finset.univ_eq_empty, Finset.sum_empty, P.zero]
    exact le_max_left _ _
  refine le_max_of_le_right (P.batch _ _ fun i => ?_)
  rw [P.scale]
  have mm : ‖tpow x 1 i‖ ≤ m := by
    simpa using (norm_le_pi_norm x (i 0)).trans (mh x hx)
  exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) mm P.t_pos.le)
    (hB ⟨i,rfl⟩) (P.cost_nn _ _) (by positivity)

public lemma range (hF : ∀ x, Absolute σ z (F x))
    (eyes : Sees (torus J E)) (hz : ∀ j, z j ≠ 0) :
    ∃ r : ℝ, IsLUB ((fun u => P.fee (viewAt σ z F u)) '' torus J E) r ∧ 0 ≤ r ∧
      (F ≠ 0 → 0 < r) := by
  let vals := (fun u => P.fee (viewAt σ z F u)) '' torus J E
  let r := sSup vals
  have hb : BddAbove vals := by
    simpa only [Set.image_image] using P.fee_bounded (view_bounded hF eyes.unit)
  have he : (1 : J → E) ∈ torus J E := fun j => norm_one
  have lub : IsLUB vals r := isLUB_csSup (Set.Nonempty.image _ ⟨_,he⟩) hb
  have nn : 0 ≤ r := (P.fee_nn _).trans (lub.1 ⟨_,he,rfl⟩)
  refine ⟨r,lub,nn,fun hn => ?_⟩
  by_contra! low
  apply hn
  funext x
  apply HahnSeries.ext
  funext a
  have free : term σ z (tpow F 1 (fun _ => x)) a = 0 := by
    have pay := P.pay hF eyes nn (fun u hu => lub.1 ⟨_,hu,rfl⟩) (.inl ⟨a,rfl⟩) 1
    rw [pow_one, le_antisymm low nn, mul_zero] at pay
    have e := mt (P.positive 1) (not_lt.mpr pay)
    exact congrFun (not_not.mp e) _
  have muz : mon z a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => zpow_ne_zero _ (hz _)
  simpa [term, muz] using free

end ModelSequence

/-! ## Returning to the unit torus -/

open Real in
omit [Fintype X] [CompleteSpace E] in
private lemma broad_abs [IsAlgClosed E] {G : X → Puiseux J E}
    (hb : Broad G) (x) : Absolute (.id E) 1 (G x) := by
  obtain ⟨R,m,hR,h⟩ := hb
  choose w hw hw' using fun j => TateAlgebra.W.norm_gt_one (K := E) (hR j)
  have nz (j) : w j ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans (hw j))
  obtain ⟨b,B⟩ := h x w nz hw'
  let d j := log ‖w j‖
  have hwgt (i) : ‖(G x).coeff i‖ ≤ exp (b - depth 1 d (i+m)) := by
    have eq (j) : ‖w j‖ = rad 1 (-d) j := by
      simp [rad,d,exp_log (norm_pos_iff.mpr (nz j))]
    have hit : ‖(G x).coeff i * mon w (i+m)‖ ≤ exp b :=
      (B (Set.mem_range_self i)).trans (le_trans (by linarith) (add_one_le_exp b))
    rwa [norm_mul, norm_mon _ eq, depth_neg_left, neg_neg,
      ← le_div_iff₀ (exp_pos _), ← exp_sub] at hit
  obtain ⟨a,ha⟩ := Puiseux.bddBelow (G x)
  constructor
  · simp
  simp [term, mon]
  refine summable_of_sum_le (fun _ => norm_nonneg _)
    (fun s => sum_le_geo (h := d) 1 (fun j => log_pos (hw j)) (-a) s
      (c := b + depth 1 d (-a) - depth 1 d m) (fun i hi => ?_))
  refine ⟨?_, (hwgt i).trans ?_⟩
  · exact sub_nonneg.mpr (ha (norm_pos_iff.mp hi))
  · rw [depth_add_right, depth_add_right]
    exact exp_le_exp.mpr (by linarith)

omit [Fintype X] [CompleteSpace E] in
private lemma view_sample (G : X → Puiseux J E) :
    viewAt (.id E) 1 G = sample G := by
  unfold viewAt sample
  simp

/-- Sup capture, requiring only scalar detection on the torus. -/
private lemma keeps [IsAlgClosed E] (eyes : Sees (torus J E))
    (G : X → Puiseux J E) (P : ModelSequence E X) (h : Broad G) :
    ∃ r, Captures G P r := by
  obtain ⟨r,sup,nn,pos⟩ := P.range (broad_abs h) eyes (fun _ => one_ne_zero)
  refine ⟨r, ?_, ?_, pos, ?_⟩
  · intro z hz x
    simpa using abs_turn (broad_abs h x) (show z ∈ torus J E from hz)
  · simpa only [view_sample, torus] using sup
  · intro l _ _ _ hle i
    refine (hle _).trans ?_
    have low := P.pay (broad_abs h) eyes nn (fun u hu => sup.1 ⟨u,hu,rfl⟩)
      (.inl ⟨i,rfl⟩) l
    simpa [Function.comp_def, term, mon] using low

variable {p : ℕ} [Fact p.Prime]

public lemma eyes_finite : Sees (torus J ℂ_[p]) := by
  apply Rich.sees
  obtain ⟨s⟩ := Spur_nonempty p
  exact ⟨.rfl, fun _ _ => ⟨fun _ i => s.seq i,
    fun _ _ => s.unit _, fun _ _ _ hij => s.distinct (Fin.val_injective.ne hij),
    fun _ _ => s.unit _⟩⟩

omit [Fintype J] in
private lemma bright {b : ℕ} (s : ℕ → Spur p)
    (slot : J ↪ Fin b) (e : J → ℕ+) (v) (hv : v ∈ torus J ℂ_[p]) (a) :
    (fun j => v j * jet s a (slot j) ^ (e j).val) ∈ torus J ℂ_[p] := by
  intro j; simp [jet, hv j, Spur.unit]

public lemma ModelSequence.rebound {b : ℕ} (s : ℕ → Spur p)
    (slot : J ↪ Fin b) (e : J → ℕ+) (v) (hv : v ∈ torus J ℂ_[p])
    {G : X → Puiseux J ℂ_[p]} (hg : ∀ x, Absolute (.id _) 1 (G x))
    (P : ModelSequence ℂ_[p] X) (m : ℝ)
    (h : ∀ᶠ a in spurUF s b,
      P.fee (sample G fun j => v j * jet s a (slot j) ^ (e j).val) ≤ m) :
    ∀ w ∈ torus J ℂ_[p], P.fee (sample G w) ≤ m := by
  let A := {w ∈ torus J ℂ_[p] | P.fee (sample G w) ≤ m}
  have hr : Rich A :=
    richSamples s slot e v hv (fun _ hw => hw.1)
      (h.mono fun _ hw => ⟨bright s slot e v hv _, hw⟩)
  obtain ⟨_,hm⟩ := h.exists
  rw [← view_sample]
  exact P.max_principle hg hr.sees ((P.fee_nn _).trans hm)
    (fun w hw => by rw [view_sample]; exact hw.2)

/-- *p-adic Schanuel* Lemma 8.3 -/
public theorem torusCapture : TorusCapture where
  infinity := keeps eyes_arch
  finite := by
    intro _ _ _ _ _ _ G P h
    obtain ⟨r,c⟩ := keeps eyes_finite G P h
    refine ⟨r, c, fun s b slot e v hv => tendsto_order.mpr ⟨fun m hm => ?_, fun m hm => ?_⟩⟩
    · refine Ultrafilter.frequently_iff_eventually.mp fun hn => hm.not_ge
        (c.sup.2 ?_)
      rintro _ ⟨w, hw, rfl⟩
      exact P.rebound s slot e v hv (broad_abs h) m
        (hn.mono fun _ hw => not_lt.mp hw) w hw
    · exact .of_forall fun _ => lt_of_le_of_lt
        (c.sup.1 ⟨_, bright s slot e v hv _, rfl⟩) hm

end OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection
