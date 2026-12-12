module

public import OAI.NumberTheory.Transcendence.Modularity.Galois
public import OAI.NumberTheory.Transcendence.Arith.Local.ModCyc
public import OAI.NumberTheory.Transcendence.Arith.ArchCyc
public import OAI.NumberTheory.Transcendence.Arith.Local.Frob

/-!
# Frobenius, cyclotomic and local Artin
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local

open Filter Topology

variable (p q : Nat.Primes)

def unitIn : ℤ_[q]ˣ →* ℚ_[q]ˣ :=
  Units.map (algebraMap ℤ_[q] ℚ_[q]).toMonoidHom

lemma val_unitIn (x : ℤ_[q]ˣ) : (unitIn q x).val = x.val := rfl

lemma unitIn_injective : Function.Injective (unitIn q) :=
  fun _ _ h ↦ Units.ext (Subtype.ext (congrArg Units.val h))

lemma continuous_unitIn : Continuous (unitIn q) :=
  Units.continuous_map (continuous_algebraMap ..)

@[simp] lemma val_primeElt : (primeElt q).val = q.val := rfl

variable {q}

lemma valuation_eq_iff (x y : ℚ_[q]ˣ) : x.val.valuation = y.val.valuation ↔ ‖x.val‖ = ‖y.val‖ := by
  rw [Padic.norm_eq_zpow_neg_valuation x.ne_zero, Padic.norm_eq_zpow_neg_valuation y.ne_zero,
    (zpow_right_strictMono₀ (by exact_mod_cast q.2.one_lt)).injective.eq_iff, neg_inj]

@[simp] lemma valuation_unitIn (x : ℤ_[q]ˣ) : (unitIn q x).val.valuation = 0 := by
  have := (valuation_eq_iff (unitIn q x) 1).mpr
  simp only [Units.val_one, norm_one, Padic.valuation_one] at this
  exact this (PadicInt.isUnit_iff.mp x.isUnit)

lemma continuous_valuation : Continuous (fun x : ℚ_[q]ˣ ↦ x.val.valuation) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ tendsto_const_nhds.congr' ?_
  have lo : IsOpen {y : ℚ_[q] | ‖x.val‖ ≤ ‖y‖} := by
    simpa [Set.compl_ofPred, Metric.ball] using
      (IsUltrametricDist.isClosed_ball (x := (0 : ℚ_[q])) (r := ‖x.val‖)).isOpen_compl
  have hi : IsOpen {y : ℚ_[q] | ‖y‖ ≤ ‖x.val‖} := by
    simpa [Metric.closedBall] using
      IsUltrametricDist.isOpen_closedBall (0 : ℚ_[q]) (norm_ne_zero_iff.mpr x.ne_zero)
  filter_upwards [((lo.inter hi).preimage Units.continuous_val).mem_nhds (x := x) (by simp)]
  exact fun y h ↦ (valuation_eq_iff _ _).mpr (le_antisymm h.1 h.2)

lemma exists_unitPart (x : ℚ_[q]ˣ) :
    ∃ y, unitIn q y = x * primeElt q ^ (-x.val.valuation) := by
  let z := x * primeElt q ^ (-x.val.valuation)
  have hz : ‖z.val‖ = 1 := by
    simpa using (valuation_eq_iff z 1).mp (by
      unfold z
      rw [Units.val_mul, Padic.valuation_mul (Units.ne_zero _) (Units.ne_zero _)]
      simp [Units.val_zpow_eq_zpow_val, Padic.valuation_zpow])
  let w : ℤ_[q] := ⟨z.val, hz.le⟩
  have hu : IsUnit w := PadicInt.isUnit_iff.mpr hz
  exact ⟨hu.unit, Units.ext rfl⟩

def unitPart (q : Nat.Primes) : ℚ_[q]ˣ →* ℤ_[q]ˣ where
  toFun x := (exists_unitPart x).choose
  map_one' := by
    apply unitIn_injective q
    rw [(exists_unitPart _).choose_spec]
    simp
  map_mul' x y := by
    apply unitIn_injective q
    rw [map_mul, (exists_unitPart _).choose_spec, (exists_unitPart _).choose_spec,
      (exists_unitPart _).choose_spec, Units.val_mul, Padic.valuation_mul x.ne_zero y.ne_zero,
      neg_add, zpow_add]
    ac_rfl

lemma unitIn_unitPart (x : ℚ_[q]ˣ) :
    unitIn q (unitPart q x) = x * primeElt q ^ (-x.val.valuation) :=
  (exists_unitPart x).choose_spec

@[simp] lemma unitPart_unitIn (x : ℤ_[q]ˣ) : unitPart q (unitIn q x) = x := by
  apply unitIn_injective q
  simp [unitIn_unitPart]

@[simp] lemma unitPart_primeElt : unitPart q (primeElt q) = 1 := by
  apply unitIn_injective q
  simp [unitIn_unitPart]

lemma unitIn_unitPart_mul (x : ℚ_[q]ˣ) :
    unitIn q (unitPart q x) * primeElt q ^ x.val.valuation = x := by
  rw [unitIn_unitPart, zpow_neg, inv_mul_cancel_right]

lemma continuous_unitPart (q : Nat.Primes) : Continuous (unitPart q) := by
  apply ((continuous_unitIn q).isClosedEmbedding (unitIn_injective q)).isEmbedding.continuous_iff.mpr
  simp only [Function.comp_def, unitIn_unitPart]
  exact continuous_id.mul ((continuous_of_discreteTopology (f := fun n : ℤ => primeElt q ^ (-n))).comp
    continuous_valuation)

lemma isArt_iff (x : ℚ_[q]ˣ) (g : GQp q) :
    IsArt q x g ↔ (∃ f : GQp q, IsGeoFrob f⁻¹ q ∧ g * (f ^ x.val.valuation)⁻¹ ∈ inertia q) ∧
      cyc q g = (unitPart q x)⁻¹ := by
  unfold IsArt
  dsimp only
  rw [← (unitIn_injective q).eq_iff, map_inv, unitIn_unitPart, zpow_neg, mul_inv_rev, inv_inv,
    ← mul_left_inj (a := x), inv_mul_cancel_right, Units.ext_iff, Units.val_mul, val_unitIn,
    Units.val_zpow_eq_zpow_val, val_primeElt]

lemma isArt_art (x : ℚ_[q]ˣ) : IsArt q x (art q x) := by
  apply Classical.epsilon_spec
  obtain ⟨f, hf⟩ := exists_geoFrob q
  let t := f⁻¹ ^ x.val.valuation
  obtain ⟨i, hi, he⟩ := cyc_inertia_surjective q ((unitPart q x)⁻¹ * (cyc q t)⁻¹)
  refine ⟨i * t, (isArt_iff ..).mpr ⟨⟨f⁻¹, by simpa, ?_⟩, ?_⟩⟩
  · change i * t * t⁻¹ ∈ _
    rwa [mul_inv_cancel_right]
  · rw [map_mul, he, inv_mul_cancel_right]

lemma cyc_art (x : ℚ_[q]ˣ) : cyc q (art q x) = (unitPart q x)⁻¹ :=
  ((isArt_iff ..).mp (isArt_art x)).2

lemma cyc_art_unit (x : ℤ_[q]ˣ) : cyc q (art q (unitIn q x)) = x⁻¹ := by
  rw [cyc_art, unitPart_unitIn]

lemma art_unit_mem (x : ℤ_[q]ˣ) : art q (unitIn q x) ∈ inertia q := by
  obtain ⟨f, -, hf⟩ := ((isArt_iff ..).mp (isArt_art (unitIn q x))).1
  simpa using hf

lemma isGeoFrob_Frob (q : Nat.Primes) : IsGeoFrob (Frob q)⁻¹ q := by
  obtain ⟨f, hf, he⟩ := ((isArt_iff ..).mp (isArt_art (primeElt q))).1
  rw [val_primeElt, Padic.valuation_p, zpow_one] at he
  simpa [mul_inv_rev, Frob] using hf.mul_inertia ((inertia q).inv_mem he)

lemma cyc_Frob (q : Nat.Primes) : cyc q (Frob q) = 1 := by
  simp [Frob, cyc_art]

lemma cycQ_FrobQ {p : Nat.Primes} (h : q ≠ p) : (cycQ p (FrobQ q)).val = q.val := by
  simpa [FrobQ, loc] using
    (isGeoFrob_Frob q).cycQ_inv (embed q) (show q.val ≠ p.val from fun e ↦ h (Subtype.ext e))

lemma modCyc_FrobQ {n : ℕ} [NeZero n] (h : ¬ q.val ∣ n) :
    (modCyc n (FrobQ q)).val = q.val := by
  simpa [FrobQ, loc] using (isGeoFrob_Frob q).modCyc_inv (embed q) h

lemma mul_inv_mem_inertia_iff (g h : GQp q) :
    g * h⁻¹ ∈ inertia q ↔ residueAction q g = residueAction q h := by
  rw [← ker_residueAction, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]

lemma residueAction_of_isGeoFrob {f : GQp q} (hf : IsGeoFrob f⁻¹ q) :
    residueAction q f = residueAction q (Frob q) :=
  (mul_inv_mem_inertia_iff _ _).mp (by
    simpa using hf.inv_mul_mem_inertia (isGeoFrob_Frob q))

lemma isArt_iff_pair (x : ℚ_[q]ˣ) (g : GQp q) :
    IsArt q x g ↔
      residueAction q g = residueAction q (Frob q) ^ x.val.valuation ∧
      cyc q g = (unitPart q x)⁻¹ := by
  rw [isArt_iff]
  simp only [mul_inv_mem_inertia_iff, map_zpow]
  refine and_congr_left fun _ ↦ ⟨?_, fun h ↦ ⟨_, isGeoFrob_Frob _, h⟩⟩
  rintro ⟨f, hf, he⟩
  rw [he, residueAction_of_isGeoFrob hf]

lemma residueAction_art (x : ℚ_[q]ˣ) :
    residueAction q (art q x) = residueAction q (Frob q) ^ x.val.valuation :=
  ((isArt_iff_pair _ _).mp (isArt_art x)).1

lemma IsArt.mul {x y : ℚ_[q]ˣ} {g h : GQp q} (hx : IsArt q x g) (hy : IsArt q y h) :
    IsArt q (x*y) (g*h) := by
  rw [isArt_iff_pair] at *
  simp [hx.1, hx.2, hy.1, hy.2, Padic.valuation_mul x.ne_zero y.ne_zero, zpow_add,
    mul_comm ((unitPart q y)⁻¹)]

lemma frequently_FrobQ [FrobeniusDensity] {x : GQ} {s : Set GQ} (hs : s ∈ 𝓝 x) :
    ∃ᶠ q in cofinite, ∃ g, g * FrobQ q * g⁻¹ ∈ s := by
  intro h
  obtain ⟨w, hw, u, hu, hwu⟩ := mem_nhds_prod_iff.mp
    ((continuous_mul.tendsto ((1 : GQ), x)) (by simpa using hs))
  let y : GK ⊥ := ⟨x⁻¹, by simp [GK_bot]⟩
  have hmem : (fun z : GK ⊥ ↦ (z : GQ)⁻¹) ⁻¹' u ∈ 𝓝 y :=
    (continuous_subtype_val.inv.tendsto y) (by simpa [y])
  obtain ⟨z, ⟨q, ⟨hno, hi⟩, ι, -, f, hf, he⟩, hz⟩ :=
    (FrobeniusDensity.dense ⊥ _ (h.and (eventually_resQ_mem hw))).inter_nhds_nonempty hmem
  rw [isGeoFrobAt_bot] at hf
  have hf' : resQ ι (Frob q) ∈ s := by
    have h1 := hi ι (Frob q * f) (by simpa using (isGeoFrob_Frob q).inv_mul_mem_inertia hf)
    have h2 : resQ ι (Frob q * f) * (z : GQ)⁻¹ ∈ s :=
      hwu (a := (_, _)) ⟨h1, hz⟩
    rwa [map_mul, he, mul_inv_cancel_right] at h2
  obtain ⟨g, rfl⟩ := exists_gq_comp (embed q) ι
  rw [resQ_pre] at hf'
  exact hno ⟨g⁻¹, by rw [inv_inv]; exact hf'⟩

lemma dense_FrobQ [FrobeniusDensity] (P : Nat.Primes → Prop)
    (h : ∀ᶠ q in cofinite, P q) :
    Dense {σ | ∃ q g, P q ∧ σ = g * FrobQ q * g⁻¹} := by
  intro x
  rw [mem_closure_iff_nhds]
  intro s hs
  obtain ⟨q, ⟨g, hg⟩, hq⟩ := ((frequently_FrobQ hs).and_eventually h).exists
  exact ⟨_, hg, q, g, hq, rfl⟩

lemma continuous_loc : Continuous (loc q) := continuous_resQ _

lemma cycQ_loc (g : GQp q) : cycQ q (loc q g) = cyc q g := cycQ_resQ _ _

lemma cycQ_conjQ : cycQ p conjQ = -1 := by
  refine Units.ext (PadicInt.ext_of_toZModPow.mp fun n ↦ ?_)
  simp [cycQ_toZModPow, modCyc_conjQ]

lemma cycMod_conjQ : cycMod p conjQ = -1 := by
  apply Units.ext
  simp [cycMod, cycQ_conjQ]


lemma isArt_iff_exists (x : ℚ_[q]ˣ) (g : GQp q) :
    IsArt q x g ↔ ∃ (n : ℤ) (i : GQp q), i ∈ inertia q ∧ g = Frob q ^ n * i ∧
      x = primeElt q ^ n * unitIn q ((cyc q i)⁻¹) := by
  rw [isArt_iff_pair]
  constructor
  · rintro ⟨hg, hc⟩
    refine ⟨x.val.valuation, (Frob q ^ x.val.valuation)⁻¹ * g, ?_, by group, ?_⟩
    · rw [← ker_residueAction, MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hg, inv_mul_cancel]
    · rw [map_mul, map_inv (cyc q), map_zpow, cyc_Frob, one_zpow, inv_one, one_mul, hc, inv_inv,
        mul_comm, unitIn_unitPart_mul]
  · rintro ⟨n, i, hi, rfl, rfl⟩
    rw [← ker_residueAction, MonoidHom.mem_ker] at hi
    rw [Units.val_mul, Padic.valuation_mul (Units.ne_zero _) (Units.ne_zero _), valuation_unitIn]
    simp [hi, cyc_Frob, Padic.valuation_zpow]

lemma IsArt.cycQ_ne {p : Nat.Primes} {x : ℚ_[q]ˣ} {g : GQp q} (ha : IsArt q x g)
    (h : q ≠ p) : ((cycQ p (loc q g)).val : ℚ_[p]) = (q.val : ℚ_[p]) ^ x.val.valuation := by
  have hi : g * (Frob q ^ x.val.valuation)⁻¹ ∈ inertia q := by
    rw [mul_inv_mem_inertia_iff, map_zpow]
    exact ((isArt_iff_pair _ _).mp ha).1
  have hc : cycQ p (loc q (g * (Frob q ^ x.val.valuation)⁻¹)) = 1 :=
    cycQ_inertia _ hi (fun e ↦ h (Subtype.ext e))
  rw [map_mul, map_inv, map_zpow, map_mul, map_inv, map_zpow, mul_inv_eq_one] at hc
  rw [hc, ← val_unitIn p, map_zpow, Units.val_zpow_eq_zpow_val, val_unitIn, ← FrobQ,
    cycQ_FrobQ h, PadicInt.coe_natCast]

end OAI.NumberTheory.Transcendence.Modularity
