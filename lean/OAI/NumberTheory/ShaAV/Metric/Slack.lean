module
public import OAI.NumberTheory.RankCircuits.EC.World
public import OAI.NumberTheory.ShaFiniteness.Green.Asum

/-!
# Slack functions

Multiplicative constants for adelic estimates. Equivalently, a real number
at each place of ℚ which is ≥ 1, equal to one at almost all places. Pointwise
order, product and max.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Filter

namespace SAV

/-- A slack factor at each place of ℚ, ≥ 1 and trivial almost everywhere. -/
structure Slack where
  toFun : World → ℝ
  one_le' : ∀ w, 1 ≤ toFun w
  wact' : ∀ w g, toFun (OAI.NumberTheory.ShaFiniteness.wact w g) = toFun w
  cofinite' : ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, toFun (.fin e) = 1

namespace Slack

instance : CoeFun Slack (fun _ => World → ℝ) := ⟨toFun⟩

@[ext]
lemma ext {c d : Slack} (h : ∀ w, c w = d w) : c = d := by
  cases c; cases d; congr; exact funext h

variable (c d : Slack)

@[mist_rule rhs] lemma one_le (w : World) : 1 ≤ c w := c.one_le' w

lemma pos (w : World) : 0 < c w := zero_lt_one.trans_le (c.one_le w)

lemma nonneg (w : World) : 0 ≤ c w := (c.pos w).le

@[simp] lemma wact (w : World) (g : AutC) : c (OAI.NumberTheory.ShaFiniteness.wact w g) = c w := c.wact' w g

lemma cofinite :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, c (.fin e) = 1 :=
  c.cofinite'


lemma same_inf (e e' : AutC) : c (.inf e) = c (.inf e') := by
  have : World.inf e = OAI.NumberTheory.ShaFiniteness.wact (.inf e') (e.trans e'.symm) := by
    simp [OAI.NumberTheory.ShaFiniteness.wact]; ext; simp
  rw [this, wact]

lemma same_fin {p : Nat.Primes} (e e' : ℂ ≃+* Cp p) : c (.fin e) = c (.fin e') := by
  have : World.fin e = OAI.NumberTheory.ShaFiniteness.wact (.fin e') (e.trans e'.symm) := by
    simp [OAI.NumberTheory.ShaFiniteness.wact]; ext; simp
  rw [this, wact]

lemma «over» (K : Amb) : Over K c := over_iff.mpr fun _ _ _ => c.wact ..

lemma wFinite_log : WFinite (fun w => Real.log (c w)) := by
  refine ⟨⟨⊥, inferInstance, fun _ _ h => congrArg _ (c.over ⊥ h)⟩, ?_⟩
  filter_upwards [c.cofinite] with p hp e
  rw [hp, Real.log_one]

def map₂ (f : ℝ → ℝ → ℝ) (hf : f 1 1 = 1)
    (hle : ∀ w, 1 ≤ f (c w) (d w)) : Slack where
  toFun w := f (c w) (d w)
  one_le' := hle
  wact' w g := by rw [wact, wact]
  cofinite' := by
    filter_upwards [c.cofinite, d.cofinite] with p hc hd e
    rw [hc, hd, hf]

lemma toFun_injective : Function.Injective toFun :=
  fun _ _ h => ext fun w => congrFun h w

instance : PartialOrder Slack := PartialOrder.lift toFun toFun_injective

variable {c d} in
lemma le_def : c ≤ d ↔ ∀ w, c w ≤ d w := .rfl

instance : One Slack :=
  ⟨⟨1, fun _ => le_rfl, fun _ _ => rfl, Eventually.of_forall fun _ _ => rfl⟩⟩


instance : Inhabited Slack := ⟨1⟩

instance : Mul Slack :=
  ⟨fun c d => c.map₂ d (· * ·) (one_mul _) fun w => one_le_mul_of_one_le_of_one_le
    (c.one_le w) (d.one_le w)⟩

instance : Pow Slack ℕ :=
  ⟨fun c n => c.map₂ c (fun x _ => x ^ n) (one_pow _) fun w => one_le_pow₀ (c.one_le w)⟩

instance : CommMonoid Slack :=
  Function.Injective.commMonoid toFun toFun_injective rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : IsOrderedMonoid Slack where
  mul_le_mul_left _ _ h c w := mul_le_mul_of_nonneg_right (h w) (c.nonneg w)

instance : OrderBot Slack where
  bot := 1
  bot_le c := c.one_le

instance : SemilatticeSup Slack where
  sup c d := c.map₂ d max (max_self 1) fun w => le_max_of_le_left (c.one_le w)
  le_sup_left _ _ _ := le_max_left ..
  le_sup_right _ _ _ := le_max_right ..
  sup_le _ _ _ hc hd w := max_le (hc w) (hd w)

@[simp, mist_rule] lemma one_apply (w : World) : (1 : Slack) w = 1 := rfl

@[simp, mist_rule] lemma mul_apply (w : World) : (c * d) w = c w * d w := rfl

@[simp, mist_rule] lemma pow_apply (n : ℕ) (w : World) : (c ^ n) w = (c w) ^ n := rfl

@[simp, mist_rule] lemma sup_apply (w : World) : (c ⊔ d) w = max (c w) (d w) := rfl

@[simp, mist_rule] lemma bot_apply (w : World) : (⊥ : Slack) w = 1 := rfl


@[simp] lemma prod_apply {ι : Type*} (s : Finset ι) (f : ι → Slack) (w : World) :
    (∏ i ∈ s, f i) w = ∏ i ∈ s, f i w := map_prod (⟨⟨(· w), rfl⟩, fun _ _ => rfl⟩ :
      Slack →* ℝ) f s

/-- Archimedean loss `r`, or 1 if larger. -/
def arch (r : ℝ) : Slack where
  toFun w := max 1 (w.loss r)
  one_le' _ := le_max_left ..
  wact' w g := by cases w <;> rfl
  cofinite' := .of_forall fun _ _ => max_self 1

@[simp, mist_rule] lemma arch_apply (r : ℝ) (w : World) :
    arch r w = max 1 (w.loss r) := rfl

lemma loss_le_arch (w : World) (r : ℝ) : w.loss r ≤ arch r w := le_max_right ..


lemma _root_.OAI.NumberTheory.ShaFiniteness.WFinite.finite_range {f : World → ℝ} (hf : WFinite f) :
    (Set.range f).Finite := by
  obtain ⟨K, _, hK⟩ := hf.field
  have h : {v : Place K | f (liftWorld v) ≠ 0}.Finite := hf.lift_cofinite hK
  apply ((h.image (fun v => f (liftWorld v))).insert 0).subset
  rintro _ ⟨w, rfl⟩
  rw [← hK.lift_place w]
  by_cases h0 : f (liftWorld (place K w)) = 0
  · exact Or.inl h0
  · exact Or.inr ⟨place K w, h0, rfl⟩

lemma finite_range : (Set.range c).Finite := by
  apply (c.wFinite_log.finite_range.image Real.exp).subset
  rintro _ ⟨w, rfl⟩
  exact ⟨_, ⟨w, rfl⟩, Real.exp_log (c.pos w)⟩

/-- A bound uniform across all worlds. -/
def bound : ℝ := ⨆ w, c w

lemma le_bound (w : World) : c w ≤ c.bound :=
  le_ciSup c.finite_range.bddAbove w

@[mist_rule rhs] lemma one_le_bound : 1 ≤ c.bound :=
  (c.one_le (.inf 1)).trans (c.le_bound _)

lemma bound_pos : 0 < c.bound := zero_lt_one.trans_le c.one_le_bound

lemma uniform {ι : Sort*} [Finite ι] (f : ι → Slack) : ∃ c, ∀ i, f i ≤ c :=
  (Set.finite_range f).bddAbove.imp fun _ h i => h ⟨i, rfl⟩


/-- Assemble from place bounds, taking max with 1. -/
def ofBounds (a : ℝ) (b : Nat.Primes → ℝ) (hb : ∀ᶠ p in Filter.cofinite, b p ≤ 1) :
    Slack where
  toFun w := max 1 (wbase a b w)
  one_le' _ := le_max_left ..
  wact' w g := by cases w <;> rfl
  cofinite' := hb.mono fun _ hp _ => max_eq_left hp

lemma ofBounds_inf (a b hb) (e : AutC) : ofBounds a b hb (.inf e) = max 1 a := rfl

lemma ofBounds_fin (a b hb) {p : Nat.Primes} (e : ℂ ≃+* Cp p) :
    ofBounds a b hb (.fin e) = max 1 (b p) := rfl

lemma exists_majorant {f : World → ℝ} (hb : BddAbove (Set.range f))
    (hf : ∀ᶠ p : Nat.Primes in Filter.cofinite, ∀ e : ℂ ≃+* Cp p, f (.fin e) ≤ 1) :
    ∃ c : Slack, ∀ w, f w ≤ c w := by
  classical
  obtain ⟨a, ha⟩ := hb
  let b (p : Nat.Primes) := if ∀ e : ℂ ≃+* Cp p, f (.fin e) ≤ 1 then 1 else a
  have hb : ∀ᶠ p in Filter.cofinite, b p ≤ 1 := hf.mono fun p hp => by simp [b, hp]
  refine ⟨ofBounds a b hb, ?_⟩
  rintro (e|e)
  · rw [ofBounds_inf]
    exact le_max_of_le_right (ha (Set.mem_range_self _))
  · rw [ofBounds_fin]
    apply le_max_of_le_right
    unfold b
    split
    · rename_i h; exact h e
    · exact ha (Set.mem_range_self _)


lemma exists_majorant_exp {f : World → ℝ} (hf : WFinite f) :
    ∃ c : Slack, ∀ w, Real.exp (f w) ≤ c w := by
  apply exists_majorant
  · rw [show (fun w => Real.exp (f w)) = Real.exp ∘ f from rfl, Set.range_comp]
    exact (hf.finite_range.image _).bddAbove
  · filter_upwards [hf.fin] with p hp e
    simp [hp]

lemma exists_majorant_v {x : ℂ} (hx : x ∈ alg) :
    ∃ c : Slack, ∀ w, w.v x ≤ c w := by
  obtain ⟨c, hc⟩ := exists_majorant_exp (.log_v hx)
  refine ⟨c, fun w => ?_⟩
  rcases eq_or_ne x 0 with rfl | h
  · simpa using c.nonneg w
  · simpa only [Real.exp_log (w.v.pos h)] using hc w

lemma exists_majorant_v_finite {ι : Sort*} [Finite ι] {x : ι → ℂ} (hx : ∀ i, x i ∈ alg) :
    ∃ c : Slack, ∀ w i, w.v (x i) ≤ c w := by
  choose c hc using fun i => exists_majorant_v (hx i)
  obtain ⟨d, hd⟩ := uniform c
  exact ⟨d, fun w i => (hc i w).trans (hd i w)⟩

end Slack
end SAV
