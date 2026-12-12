module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.Height
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.AuxiliaryEstimates

/-! # Coherent sequences

Say a complex sequence is coherent if it has low height and if all
places in certain packets of positive mass see very nearly the original
sequence. A product-formula argument promotes this condition to a
field of controlled growth with an exact separation property.
See also `Shared.HeightScale` for related ideas with ordinary heights.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Filter MovingFlags

namespace Places.Law

variable (μ : Law)

public lemma h_int_le_norm (z : ℤ) : μ.h z ≤ |(z : ℝ)| := by
  have h (v : Place) : v.abv z ≤ Real.exp (v.a * |(z : ℝ)|) :=
    (v.int_le z).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Real.log_le_self (abs_nonneg _)) v.a_nonneg))
  simpa only [mean_mul_const, id_eq, mean_a, one_mul] using
    μ.h_le (.mul_const .a _) (fun v => mul_nonneg v.a_nonneg (abs_nonneg _)) h

public lemma exists_small {x : ℂ} {S : Set Arch} {R : ℝ}
    (h : μ.h x < μ.mass S * R) :
    ∃ σ ∈ S, ‖σ x‖ ≤ Real.exp R := by
  classical
  by_contra! hb
  have hf : Light (fun v => max (v.log x) 0) := .max (.log x) .zero
  apply h.not_ge
  unfold mass Law.h
  rw [← mean_mul_const, mean_apply]
  refine le_add_of_le_of_nonneg ?_ (μ.fin_nonneg hf.fin (fun _ => le_max_right ..))
  refine μ.arch_mono (((ArchLogBounded.const 1).indicator S).mul_const _) hf.arch ?_
  intro σ
  by_cases hs : σ ∈ S
  · rw [Set.indicator_of_mem hs, one_mul]
    exact Real.exp_le_exp.mp ((hb σ hs).le.trans ((Place.arch σ).le_exp_max_log x))
  · rw [Set.indicator_of_notMem hs, zero_mul]
    exact le_max_right ..

end Places.Law

namespace Approximation

open Places

@[expose] public section

/-- Parameters for the coherent sequence construction. -/
structure Bundle (U : Ultrafilter ℕ) where
  k : LogScale U
  η : ℝ
  pos : 0 < η
  small : η < 1
  μ : ℕ → Law
  S : ℕ → Set Arch
  center (n) : 1 ∈ S n
  mass (n) : k.height n ^ (2 * η - 1) ≤ (μ n).mass (S n)

end

namespace Bundle

variable {U : Ultrafilter ℕ} (B : Bundle U)

@[expose] public section

def tol := B.k.pow (1 + B.η) (add_pos one_pos B.pos)
def cap := B.k.pow (1 - B.η) (sub_pos.mpr B.small)

def visitor (σ : ℕ → Arch) : Prop := ∀ᶠ n in U, σ n ∈ B.S n

def view (U : Ultrafilter ℕ) (σ : ℕ → Arch) : UltraGerm U ℂ →+* UltraGerm U ℂ :=
  flash U (fun n => (σ n).toAlgHom.toRingHom)

def Light (x : UltraGerm U ℂ) : Prop :=
  B.k.log.Sub (Germ.map₂ (fun n => (B.μ n).h) (seqGerm U id) x)

structure Coherent (x : UltraGerm U ℂ) : Prop where
  light : B.Light x
  near (σ : ℕ → Arch) (h : B.visitor σ) : B.tol.Tiny (view U σ x - x)

end

public lemma view_fleck (σ : ℕ → Arch) (x : ℕ → ℂ) :
    view U σ (seqGerm U x) = seqGerm U (fun n => σ n (x n)) := rfl

public lemma light_fleck (x : ℕ → ℂ) :
    B.Light (seqGerm U x) ↔
      ∀ c : ℝ, 0 < c → ∀ᶠ n in U, (B.μ n).h (x n) ≤ B.k.height n ^ c := by
  change B.k.log.Sub (seqGerm U (fun n => (B.μ n).h (x n))) ↔ _
  simpa only [Real.norm_of_nonneg (Law.h_nonneg _ _)] using
    B.k.sub_log (fun n => (B.μ n).h (x n))

private lemma of_le (x : ℕ → ℂ) (r : ℕ → ℝ)
    (hr : B.k.log.Sub (seqGerm U r)) (h : ∀ n, (B.μ n).h (x n) ≤ r n) :
    B.Light (seqGerm U x) :=
  hr.mono (Germ.coe_le.mpr (.of_forall fun n =>
    calc ‖(B.μ n).h (x n)‖ = _ := Real.norm_of_nonneg (Law.h_nonneg _ _)
         _ ≤ _ := (h n).trans (le_abs_self _)))

section

variable {B} {x y : UltraGerm U ℂ}

private lemma Light.add (hx : B.Light x) (hy : B.Light y) : B.Light (x + y) := by
  induction x using Germ.inductionOn with | _ x =>
  induction y using Germ.inductionOn with | _ y =>
  exact of_le B (x+y) (fun n => Real.log 2 + ((B.μ n).h (x n) + (B.μ n).h (y n)))
    ((B.k.log.sub_const (Real.log 2)).add (LogScale.Good.add hx hy))
    (fun n => Law.h_add ..)

private lemma Light.mul (hx : B.Light x) (hy : B.Light y) : B.Light (x * y) := by
  induction x using Germ.inductionOn with | _ x =>
  induction y using Germ.inductionOn with | _ y =>
  exact of_le B (x*y) (fun n => (B.μ n).h (x n) + (B.μ n).h (y n))
    (LogScale.Good.add hx hy) (fun n => Law.h_mul ..)

private lemma Light.neg (hx : B.Light x) : B.Light (-x) := by
  induction x using Germ.inductionOn with | _ x =>
  exact of_le B (-x) _ hx (fun n => (Law.h_neg ..).le)

private lemma Light.inv (hx : B.Light x) : B.Light x⁻¹ := by
  induction x using Germ.inductionOn with | _ x =>
  exact of_le B x⁻¹ _ hx (fun n => (Law.h_inv ..).le)

/-- Product formula input: a light sequence looks small at some visitor. -/
private lemma Light.some_view (hx : B.Light x) :
    ∃ σ, B.visitor σ ∧ B.cap.Sub (view U σ x) := by
  induction x using Germ.inductionOn with | _ x =>
  have hη := B.pos
  have h : ∀ᶠ n in U, ∃ σ ∈ B.S n,
      ‖σ (x n)‖ ≤ Real.exp (B.k.height n ^ (1 - 3 * B.η / 2)) := by
    filter_upwards [(B.light_fleck x).mp hx (B.η/4) (by positivity),
      B.k.grows.eventually (eventually_gt_atTop 1)] with n h₁ h₂
    apply (B.μ n).exists_small
    have hk := one_pos.trans h₂
    refine h₁.trans_lt (lt_of_lt_of_le ?_
      (mul_le_mul_of_nonneg_right (B.mass n) (by positivity)))
    rw [← Real.rpow_add hk]
    exact Real.rpow_lt_rpow_of_exponent_lt h₂ (by linarith)
  obtain ⟨σ, hσ⟩ := h.choice
  refine ⟨σ, hσ.mono (fun _ h => h.1),
    (B.cap.sub_seqGerm (fun n => σ n (x n))).mpr ?_⟩
  intro c hc
  filter_upwards [hσ, B.k.pow_gap (show 1 - 3 * B.η / 2 < 1 - B.η by linarith) c⁻¹]
    with n h hg
  exact h.2.trans (Real.exp_le_exp.mpr ((inv_mul_le_iff₀ hc).mp hg))

end

private lemma gap (c : ℝ) : ∀ᶠ n in U, c * B.cap.height n ≤ B.tol.height n :=
  B.k.pow_gap (by linarith [B.pos] : 1-B.η < 1+B.η) c

namespace Coherent

variable {B} {x y : UltraGerm U ℂ}

private lemma low (hx : B.Coherent x) {σ} (hs : B.visitor σ) :
    B.cap.Low (view U σ x - x) :=
  ((hx.near σ hs).toLow.stepDn B.gap).toLow

public lemma tame (hx : B.Coherent x) : B.cap.Sub x := by
  obtain ⟨σ, hs, hg⟩ := hx.light.some_view
  simpa using hg.sub (hx.low hs).toSub

private lemma not_low (hx : B.Coherent x) (hx0 : x ≠ 0) : ¬ B.cap.Low x := by
  intro h
  obtain ⟨σ, hs, hg⟩ := hx.light.inv.some_view
  rw [map_inv₀] at hg
  have hv : B.cap.Low (view U σ x) := by simpa using (hx.low hs).add h
  exact (B.cap.low_iff_not_sub_inv ((map_ne_zero _).mpr hx0)).mp hv hg

public lemma separate (hx : B.Coherent x) (ht : B.tol.Tiny x) : x = 0 :=
  by_contra fun hx0 => hx.not_low hx0 (ht.toLow.stepDn B.gap).toLow

public lemma mild (hx : B.Coherent x) : B.tol.Mild x :=
  (hx.tame.toMild.stepUp B.gap).toMild

private lemma view_mild (hx : B.Coherent x) {σ} (hs : B.visitor σ) :
    B.tol.Mild (view U σ x) := by simpa using (hx.near σ hs).isMild.add hx.mild

private lemma add (hx : B.Coherent x) (hy : B.Coherent y) : B.Coherent (x+y) :=
  ⟨hx.light.add hy.light, fun σ hs => by
    rw [map_add, add_sub_add_comm]
    exact (hx.near σ hs).add (hy.near σ hs)⟩

private lemma neg (hx : B.Coherent x) : B.Coherent (-x) :=
  ⟨hx.light.neg, fun σ hs => by simpa [sub_eq_add_neg, add_comm] using (hx.near σ hs).neg⟩

private lemma mul_together {x' y' : UltraGerm U ℂ} (hx : B.tol.Tiny (x - x'))
    (hy : B.tol.Tiny (y - y')) (mx : B.tol.Mild x) (my : B.tol.Mild y') :
    B.tol.Tiny (x*y - x'*y') := by
  simpa [mul_sub, sub_mul] using (mx.mul_tiny hy).add (hx.tiny_mul my)

private lemma mul (hx : B.Coherent x) (hy : B.Coherent y) : B.Coherent (x*y) :=
  ⟨hx.light.mul hy.light, fun σ hs => by
    rw [map_mul]
    exact mul_together (hx.near σ hs) (hy.near σ hs) (hx.view_mild hs) hy.mild⟩

private lemma inv (hx : B.Coherent x) : B.Coherent x⁻¹ := by
  refine ⟨hx.light.inv, fun σ hs => ?_⟩
  by_cases h : x = 0
  · rw [h, inv_zero, map_zero, sub_self]; exact B.tol.good_zero
  have hv : view U σ x ≠ 0 := (map_ne_zero _).mpr h
  have hxu : B.tol.Mild x⁻¹ := by
    by_contra he
    exact h (hx.separate ((B.tol.tiny_iff_not_mild_inv h).mpr he))
  have hvu : B.tol.Mild (view U σ x)⁻¹ := by
    by_contra he
    apply h
    apply hx.separate
    simpa using ((B.tol.tiny_iff_not_mild_inv hv).mpr he).sub (hx.near σ hs)
  rw [map_inv₀, inv_sub_inv' hv h, ← neg_sub]
  exact (hvu.mul_tiny (hx.near σ hs).neg).tiny_mul hxu

end Coherent

public def field : Subfield (UltraGerm U ℂ) where
  carrier := {x | B.Coherent x}
  add_mem' := Coherent.add
  neg_mem' := Coherent.neg
  mul_mem' := Coherent.mul
  inv_mem' _ := Coherent.inv
  zero_mem' :=
    ⟨of_le B 0 0 B.k.log.good_zero (fun _ => (Law.h_zero _).le),
      fun _ _ => by rw [map_zero, sub_self]; exact B.tol.good_zero⟩
  one_mem' :=
    ⟨of_le B 1 0 B.k.log.good_zero (fun _ => (Law.h_one _).le),
      fun _ _ => by rw [map_one, sub_self]; exact B.tol.good_zero⟩

public lemma mem_field (x : UltraGerm U ℂ) : x ∈ B.field ↔ B.Coherent x := .rfl

public lemma integer_mem (z : ℕ → ℤ)
    (hz : ∀ c : ℝ, 0 < c → ∀ᶠ n in U, |(z n : ℝ)| ≤ B.k.height n ^ c) :
    seqGerm U (fun n => (z n : ℂ)) ∈ B.field :=
  ⟨(B.light_fleck _).mpr (fun c hc =>
      (hz c hc).mono fun n h => ((B.μ n).h_int_le_norm (z n)).trans h),
   fun σ _ => by
    simp_rw [view_fleck, map_intCast, sub_self]
    exact B.tol.good_zero⟩

/-- An approximation to a fixed value. -/
@[expose] public def Shadow (x : UltraGerm U ℂ) (z : ℂ) : Prop :=
  x ∈ B.field ∧ B.tol.Tiny (x - constGerm U z)

namespace Shadow

variable {B} {x y : UltraGerm U ℂ} {z w : ℂ}

private lemma zero : B.Shadow 0 0 :=
  ⟨zero_mem _, by rw [map_zero, sub_self]; exact B.tol.good_zero⟩

private lemma one : B.Shadow 1 1 :=
  ⟨one_mem _, by rw [map_one, sub_self]; exact B.tol.good_zero⟩

private lemma add (hx : B.Shadow x z) (hy : B.Shadow y w) : B.Shadow (x+y) (z+w) :=
  ⟨add_mem hx.1 hy.1, by rw [map_add, add_sub_add_comm]; exact hx.2.add hy.2⟩

private lemma neg (hx : B.Shadow x z) : B.Shadow (-x) (-z) :=
  ⟨neg_mem hx.1, by simpa [sub_eq_add_neg, add_comm] using hx.2.neg⟩

private lemma mul (hx : B.Shadow x z) (hy : B.Shadow y w) : B.Shadow (x*y) (z*w) :=
  ⟨mul_mem hx.1 hy.1, by
    rw [map_mul]
    exact Coherent.mul_together hx.2 hy.2 (Coherent.mild hx.1) (B.tol.sub_const w).toMild⟩

public lemma unique (hx : B.Shadow x z) (hy : B.Shadow y z) : x = y :=
  sub_eq_zero.mp <| Coherent.separate (B := B) (sub_mem hx.1 hy.1)
    (by simpa using hx.2.sub hy.2)

private lemma inv (hx : B.Shadow x z) : B.Shadow x⁻¹ z⁻¹ := by
  by_cases h : z = 0
  · subst z
    rw [hx.unique zero, inv_zero, inv_zero]
    exact zero
  have hg : constGerm U z ≠ 0 := (map_ne_zero _).mpr h
  have mi : B.tol.Mild (constGerm U z)⁻¹ := by
    rw [← map_inv₀]
    exact (B.tol.sub_const _).toMild
  have hn : x ≠ 0 := by
    intro he
    subst x
    apply (B.tol.tiny_iff_not_mild_inv hg).mp _ mi
    simpa using hx.2.neg
  have xi := inv_mem hx.1
  refine ⟨xi, ?_⟩
  rw [map_inv₀, inv_sub_inv' hn hg, ← neg_sub]
  exact ((Coherent.mild xi).mul_tiny hx.2.neg).tiny_mul mi

public lemma views (hx : B.Shadow x z) {σ} (hs : B.visitor σ) :
    B.tol.Tiny (view U σ x - constGerm U z) := by
  simpa using (Coherent.near hx.1 σ hs).add hx.2

public lemma close {x : ℕ → ℂ} (hx : B.Shadow (seqGerm U x) z) :
    ∀ᶠ n in U, ∀ σ ∈ B.S n, dist (σ (x n)) z ≤ Real.exp (-B.tol.height n) := by
  by_contra! he
  obtain ⟨σ, hσ⟩ := he.choice
  have hv := hx.views (σ := σ) (hσ.mono fun _ h => h.1)
  obtain ⟨n, ⟨-, hn⟩, h⟩ := (hσ.and ((B.tol.tiny_seqGerm (fun n => σ n (x n)-z)).mp hv 1 one_pos)).exists
  apply hn.not_ge
  simpa [dist_eq_norm_sub] using h

end Shadow

public lemma shadow_of_close (x : ℕ → ℂ) (z : ℂ)
    (h : B.Light (seqGerm U x)) (a : ℝ) (ha : 1 + B.η < a)
    (hc : ∀ᶠ n in U, ∀ σ ∈ B.S n, dist (σ (x n)) z ≤ Real.exp (-(B.k.height n ^ a))) :
    B.Shadow (seqGerm U x) z := by
  have hv (σ : ℕ → Arch) (hs : B.visitor σ) : B.tol.Tiny (view U σ (seqGerm U x) - constGerm U z) := by
    refine (B.tol.tiny_seqGerm (fun n => σ n (x n)-z)).mpr fun c _ => ?_
    filter_upwards [hc, hs, B.k.pow_gap ha c] with n hn hs hg
    rw [← dist_eq_norm_sub, neg_mul]
    exact (hn _ hs).trans (Real.exp_le_exp.mpr (neg_le_neg hg))
  have ht : B.tol.Tiny (seqGerm U x - constGerm U z) := hv (fun _ => 1) (.of_forall B.center)
  exact ⟨⟨h, fun σ hs => by simpa using (hv σ hs).sub ht⟩, ht⟩

/-- Extend given shadows on generators to an embedding of the original
field into the field of coherent sequences. -/
public lemma extend (K : IntermediateField ℚ ℂ) (s : Set K)
    (hg : IntermediateField.adjoin ℚ s = ⊤)
    (hs : ∀ x ∈ s, ∃ a, B.Shadow a (x : ℂ)) :
    ∃ f : K →+* B.field, ∀ x, B.Shadow (f x) x := by
  let F : Subfield K := {
    carrier := {x | ∃ a, B.Shadow a (x : ℂ)}
    add_mem' := fun ⟨_,hx⟩ ⟨_,hy⟩ => ⟨_, hx.add hy⟩
    mul_mem' := fun ⟨_,hx⟩ ⟨_,hy⟩ => ⟨_, hx.mul hy⟩
    zero_mem' := ⟨_, .zero⟩
    one_mem' := ⟨_, .one⟩
    neg_mem' := fun ⟨_,hx⟩ => ⟨_, hx.neg⟩
    inv_mem' := fun _ ⟨_,hx⟩ => ⟨_, hx.inv⟩
  }
  have leF : ⊤ ≤ F.toIntermediateField (K := ℚ) (SubfieldClass.ratCast_mem F) := by
    rw [← hg]
    exact IntermediateField.adjoin_le_iff.mpr hs
  choose a ha using show ∀ x : K, ∃ a, B.Shadow a (x : ℂ) from fun x => leF trivial
  exact ⟨{
    toFun x := ⟨a x, (ha x).1⟩
    map_zero' := Subtype.ext ((ha 0).unique .zero)
    map_one' := Subtype.ext ((ha 1).unique .one)
    map_add' x y := Subtype.ext ((ha _).unique ((ha x).add (ha y)))
    map_mul' x y := Subtype.ext ((ha _).unique ((ha x).mul (ha y)))
  }, ha⟩

end Bundle
end Approximation
end OAI.NumberTheory.Transcendence.Schanuel
