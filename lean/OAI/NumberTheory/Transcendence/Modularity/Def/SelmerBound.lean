module

public import OAI.NumberTheory.Transcendence.Modularity.Def.SelmerDetection
import OAI.NumberTheory.Transcendence.Modularity.Galois.Frob

/-!
# Selmer bound for global deformations

We use our F computations to bound the more flexible Tangent.
In odd case, control fibers of "trace"; for p=2, control fibers of λ
(=obs) using F(ad) where we proved detection.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def.Selmer

open Arith Local CFT Function Matrix

variable {p : Nat.Primes} {ρ : Res p} {S Q : Finset Nat.Primes}

lemma fiber_bound {V X Y : Type} (a : X → V) (b : Y → V) [Finite Y] {Z : Type}
    (u : X → Z) (hu : Injective u) (h : ∀ x, ∃ r : Y → Z, ∀ x', a x' = a x →
      ∃ y, b y = a x ∧ u x' = r y) :
    Finite X ∧ Nat.card X ≤ Nat.card Y := by
  cases isEmpty_or_nonempty X
  · simp; infer_instance
  choose s hs using h
  have e (x) := (invFun_eq (f := a) (b := a x) ⟨x, rfl⟩)
  choose y hy he using fun x => hs _ x (e x).symm
  have hi : Injective y := by
    intro x x' h
    have hv : a x = a x' := by rw [← e x, ← hy, h, hy, e]
    exact hu (by rw [he, he, h, hv])
  exact ⟨Finite.of_injective _ hi, Nat.card_le_card_of_injective _ hi⟩

lemma card_F {U : Type} [AddCommGroup U] [Module (ZMod p) U]
    (μ : Representation (ZMod p) (projG ρ) U) [Finite (F S Q (α ρ) μ)] :
    Nat.card (F S Q (α ρ) μ) = p.val ^ dimF S Q (α ρ) μ := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),
    Nat.card_eq_fintype_card, ZMod.card]
  rfl

variable {r : ∀ q : Q, ℚ_[q.val]ˣ} {x y : Raw p S}

variable (p S r) in
def obsMap : Raw p S →ₗ[ZMod p] ZMod p where
  toFun x := obs r x.1
  map_add' _ _ := by simp [obs, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [obs, trace_smul, Finset.mul_sum]

lemma Tangent.sub (hx : Tangent ρ r x) (hy : Tangent ρ r y) :
    Tangent ρ r (x - y) where
  continuous := hx.continuous.sub hy.continuous
  mul g h := by simp only [Prod.fst_sub, Pi.sub_apply, hx.mul, hy.mul, mul_sub, sub_mul]; abel
  away s hs hq g hg := sub_eq_zero.mpr ((hx.away s hs hq g hg).trans (hy.away s hs hq g hg).symm)
  inert s g hg := by
    simp only [Prod.fst_sub, Pi.sub_apply, Prod.snd_sub, hx.inert s g hg, hy.inert s g hg, mul_sub, sub_mul]
    abel
  frob s := by
    obtain ⟨c, hc, ex⟩ := hx.frob s
    obtain ⟨d, hd, ey⟩ := hy.frob s
    refine ⟨c - d, fun hp => ?_, ?_⟩
    · rw [hc hp, hd hp]
      split
      · exact (map_sub (obsMap p S r) x y).symm
      · exact sub_self _
    · simp only [Prod.fst_sub, Pi.sub_apply, Prod.snd_sub, ex, ey, mul_sub, sub_mul, sub_smul]
      abel

lemma Tangent.mem (R : Ready ρ S Q) (hx : Tangent ρ r x)
    (h₂ : p.val = 2 → obs r x.1 = 0)
    (ho : p.val ≠ 2 → ∀ g, (x.1 g).trace = 0) :
    x ∈ F S Q (α ρ) (ad ρ) := by
  have hc (g h) : x.1 (g * h) = x.1 g + ad ρ (α ρ g) (x.1 h) := hx.mul g h
  refine mem_F.mpr ⟨(IsLocallyConstant.iff_continuous _).mpr hx.continuous, hc, hx.away, ?_⟩
  intro s
  refine frob_induction ?_ (hx.inert s) ?_ ?_
  · exact isClosed_eq (hx.continuous.comp continuous_loc)
      ((R.cover.lc.comp (fun g => ad ρ g (x.2 s) - x.2 s)).continuous.comp continuous_loc)
  · obtain ⟨c, he, h⟩ := hx.frob s
    rw [← ad_apply] at h
    have : c = 0 := by
      by_cases hp : p.val = 2
      · simp [he hp, h₂ hp]
      have hz := ho hp (FrobQ s.val)
      rw [h, trace_add, trace_sub, trace_ad, sub_self, zero_add, trace_smul] at hz
      exact (smul_eq_zero.mp hz).resolve_right (trace_one_ne_zero hp)
    rw [this, zero_smul, add_zero] at h
    exact h
  · intro g h hg hh
    rw [map_mul, hc, hg, hh, map_sub, map_mul, map_mul, Module.End.mul_apply]
    abel

variable (ρ S r) in
abbrev Space := {x : Raw p S | Tangent ρ r x}

lemma Tangent.char (hx : Tangent ρ r x) : (fun g : GK ⊥ => (x.1 g).trace) ∈ Ch p ∅ Q ⊥ := by
  let f (g) := (x.1 g).trace
  have hf (g h) : f (g * h) = f g + f h := by
    unfold f
    rw [hx.mul, trace_add, trace_units_conj]
  refine mem_Ch.mpr ⟨(show Continuous f from hx.continuous.matrix_trace).comp
    continuous_subtype_val, fun _ _ => hf _ _, by simp, ?_⟩
  intro q hq ι
  obtain ⟨g, rfl⟩ := exists_gq_comp (embed q) ι
  rintro _ ⟨a, ha, rfl⟩
  have hv : f (loc q a) = 0 := by
    unfold f
    by_cases hs : q ∈ S
    · rw [hx.inert ⟨q, hs⟩ a ha, trace_sub, trace_units_conj, sub_self]
    · rw [hx.away q hs hq a ha, trace_zero]
  change f (resQ _ a.val) = _
  apply add_left_cancel (a := f g)
  rw [← hf, resQ_pre, ← mul_assoc, mul_inv_cancel_left,
    show resQ (embed q) = loc q from rfl, hf, hv, zero_add, add_zero]

def color (x : Space ρ S r) : Ch p ∅ Q ⊥ × (S → ZMod p) :=
  (⟨_, x.prop.char⟩, fun s => (x.val.2 s).trace)

lemma fiber_color (R : Ready ρ S Q) (hp : p.val ≠ 2) (x y : Space ρ S r) (h : color x = color y) :
    ∃ z, (Fmap S Q (α ρ) (subAd ρ) z).val = x.val - y.val := by
  have hc (g) : ((x.val - y.val).1 g).trace = 0 := by
    rw [Prod.fst_sub, Pi.sub_apply, trace_sub, sub_eq_zero]
    exact congrArg (fun b => b.1.val ⟨g, by rw [GK_bot]; trivial⟩) h
  have hs (s) : ((x.val - y.val).2 s).trace = 0 := by
    rw [Prod.snd_sub, Pi.sub_apply, trace_sub, sub_eq_zero]
    exact congrArg (fun b => b.2 s) h
  refine ⟨⟨(fun g => ⟨_, hc g⟩, fun s => ⟨_, hs s⟩), mem_F.mpr
    (isFramed_of_map (subAd ρ) Subtype.val_injective ?_)⟩, rfl⟩
  exact mem_F.mp ((x.prop.sub y.prop).mem R (fun he => (hp he).elim) (fun _ => hc))

variable [Reciprocity] [Existence]

lemma Ready.bound_odd (R : Ready ρ S Q) (I : Interpolate) (hp : p.val ≠ 2) :
    Finite (Space ρ S r) ∧ Nat.card (Space ρ S r) ≤ p.val ^ bound p S Q.card := by
  have hs : ∀ q ∈ Q, Split p q := by
    obtain ⟨_, _, W, _, _, rfl, _⟩ := R.regular_window
    exact W.split
  obtain ⟨_, hc⟩ := card_ch_bot hp hs
  have := R.finite (ad0 ρ)
  have h := fiber_bound (fun x : Space ρ S r => color x)
    (fun b : F S Q (α ρ) (ad0 ρ) × _ => b.2) _ Subtype.val_injective (by
      intro x
      refine ⟨fun b => (Fmap S Q (α ρ) (subAd ρ) b.1).val + x.val, ?_⟩
      intro y hy
      obtain ⟨z, hz⟩ := fiber_color R hp y x hy
      exact ⟨(z, color x), rfl, (eq_sub_iff_add_eq.mp hz).symm⟩)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [Nat.card_prod, card_F, R.dim_odd I hp, Nat.card_prod, Nat.card_fun,
    Nat.card_eq_fintype_card (α := ZMod p), ZMod.card, Nat.card_eq_finsetCard]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)).trans ?_
  rw [← pow_add, ← pow_add, bound, ite_eq_right hp]
  exact (congrArg (p.val ^ ·) (by omega)).le

lemma Ready.bound_two (R : Ready ρ S Q) (I : Interpolate) (hp : p.val = 2)
    (hr : ∀ q, (r q).val ^ 2 = 2) :
    Finite (Space ρ S r) ∧ Nat.card (Space ρ S r) ≤ p.val ^ bound p S Q.card := by
  let f := obsMap p S r
  obtain ⟨w, hw⟩ := R.detection hp r hr
  have := R.finite (ad ρ)
  rw [bound, ite_eq_left hp, ← R.dim_two I hp, ← card_F]
  refine fiber_bound (fun x => f x.val) (fun w => f w.val) _ Subtype.val_injective ?_
  intro x
  let w₀ := (f x.val / f w.val) • w
  have he : f w₀.val = f x.val := (map_smul ..).trans (div_mul_cancel₀ _ hw)
  refine ⟨(fun z => z.val - w₀.val + x.val), ?_⟩
  intro y hy
  have hz : f (y.val - x.val) = 0 := by rw [map_sub, hy, sub_self]
  have hm := (y.prop.sub x.prop).mem R (fun _ => hz) (fun hn => (hn hp).elim)
  refine ⟨⟨_, add_mem hm w₀.prop⟩, ?_, ?_⟩ <;> dsimp only
  · rw [map_add, hz, zero_add, he]
  · rw [add_sub_cancel_right, sub_add_cancel]

end OAI.NumberTheory.Transcendence.Modularity.Def.Selmer

namespace OAI.NumberTheory.Transcendence.Modularity.Def

open Arith CFT Selmer

theorem SelmerBound.assemblyStep [Reciprocity] [Existence] (I : Interpolate) (s : Sieve) :
    SelmerBound := by
  intro p ρ hρ
  refine ⟨(s p ρ hρ).1, fun S hp hu => ?_⟩
  filter_upwards [enforce_ready s hρ hp hu, enforce_roots ρ] with Q R roots
  by_cases he : p.val = 2
  · choose r hr using fun q : Q => roots he _ q.prop
    exact ⟨r, fun _ => hr, R.bound_two I he hr⟩
  · exact ⟨fun _ => 1, fun h => (he h).elim, R.bound_odd I he⟩

end OAI.NumberTheory.Transcendence.Modularity.Def
