module

public import OAI.NumberTheory.Langlands.Tower.Jensen
import OAI.NumberTheory.Langlands.Mean.Separation
import OAI.ArithmeticGeometry.Langlands.DeepPoly

/-!
# Lifting a Jensen pair through a tower

* Extend comparison for base linear and inversion to Laurent coefficients.
* Given an analytic test with two bounded costs, choose lifts of each base
  point at which a finite-orbit approximation is largest in norm. Look at
  the polygon estimates for its orbit polynomial. Laurent comparison on
  coefficients shows that these choices solve the Jensen constraint for
  this test.
* Separate using addition of costs (multiplication of tests), also keeping
  track of outer tightness.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tower

open ArithmeticGeometry.Langlands

open Polynomial

variable {p : ℕ} [Fact p.Prime]
  {S K : Set (Cp p)} {η : ℝ} {ν : Mean K} {μ : Mean S} {z : Cp p}

/-- Comparison for one test on the base. -/
@[expose] public def BaseTest (ν : Mean K) (μ : Mean S) (η : ℝ) (z : Cp p) (f : Cp p → Cp p) : Prop :=
  ∀ ⦃d : K → ℝ⦄ ⦃e : S → ℝ⦄, HasBound d → HasBound e →
    (∀ u : K, Deep p (f u) (d u)) → (∀ v : S, Deep p (f v) (e v)) →
    Deep p (f z) (η * ν d + (1 - η) * μ e)

def BTest (ν : Mean K) (μ : Mean S) (η : ℝ) (z : Cp p) (f : Cp p → Cp p) : Prop :=
  BaseTest ν μ η z f ∧ ∃ r, ∀ u ∈ S, Deep p (f u) r

lemma test_const (hη : η ∈ Set.Icc (0 : ℝ) 1) (c : Cp p) :
    BTest ν μ η z (fun _ => c) := by
  obtain ⟨r, hr⟩ := exists_deep p c
  refine ⟨?_, r, fun _ _ => hr⟩
  intro d e bd be hd he
  by_cases hc : c = 0
  · subst c
    exact deep_zero
  obtain ⟨s, hs⟩ := exists_depth p hc
  have h1 := ν.le_const bd fun u => (hd u).le hs.shallow
  have h2 := μ.le_const be fun u => (he u).le hs.shallow
  apply hs.deep.mono
  linarith only [mul_le_mul_of_nonneg_left h1 hη.1,
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hη.2)]

lemma split {α : Type} {f g : α → Cp p} {r s : ℝ}
    (hf : ∀ x, Deep p (f x) r) (hg : ∀ x, Deep p (g x) s)
    {d : α → ℝ} (bd : HasBound d) (hd : ∀ x, Deep p (f x * g x) (d x)) :
    ∃ t, HasBound t ∧ (∀ x, Deep p (f x) (t x)) ∧ (∀ x, Deep p (g x) (d x - t x)) := by
  obtain ⟨m, hm⟩ := bd.upper
  let a := max r (m - s)
  have H (x : α) :
      ∃ t, r ≤ t ∧ t ≤ a ∧ Deep p (f x) t ∧ Deep p (g x) (d x - t) := by
    rcases deep_or_shallow (p := p) (x := f x) (d := a) with h | h
    · have ha : m - s ≤ a := le_max_right _ _
      exact ⟨a, le_max_left _ _, le_rfl, h, (hg x).mono (by linarith only [hm x, ha])⟩
    · obtain ⟨t, ht⟩ := exists_depth p h.ne_zero
      exact ⟨t, (hf x).le ht.shallow, ht.deep.le h, ht.deep, (hd x).cancel_left ht.shallow⟩
  choose t ht ht' h1 h2 using H
  exact ⟨t, .of_le ht ht', h1, h2⟩

lemma BTest.mul (hK : K ⊆ S) {f g : Cp p → Cp p}
    (h : BTest ν μ η z f) (h' : BTest ν μ η z g) :
    BTest ν μ η z (fun v => f v * g v) := by
  obtain ⟨h, r, hf⟩ := h
  obtain ⟨h', s, hg⟩ := h'
  refine ⟨?_, r + s, fun v hv => (hf v hv).mul (hg v hv)⟩
  intro d e bd be hd he
  obtain ⟨t, bt, td, td'⟩ := split (fun u : K => hf u (hK u.prop))
    (fun u : K => hg u (hK u.prop)) bd hd
  obtain ⟨u, bu, ue, ue'⟩ := split (fun v : S => hf v v.prop)
    (fun v : S => hg v v.prop) be he
  refine ((h bt bu td ue).mul (h' (bd.sub bt) (be.sub bu) td' ue')).mono ?_
  rw [ν.sub, μ.sub]
  exact le_of_eq (by ring)

lemma test_laurent (hK : K ⊆ S) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    {r s : ℝ} (hr : ∀ v ∈ S, Deep p v r) (hs : ∀ v ∈ S, Shallow p v s)
    (hlin : ∀ a, BaseTest ν μ η z (· - a))
    (hi : BaseTest ν μ η z (·⁻¹))
    (n : ℕ) (P : (Cp p)[X]) :
    BaseTest ν μ η z (fun v => P.eval v / v ^ n) := by
  have bi : BTest ν μ η z (·⁻¹) := ⟨hi, -s, fun v hv => (hs v hv).inv⟩
  have ni : BTest ν μ η z (fun v => v⁻¹ ^ n) := by
    induction n with
    | zero =>
      simp only [pow_zero]
      exact test_const hη _
    | succ n ih =>
      simp only [pow_succ]
      exact ih.mul hK bi
  have lin (a : Cp p) : BTest ν μ η z (· - a) := by
    obtain ⟨d, hd⟩ := exists_deep p a
    exact ⟨hlin a, min r d, fun v hv => (hr v hv).sub_min hd⟩
  have lp (l : Multiset (Cp p)) :
      BTest ν μ η z (fun v => (l.map (fun a => Polynomial.X - C a)).prod.eval v) := by
    induction l using Multiset.induction_on with
    | empty =>
      simp only [Multiset.map_zero, Multiset.prod_zero, eval_one]
      exact test_const hη _
    | cons a l ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C]
      exact (lin a).mul hK ih
  have hp : BTest ν μ η z (fun v => P.eval v) := by
    rw [(IsAlgClosed.splits P).eq_prod_roots]
    simp only [eval_mul, eval_C]
    exact (test_const hη _).mul hK (lp _)
  simp only [div_eq_mul_inv, ← inv_pow]
  exact (hp.mul hK ni).1

lemma polygon
    (hK : K ⊆ S) (hz : z ∈ S)
    (hl : ∀ (n : ℕ) (P : (Cp p)[X]), BaseTest ν μ η z (fun v => P.eval v / v ^ n))
    (q : Cp p → (Cp p)[X])
    (hq : ∀ i, ∃ (n : ℕ) (P : (Cp p)[X]), ∀ v ∈ S, (q v).coeff i = P.eval v / v ^ n)
    {N : ℕ} (hq' : ∀ v ∈ S, (q v).Monic ∧ (q v).natDegree = N)
    {d : K → ℝ} {e : S → ℝ} (bd : HasBound d) (be : HasBound e)
    (hd : ∀ (u : K) a, (q u).eval a = 0 → Deep p a (d u))
    (he : ∀ (v : S) a, (q v).eval a = 0 → Deep p a (e v))
    (a : Cp p) (ha : (q z).eval a = 0) :
    Deep p a (η * ν d + (1 - η) * μ e) := by
  refine DeepPoly.root ?_ (hq' z hz).1 ha
  rw [(hq' z hz).2]
  intro i
  obtain ⟨n, P, h⟩ := hq i
  let c : ℝ := N - (i : ℝ)
  have h' (v) (hv : v ∈ S) (r : ℝ) (hr : ∀ b, (q v).eval b = 0 → Deep p b r) :
      Deep p (P.eval v / v ^ n) (c * r) := by
    dsimp [c]
    rw [← h v hv, sub_mul, ← (hq' v hv).2]
    exact deepPoly_of_roots (IsAlgClosed.splits _) (hq' v hv).1 hr i
  rw [h z hz]
  refine (hl n P (bd.const_mul c) (be.const_mul c)
    (fun u => h' u (hK u.prop) _ (hd u)) (fun v => h' v v.prop _ (he v))).mono ?_
  rw [ν.const_mul, μ.const_mul]
  dsimp [c]
  exact le_of_eq (by ring)

variable {T : Tower (Cp p) S} {x : T.X}

lemma exists_lifts
    (hK : K ⊆ S)
    (hl : ∀ (n : ℕ) (P : (Cp p)[X]),
      BaseTest ν μ η (T.proj x) (fun v => P.eval v / v ^ n))
    (f : T.X → Cp p) (hf : f ∈ T.R) (a : ℝ) (hx : Shallow p (f x) a)
    {d : (T.proj ⁻¹' K) → ℝ} {e : T.X → ℝ} (bd : HasBound d) (be : HasBound e)
    (hd : ∀ u : (T.proj ⁻¹' K), Deep p (f u) (d u))
    (he : ∀ y, Deep p (f y) (e y)) :
    ∃ (s : K → (T.proj ⁻¹' K)) (t : S → T.X),
      (∀ v, T.proj (t v) = v) ∧
      η * ν (fun u => d (s u)) + (1 - η) * μ (fun v => e (t v)) ≤ a := by
  classical
  obtain ⟨r, hr⟩ := bd.upper
  obtain ⟨r', hr'⟩ := be.upper
  obtain ⟨M, hM⟩ := exists_gt (max a (max r r'))
  obtain ⟨ha, hrM, hr'M⟩ : a < M ∧ r < M ∧ r' < M := by simpa using hM
  obtain ⟨g, hg, q, hq, N, hq'⟩ := T.orbit hf _ (pRad_pos p M)
  have err (y) : Deep p (g y - f y) M := deep_sub_comm.mpr (hg y)
  have pick (v : S) :
      ∃ y, T.proj y = v ∧ ∀ b, (q v).eval b = 0 → ‖b‖ ≤ ‖g y‖ := by
    obtain ⟨y₀, hy₀⟩ : (v : Cp p) ∈ Set.range T.proj := T.proj_range.symm ▸ v.prop
    obtain ⟨hm, -, h⟩ := hq' _ v.prop
    let F := (q v).roots.toFinset
    have mem (b) : b ∈ F ↔ (q v).eval b = 0 :=
      Multiset.mem_toFinset.trans (mem_roots hm.ne_zero)
    obtain ⟨b, hb, H⟩ := F.exists_max_image norm
      ⟨g y₀, (mem _).mpr ((h _).mpr ⟨y₀, hy₀, rfl⟩)⟩
    obtain ⟨y, hy, rfl⟩ := (h b).mp ((mem b).mp hb)
    exact ⟨y, hy, fun b hb => H _ ((mem _).mpr hb)⟩
  choose t ht ht' using pick
  let inc (u : K) : S := ⟨u, hK u.prop⟩
  let s (u : K) : (T.proj ⁻¹' K) :=
    ⟨t (inc u), show T.proj _ ∈ K by rw [ht]; exact u.prop⟩
  refine ⟨s, t, ht, ?_⟩
  refine Deep.le ?_ (hx.of_sub (err x) ha)
  refine polygon hK (T.projects x) hl q hq
    (fun v hv => ⟨(hq' v hv).1, (hq' v hv).2.1⟩) (bd.comp s) (be.comp t) ?_ ?_ _
    (((hq' _ (T.projects x)).2.2 _).mpr ⟨x, rfl, rfl⟩)
  · intro u b hb
    refine Deep.of_norm_le ?_ (ht' (inc u) b hb)
    change Deep p (g (s u)) (d (s u))
    simpa only [sub_add_cancel] using
      ((err (s u)).mono ((hr (s u)).trans hrM.le)).add (hd (s u))
  · intro v b hb
    refine Deep.of_norm_le ?_ (ht' v b hb)
    simpa only [sub_add_cancel] using
      ((err (t v)).mono ((hr' (t v)).trans hr'M.le)).add (he (t v))

lemma separate
    (hK : K ⊆ S)
    (hl : ∀ (n : ℕ) (P : (Cp p)[X]),
      BaseTest ν μ η (T.proj x) (fun v => P.eval v / v ^ n)) :
    ∃ (ν' : Mean (T.proj ⁻¹' K)) (μ' : Mean T.X),
      (∀ b : S → ℝ, HasBound b → μ b ≤ μ' (fun y => b ⟨T.proj y, T.projects y⟩)) ∧
      T.IsJensen x (T.proj ⁻¹' K) η ν' μ' := by
  let U := T.proj ⁻¹' K
  let π (y : T.X) : S := ⟨T.proj y, T.projects y⟩
  let score (d : U → ℝ) (e : T.X → ℝ) (a : ℝ) (b : S → ℝ) (w : U × T.X) :=
    η * d w.1 + (1 - η) * e w.2 - a + μ b - b (π w.2)
  let P (h : U × T.X → ℝ) :=
    ∃ f ∈ T.R, ∃ d e a b, h = score d e a b ∧ HasBound d ∧ HasBound e ∧ HasBound b ∧
      Shallow p (f x) a ∧ (∀ u : U, Deep p (f u) (d u)) ∧ (∀ y, Deep p (f y) (e y))
  have trivialTest (b : S → ℝ) (hb : HasBound b) :
      P (fun w => μ b - b (π w.2)) := by
    refine ⟨_, T.const_mem 1, fun _ => 0, fun _ => 0, 0, b, ?_, .const _, .const _, hb,
      shallow_one, fun _ => deep_one, fun _ => deep_one⟩
    funext w
    simp [score]
  have h0 : P 0 := by
    simpa [μ.const, Pi.zero_def] using trivialTest _ (.const 0)
  have ha : ∀ ⦃h h'⦄, P h → P h' → P (fun w => h w + h' w) := by
    rintro _ _ ⟨f, hf, d, e, a, b, rfl, bd, be, bb, hx, hd, he⟩
      ⟨g, hg, d', e', a', b', rfl, bd', be', bb', hx', hd', he'⟩
    refine ⟨_, T.R.mul_mem hf hg, _, _, _, _, ?_, bd.add bd', be.add be', bb.add bb',
      hx.mul hx', fun u => (hd u).mul (hd' u), fun y => (he y).mul (he' y)⟩
    funext w
    dsimp [score]
    rw [μ.add]
    ring
  have hn : ∀ h, P h → ∀ c : ℝ, (∀ w, c ≤ h w) → c ≤ 0 := by
    rintro _ ⟨f, hf, d, e, a, b, rfl, bd, be, bb, hx, hd, he⟩ c hc
    obtain ⟨s, t, ht, hst⟩ := exists_lifts hK hl f hf a hx bd be hd he
    have h (u : K) (v : S) :
        c ≤ η * d (s u) + (1 - η) * e (t v) - a + μ b - b v := by
      have := hc (s u, t v)
      dsimp [score] at this
      rwa [show π (t v) = v from Subtype.ext (ht v)] at this
    have h' (v : S) :
        b v - (1 - η) * e (t v) ≤ η * ν (fun u => d (s u)) - a + μ b - c := by
      have l (u : K) : c + a + b v - (1 - η) * e (t v) - μ b ≤ η * d (s u) := by
        linarith only [h u v]
      have := ν.const_le ((bd.comp s).const_mul η) l
      rw [ν.const_mul] at this
      linarith only [this]
    have := μ.le_const (bb.sub ((be.comp t).const_mul (1 - η))) h'
    rw [μ.sub, μ.const_mul] at this
    linarith only [this, hst]
  obtain ⟨m, hm⟩ := Mean.exists_nonpos P h0 ha hn
  refine ⟨m.map Prod.fst, m.map Prod.snd, ?_, ?_⟩
  · intro b hb
    have := hm _ (trivialTest b hb)
      ((HasBound.const _).sub (hb.comp fun w : U × T.X => π w.2))
    rw [m.sub, m.const] at this
    exact sub_nonpos.mp this
  · intro f hf d e bd be hd he
    by_cases hx : f x = 0
    · rw [hx]
      exact deep_zero
    obtain ⟨a, ha⟩ := exists_depth p hx
    have h : P (fun w => η * d w.1 + (1 - η) * e w.2 - a) := by
      refine ⟨f, hf, d, e, a, _, ?_, bd, be, .const 0, ha.shallow, hd, he⟩
      funext w
      simp [score, μ.const]
    have := hm _ h ((((bd.comp Prod.fst).const_mul _).add
      ((be.comp Prod.snd).const_mul _)).sub (.const _))
    rw [m.sub, m.add, m.const_mul, m.const_mul, m.const] at this
    exact ha.deep.mono (sub_nonpos.mp this)

/-- Lift a classical Jensen comparison from linear factors. Assumes an
outer tight base mean. The set `K` for the other (terminal) mean need not
be compact here; in applications it is compact so its lift is also. -/
public theorem hasJensen_lift (hK : K ⊆ S) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    {r s : ℝ} (hr : ∀ v ∈ S, Deep p v r) (hs : ∀ v ∈ S, Shallow p v s)
    (hμ : μ.Tight)
    (hlin : ∀ a, BaseTest ν μ η (T.proj x) (· - a))
    (hi : BaseTest ν μ η (T.proj x) (·⁻¹)) :
    T.HasJensen x (T.proj ⁻¹' K) η := by
  obtain ⟨ν', μ', hμ', h⟩ := separate hK (test_laurent hK hη hr hs hlin hi)
  refine ⟨ν', μ', ?_, h⟩
  intro ε hε
  obtain ⟨L, hL, hL'⟩ := hμ ε hε
  refine ⟨_, T.proper.isCompact_preimage (hL.image continuous_subtype_val), ?_⟩
  refine (hL'.trans_le (hμ' _ ((HasBound.const 1).indicator L))).trans_eq ?_
  unfold Mean.mass
  apply μ'.congr
  intro y
  have iff : y ∈ T.proj ⁻¹' (Subtype.val '' L) ↔
      (⟨T.proj y, T.projects y⟩ : S) ∈ L :=
    show (⟨T.proj y, T.projects y⟩ : S).val ∈ Subtype.val '' L ↔ _ from
      Subtype.val_injective.mem_set_image
  classical
  simp only [Set.indicator, iff]

end OAI.NumberTheory.Langlands.Tower
