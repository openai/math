module

public import OAI.NumberTheory.Transcendence.MumfordTate.D.Components
public import OAI.NumberTheory.Transcendence.MumfordTate.D.Planes
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Clouds

/-!
# From compression to archimedean descent at scale

* The terminal compression fits into a small number of hyperplanes,
  hence passes the Terminal test of §L.
* The whole compression yields a March (multiple rounds with small label
  shifts).
* We choose growth parameters to match the compression to §L:
  the number of rounds allowed and the radius for small shifts.
* The bound of §L applies on the asymptotic scale, so there will be a
  contradiction given Good interpolation for the initial labels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.D

open Matrix L L.Arch Arith Compiler ExpScale Real Asymptotics Filter

variable {B : Type} [Fintype B] [DecidableEq B] {I : Type}
variable {P : GL B ℂ} {ρ : GQ →* GL B ZHat}
variable {a : ℝ} {k n : ℕ}

lemma drop_column (M : Matrix B B ℂ) (p : B) (hM : M *ᵥ Pi.single p 1 = 0) :
    ∃ N : Matrix B (Fin (Fintype.card B - 1)) ℂ, ∀ x, ∃ y, M *ᵥ x = N *ᵥ y := by
  rw [mulVec_single_one] at hM
  let e := Fintype.equivFinOfCardEq (α := {b : B // b ≠ p})
    (n := Fintype.card B - 1)
    (by simp)
  refine ⟨M.submatrix id (Subtype.val ∘ e.symm), fun x => ⟨x ∘ Subtype.val ∘ e.symm, ?_⟩⟩
  funext b
  simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply, id_eq]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ p, show M b p = 0 from congrFun hM b,
    zero_mul, zero_add]
  exact (e.symm.sum_comp _).symm

lemma terminal_of_compressed [Finite I] (ha : 1 ≤ a)
    (Λ' : Matrix B B ℂ) (p : B) (hp : Λ' *ᵥ Pi.single p 1 = 0)
    (L : I → B → QZ) (hL : ((Set.range L).ncard : ℝ) ≤ (k : ℝ) ^ (1 - a⁻¹))
    (g : (B → QZ) → (B → QZ)) :
    Terminal P a 0 k (g ∘ L) Λ' := by
  have : Nonempty B := ⟨p⟩
  classical
  let := Fintype.ofFinite (Set.range L)
  refine ⟨fun i => pick 0 ∘ g (L i), fun _ _ => (isLift_pick ..).mono ha, fun x => ?_⟩
  obtain ⟨N, hN⟩ := drop_column (P⁻¹.val * Λ') p (by rw [← mulVec_mulVec, hp, mulVec_zero])
  refine ⟨_, Nat.sub_le _ 1, Set.range L, inferInstance, ?_, fun _ => N,
    fun j b => (pick 0 (g j b) : ℂ), fun i => ?_⟩
  · rw [Nat.cast_sub (by exact Fintype.card_pos), Nat.cast_one, sub_sub_cancel]
    simpa [Set.ncard_eq_toFinset_card] using hL
  · obtain ⟨y, hy⟩ := hN (x i)
    refine ⟨⟨_, Set.mem_range_self i⟩, y, ?_⟩
    dsimp only
    rw [samplePt, mulVec_mulVec, hy, add_comm]
    rfl

lemma Compression.killed {H A target δ t} {L : I → B → QZ}
    (h : Compression ρ H A n target δ t L) : n • L = 0 := by
  cases t <;> rw [Compression] at h <;> exact h.1

private lemma idx_pos (H : Subgroup GQ) (hH : IsOpen (H : Set GQ)) : (1 : ℝ) ≤ H.index := by
  obtain ⟨K, _, rfl⟩ := exists_GK_eq H hH
  rw [index_GK]
  exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))

lemma march_of_compression [Finite I] (ha : 1 ≤ a)
    (H : Subgroup GQ) (hH : IsOpen (H : Set GQ)) (hidx : (H.index : ℝ) ≤ a)
    (Λ : Matrix B B qbar) (hΛ : ∀ g ∈ H, Λ.map g = Λ)
    (Λ' : Matrix B B ℂ) (p : B) (hp : Λ' *ᵥ Pi.single p 1 = 0)
    {A : Set (B → QZ)} {R r : ℝ} (hA : ∀ u u', u' - u ∈ A → Nearby P 0 R Λ' u u')
    {t} {L : I → B → QZ}
    (h : Compression ρ H A n ((k : ℝ) ^ (1 - a⁻¹)) (1 / r) t L) :
    March P ρ a 0 k n R r Λ Λ' t L := by
  induction t generalizing L with
  | zero =>
    rw [March]
    rw [Compression] at h
    refine (Often.subgroup H hH).mono ?_ fun g hg =>
      ⟨hΛ g hg, terminal_of_compressed ha Λ' p hp L h.2 (mv _)⟩
    rw [← one_div]
    exact one_div_le_one_div_of_le (zero_lt_one.trans_le (idx_pos H hH)) hidx
  | succ t ih =>
    rw [March]
    rw [Compression] at h
    exact h.2.mono le_rfl fun g ⟨hg, L', hm, hc⟩ =>
      ⟨hΛ g hg, L', hc.killed, fun i => hA _ _ (hm i), ih hc⟩

variable {ι : Type*} (s : ExpScale ι) {e q t : ℕ} {C r : ℝ}

private lemma exists_mul_B {f : ι → ℝ} (hf : f =O[↑s.U] s.B) :
    ∃ c : ℝ, ∀ᶠ i in s.U, f i ≤ c * s.B i := by
  obtain ⟨c, hc, h⟩ := hf.exists_pos
  refine ⟨c, ?_⟩
  filter_upwards [h.bound, s.tendsto.eventually (eventually_ge_atTop 0)] with i hi hB
  rw [Real.norm_of_nonneg hB] at hi
  exact (le_abs_self _).trans hi

private lemma choose_m (N : ℕ) (hN : 0 < N) (c : ℝ) (hc : 1 ≤ c)
    {E : Type*} [Norm E] (f : ι → E) (hf : s.Tiny f) :
    ∀ᶠ i in s.U, ∃ m : ℕ, N ≤ m ∧ c * s.B i ≤ (m : ℝ) / N ∧
        ‖f i‖ ≤ exp (- ((N : ℝ) * m)) := by
  filter_upwards [s.tiny_iff.mp hf ((N : ℝ) * (2 * N * c)),
    s.tendsto.eventually (eventually_ge_atTop 1)] with i hi hB
  let x := (N : ℝ) * c * s.B i
  have hx : N ≤ x :=
    (le_mul_of_one_le_right (by positivity) hc).trans
      (le_mul_of_one_le_right (by positivity) hB)
  have hx1 : 1 ≤ x := (by exact_mod_cast hN : (1 : ℝ) ≤ N).trans hx
  refine ⟨⌈x⌉₊, ?_, ?_, hi.trans (exp_le_exp.mpr ?_)⟩
  · exact_mod_cast hx.trans (Nat.le_ceil x)
  · rw [le_div_iff₀' (by positivity), ← _root_.mul_assoc]
    exact Nat.le_ceil x
  · rw [neg_mul, neg_le_neg_iff, _root_.mul_assoc (N : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (Nat.ceil_lt_add_one (zero_le_one.trans hx1)).le.trans (by linarith)

lemma no_march_at_scale [Fintype I]
    (hbound : Bound P ρ e a C) (hk : C ≤ k) (hn : 0 < n)
    (hr : 1 ≤ r) (hI : Fintype.card I ≤ k ^ Fintype.card B)
    (u : I → B → QZ) (hu : n • u = 0)
    (Λ : ι → Matrix B B qbar) (Λ' : ι → Matrix B B ℂ)
    (hh : (fun i => affineHeight (fun b : B × B => Λ i b.1 b.2)) =O[↑s.U] s.B)
    (hm : ∀ x y, s.Mild fun i => (Λ i x y : ℂ))
    (ht : ∀ x y, s.Tiny fun i => (Λ i x y : ℂ) - Λ' i x y)
    (hg : ∃ c, ∀ᶠ i in s.U, Good P a q k u ((Λ i).map qbar.val) (c * s.B i)) :
    ∀ᶠ i in s.U, ¬March P ρ a q k n (radius e C q t r) r (Λ i) (Λ' i) t u := by
  obtain ⟨N, hN, hx⟩ := hbound k hk q n t r hn hr
  let size (i : ι) (b : B × B) := (Λ i b.1 b.2 : ℂ)
  let err (i : ι) (b : B × B) := size i b - Λ' i b.1 b.2
  have hs : s.Mild size := mild_pi.mpr fun b => hm _ _
  have he : s.Tiny err := tiny_pi.mpr fun b => ht _ _
  obtain ⟨cs, _, hs'⟩ := s.mild_iff.mp hs
  obtain ⟨ch, hh'⟩ := exists_mul_B s hh
  obtain ⟨cg, hg'⟩ := hg
  obtain ⟨c, h1, hcs, hch, hcg⟩ : ∃ c, (1 : ℝ) ≤ c ∧ cs ≤ c ∧ ch ≤ c ∧ cg ≤ c :=
    ⟨max 1 (max cs (max ch cg)), by simp⟩
  filter_upwards [hs', hh', hg', s.tendsto.eventually (eventually_ge_atTop 0),
    choose_m s N hN c h1 err he] with i hsi hhi hgi hB hmi
  obtain ⟨m, hm1, hm2, hm3⟩ := hmi
  have l {b} (hb : b ≤ c) : b * s.B i ≤ (m : ℝ) / N :=
    (mul_le_mul_of_nonneg_right hb hB).trans hm2
  refine hx m hm1 I hI u _ _ hu (hhi.trans (l hch)) ?_ ?_ (hgi.mono (l hcg))
  · exact fun x y => (norm_le_pi_norm (size i) (x, y)).trans (hsi.trans (exp_le_exp.mpr (l hcs)))
  · exact fun x y => (norm_le_pi_norm (err i) (x, y)).trans hm3

lemma aux_bound (e : ℕ) (C J A : ℝ) (hC : 0 ≤ C) (hJ : 0 ≤ J) :
    ∀ᶠ T : ℕ in atTop,
      A / ((2 ^ (T ^ (4 * e + 1)) : ℕ) : ℝ) ≤
        radius e C 0 (T ^ 2 + 1) (J * (T : ℝ) ^ 2) := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  let B := max A 1
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((B + C * (3 * J) ^ e) / log 2)))] with T hT h
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hb : A ≤ exp B := (le_max_left ..).trans (le_trans (by linarith) (add_one_le_exp B))
  rw [radius]
  push_cast
  rw [zero_add, div_one, ← exp_log (by positivity : 0 < ((2 : ℝ) ^ (T ^ (4 * e + 1))))]
  refine (div_le_div_of_nonneg_right hb (exp_nonneg _)).trans ?_
  rw [← exp_sub, exp_le_exp, log_pow]
  push_cast
  rw [sub_le_iff_le_add, ← sub_eq_neg_add, le_sub_iff_add_le]
  calc
    _ ≤ B * (T : ℝ) ^ (4 * e) + C * ((3 * (T : ℝ) ^ 2) * (J * (T : ℝ) ^ 2)) ^ e := by
      refine add_le_add (le_mul_of_one_le_right ?_ (one_le_pow₀ hT')) ?_
      · exact zero_le_one.trans (le_max_right ..)
      · gcongr
        linarith [one_le_pow₀ hT' (n := 2)]
    _ = (T : ℝ) ^ (4 * e) * (B + C * (3 * J) ^ e) := by ring
    _ ≤ _ := by
      rw [pow_succ, _root_.mul_assoc]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hlog).mp h) (by positivity)

/-- Contradiction from compression and small shifts, given good interpolation.
`V` is the subspace of super-small directions, `K` its rational points mod the lattice.
`p` is our pivot; duplication is indexed by `B → Fin k` in preparation for the
`k`-grid construction. -/
lemma compression_obstruction
    (hc : Continuous ρ) (hbound : ∀ a : ℝ, 1 ≤ a → ∃ C ≥ 0, Bound P ρ e a C)
    (H : Subgroup GQ) (hH : IsOpen (H : Set GQ))
    (K : AddSubgroup (B → QZ))
    (hm : ∀ᶠ q : ℕ in atTop, q.Prime → MovesAt K ρ H q)
    (V : Submodule ℂ (B → ℂ))
    (hnet : ∃ A : ℝ, ∀ t ∈ K, ∀ n : ℕ, 0 < n →
      ∃ v : B → ℚ, P.val *ᵥ (fun b => (v b : ℂ)) ∈ V ∧
        ‖v‖ ≤ A / (n : ℝ) ∧ n • (QZ.mk ∘ v - t) = 0)
    (p : B)
    (Λ : ι → Matrix B B qbar) (fix : ∀ i, ∀ g ∈ H, (Λ i).map g = Λ i)
    (Λ' : ι → Matrix B B ℂ)
    (fixed : ∀ i, ∀ v ∈ V, Λ' i *ᵥ v = v)
    (kill : ∀ᶠ i in s.U, Λ' i *ᵥ Pi.single p 1 = 0)
    (hh : (fun i => affineHeight (fun b : B × B => Λ i b.1 b.2)) =O[↑s.U] s.B)
    (hmild : ∀ x y, s.Mild fun i => (Λ i x y : ℂ))
    (ht : ∀ x y, s.Tiny fun i => (Λ i x y : ℂ) - Λ' i x y)
    (hg : ∀ a : ℝ, 1 ≤ a → ∀ k : ℕ, 1 ≤ k →
      ∀ L : Fin k → B → QZ, (∀ i j, L i - L j ∈ K → i = j) →
      ∃ c, ∀ᶠ i in s.U, Good P a 0 k (fun w : B → Fin k => L (w p))
        ((Λ i).map qbar.val) (c * s.B i)) :
    False := by
  obtain ⟨A, hA⟩ := hnet
  let D := 4 * e + 1
  obtain ⟨a, ha, hidx, he⟩ :
      ∃ a : ℝ, 1 ≤ a ∧ H.index ≤ a ∧ 6 * (D : ℝ) * Fintype.card B ≤ a :=
    ⟨max 1 (max H.index (6 * (D : ℝ) * Fintype.card B)), by simp⟩
  obtain ⟨C, hC, hbound'⟩ := hbound a ha
  have he' : 6 * (D : ℝ) * Fintype.card B * a⁻¹ ≤ 1 := by
    rwa [← div_eq_mul_inv, div_le_one (by positivity)]
  obtain ⟨T, hT, hTC, hTR, k, hk, n, hn, L, sep, comp⟩ :=
    ((eventually_ge_atTop 1).and
      ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)).and
        ((aux_bound e C H.index A hC (by positivity)).and
          (compression_eventually K ρ hc H hH hm D (by unfold D; omega)
            _ (by positivity) he')))).exists
  let r := (H.index : ℝ) * (T : ℝ) ^ 2
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le (idx_pos H hH)
    (one_le_pow₀ (by exact_mod_cast hT))
  let R := radius e C 0 (T ^ 2 + 1) r
  let Shift : Set (B → QZ) :=
    {v | ∀ i u, Nearby P 0 R (Λ' i) u (v + u)}
  have hs : ∀ t ∈ K, ∃ v ∈ Shift, (2 ^ (T ^ D) : ℕ) • (v - t) = 0 := by
    intro t ht
    obtain ⟨v, hv, hvr, hk⟩ := hA t ht (2 ^ (T ^ D)) (by positivity)
    exact ⟨_, fun i u => ⟨v, (add_sub_cancel_right _ _).symm,
      hvr.trans hTR, fun _ => fixed i _ hv⟩, hk⟩
  specialize comp Shift hs (fun w : B → Fin k => w p)
  rw [show (H.index : ℝ)⁻¹ * (1 / (T : ℝ)) ^ 2 = 1 / r by
    simp [r, inv_pow, _root_.mul_comm]] at comp
  obtain ⟨i, hi, hno⟩ := (kill.and (no_march_at_scale (t := T ^ 2 + 1) s hbound'
    (hTC.trans (by exact_mod_cast hk)) hn hr (by simp) _ comp.killed Λ Λ'
    hh hmild ht (hg _ ha _ (hT.trans hk) L sep))).exists
  refine hno (march_of_compression ha H hH hidx _ (fix i) _ p hi ?_ comp)
  intro u u' h
  simpa using h i u

end OAI.NumberTheory.Transcendence.MumfordTate.D
