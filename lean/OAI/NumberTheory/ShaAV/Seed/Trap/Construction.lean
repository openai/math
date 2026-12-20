module

public import OAI.NumberTheory.ShaAV.Seed.Trap.Prepared
public import OAI.NumberTheory.ShaAV.Seed.Small.API
public import OAI.NumberTheory.ShaAV.Polar.Bertini
import OAI.NumberTheory.ShaAV.Seed.Trap.Segre

/-!
# Producing prepared tuples

Start with the mixed family: sections obtained locally whose norm is controlled
and whose values give, pointwise, Segre coordinates. These give `Wide` (the first
factor records the difference from the local center). Choose coefficients
via `BertiniTheory` so that the combined tuple has `Robust`; hence by
`TaylorCover.perturb` it has the desired stability and separation.
Moreover comparison with probes follows by interpreting that same linear
combination as a multilinear test.

The output is `PreparedExists` as needed for trapping. The remaining input
is local analytic control of sections (`TestsExist`).
-/

noncomputable section
namespace SAV.Trap

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

variable (X : AV)

/-- Tests with quantitative control in a cover as in `TaylorCover`.
We ask for some radius r as small as desired, uniform in center, multiplier
and place. -/
@[expose] public def TestsExist : Prop :=
  ∀ (X : AV) [X.Standard] [X.Algebraic], ∀ ε : ℝ, 0 < ε →
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r ≤ ε ∧
      ∀ (n : ℕ) (w : World) [Mist.Ultra w.v] (c : X), ∃ test,
        TaylorCover w.v (X.meter n 1 w) (X.sec n 1) (centered X w c) test r ∧
        ∀ f : Fin X.g → X → ℂ, (∀ j, f j ∈ X.sec n 1) →
          (Clear test f ↔ X.Transverse (n^2 * 1) (fun j => X.geo n 1 (f j)))

variable {X}

section Combo
variable {I : Type} [Fintype I] {V : Amb} {w : World} {n : ℕ}
  (g : I → X → ℂ) (a : I → ℂ)

private def mix := ∑ i, a i • g i

private lemma mix_mem (hg : ∀ i, g i ∈ X.sec n 1) : mix g a ∈ X.sec n 1 :=
  sum_mem fun i _ => Submodule.smul_mem _ _ (hg i)

private lemma mix_cov {act : AutC → X → X} {K : Amb} (hk : K ≤ V)
    (hg : ∀ i, Covariant act K (g i)) (ha : ∀ i, a i ∈ V) :
    Covariant act V (mix g a) := by
  intro σ hσ x
  simp [mix, Finset.sum_apply, hg _ σ (hσ.mono hk), hσ _ (ha _)]

private lemma mix_bound [MetricKit] [X.Standard] [X.Algebraic] [Mist.Ultra w.v]
    (hg : ∀ i x, X.fee n 1 w (g i) x ≤ 1) (ha : ∀ i, w.v (a i) ≤ 1) (x : X) :
    X.fee n 1 w (mix g a) x ≤ 1 := by
  have pos := X.meter_pos n 1 w x
  rw [AV.fee, mix, Finset.sum_apply, ← le_div_iff₀ pos]
  refine (w.v_sum _ _ (show 0 ≤ 1 / X.meter n 1 w x by mist only [pos])
    (fun i _ => ?_)).trans (by mist only)
  rw [Pi.smul_apply, smul_eq_mul]
  mist only [pos, hg i x, ha i] unfold [AV.fee]

private lemma adjust [Mist.Ultra w.v] (i k : I) (u v : ℂ)
    (hu : w.v u < 1) (hv : w.v v < 1) :
    ∃ b, (∀ t, w.v (b t - a t) < 1) ∧ mix g a + u • g i + v • g k = mix g b := by
  classical
  refine ⟨fun t => a t + ((if i=t then u else 0) + (if k=t then v else 0)), ?_, ?_⟩
  · intro t
    rw [add_sub_cancel_left]
    split_ifs <;> mist
  · simp [mix, add_smul, Finset.sum_add_distrib, ite_smul, add_assoc]

end Combo

private lemma bertini [BertiniTheory] (X : AV) [X.Standard] :
    ∃ D : ℕ, ∀ {n : ℕ}, 2 ≤ n →
      ∀ {V : Amb} {p : Nat.Primes}, ResidueWide V p (n^D) → ∀ e : Pad p,
      ∀ {I : Type} [Fintype I] (g : I → X → ℂ),
        (∀ i, g i ∈ X.sec n 1) → (∀ x, ∃ i, g i x ≠ 0) →
      ∀ test, (∀ f : Fin X.g → X → ℂ, (∀ j, f j ∈ X.sec n 1) →
        (Clear test f ↔ X.Transverse (n^2 * 1) (fun j => X.geo n 1 (f j)))) →
      ∃ a : Fin X.g → I → ℂ,
        (∀ j i, a j i ∈ V) ∧ (∀ j i, (World.fin e).v (a j i) ≤ 1) ∧
        Robust (World.fin e).v test g (fun j => mix g (a j)) := by
  classical
  obtain ⟨C, choose⟩ := BertiniTheory.bertini X
  refine ⟨3*C+1, ?_⟩
  intro n hn V p res e I _ g mem free test clear
  let w := World.fin e
  obtain ⟨t, ht, sep⟩ := res e
  let s := Finset.univ.image t
  have good : ∀ x ∈ s, x ∈ V ∧ w.v x ≤ 1 := by
    simp only [s, Finset.mem_image]
    rintro _ ⟨i, -, rfl⟩
    exact ht i
  have apart : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ w.v (x-y) := by
    simp only [s, Finset.mem_image]
    rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ h
    exact (sep i j (ne_of_apply_ne _ h)).ge
  have many : (n^2 * 1 + 2)^C < s.card := by
    have inj : Function.Injective t := by
      intro i j eq
      by_contra ne
      simpa [eq] using sep i j ne
    simp only [s, Finset.card_image_of_injective _ inj, Finset.card_univ,
      Fintype.card_fin, mul_one]
    calc
      _ ≤ (n^3)^C := Nat.pow_le_pow_left (by nlinarith) _
      _ < _ := by rw [← pow_mul]; exact pow_lt_pow_right₀ (by omega) (by omega)
  have nz x : ∃ i, X.geo n 1 (g i) x ≠ 0 :=
    (free x).imp fun i h => mul_ne_zero (pow_ne_zero _ (X.normer_ne_zero n x)) h
  obtain ⟨a, ha, trans⟩ := choose (fun _ => 0) (fun i => X.geo n 1 (g i))
    (fun _ => Submodule.zero_mem _) (fun i => X.mem_sec.mp (mem i)) nz
    w.v Mist.Ultra.na s (fun x hx => (good x hx).2) apart many
  refine ⟨a, fun j i => (good _ (ha j i)).1, fun j i => (good _ (ha j i)).2,
    fun i k u v hu hv => ?_⟩
  choose b near eq using fun j => adjust g (a j) i k _ _ (hu j) (hv j)
  rw [funext eq]
  refine (clear _ (fun j => mix_mem g (b j) mem)).mpr ?_
  simpa only [mix, ← AV.geoLM_apply, map_sum, map_smul, zero_add] using trans b near

variable [MetricKit]

private lemma mixed [X.Standard] [X.Algebraic] (n : ℕ) (w : World) [Mist.Ultra w.v] (c : X)
    {K : Amb} {B r : ℝ} (hB : 0 < B) (hr : 0 < r) (hr' : r < 1) (hsmall : r ≤ (B⁻¹)^2)
    {I : Type} [Fintype I] [DecidableEq I] (m : I → ℕ) (b : I → X) (hb : ∀ i, X.Rat K (b i))
    (t : I) (hm : m t = 1) (hbt : b t = 0)
    (g : (I → X.ι) → X → ℂ) (mem : ∀ i, g i ∈ X.sec n 1)
    (seg : ∀ x, Segre X (fun j => m j • (c-x) + b j) (fun i => g i x))
    (upper : ∀ i x, X.fee n 1 w (g i) x ≤ 1) (lower : ∀ x, ∃ i, B⁻¹ ≤ X.fee n 1 w (g i) x) :
    (∀ x, ∃ i, g i x ≠ 0) ∧
    Wide w.v (X.meter n 1 w) (X.sec n 1) (centered X w c) r g ∧
    ∀ a, (∀ i, a i ∈ K) → (∀ i, w.v (a i) ≤ 1) →
      Comparable X n w c K (r^8) (mix g a) := by
  have pos := X.meter_pos n 1 w
  let row x i := g i x
  have lo x : B⁻¹ ≤ w.sup (row x) * X.meter n 1 w x := by
    obtain ⟨i, hi⟩ := lower x
    exact hi.trans (mul_le_mul_of_nonneg_right (w.le_sup (row x) i) (pos x).le)
  have hi x : w.sup (row x) * X.meter n 1 w x ≤ 1 :=
    (le_div_iff₀ (pos x)).mp (w.sup_le (by mist only [pos x]) fun i =>
      (le_div_iff₀ (pos x)).mpr (upper i x))
  refine ⟨?_, ⟨mem, upper, ?_⟩, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := lower x
    exact ⟨i, by mist +canonProp only [hi, hB] unfold [AV.fee]⟩
  · intro x y hxy _
    obtain ⟨i,j,h⟩ := Segre.wedge w (seg x) (seg y) t
    rw [hm, hbt, add_zero, add_zero, one_smul, one_smul] at h
    exact ⟨i,j, by
      mist only [hB, hsmall, hxy, h, lo x, lo y, pos x, pos y] unfold [centered]⟩
  · intro a ha ha'
    refine ⟨I, inferInstance, inferInstance, m, b, a, hb, ha, ha', fun x => ?_⟩
    have eq : w.v (mix g a x) = w.sup (row x) * probe X w m b a (c-x) := by
      rw [mix, Finset.sum_apply]
      exact Segre.value w (seg x) _ (fun _ => frame_rep ..) (fun _ => frame_sup ..) a
    have : 0 ≤ probe X w m b a (c-x) := w.v.nonneg _
    mist only [this, eq, lo x, hi x, hB, hsmall, hr, hr'] unfold [AV.fee]

public theorem prepare [SeedSmall.Theory] [BertiniTheory] (tests : TestsExist) :
    PreparedExists := by
  intro X _ _ F _ d
  obtain ⟨B, hB, supply⟩ := SeedSmall.Theory.mixed_local X F d
  obtain ⟨r, hr, hr', small, covers⟩ := tests X (B⁻¹ ^ 2) (by positivity)
  obtain ⟨D, choose⟩ := bertini X
  refine ⟨D, r^8, pow_pos hr _, by mist only [hr, hr'], ?_⟩
  intro n hn T ht V hV p res e
  let w := World.fin e
  let c := T.ctr e
  obtain ⟨m, b, g, hm, -, hb0, hb, mem, cov, seg, upper, lower⟩ := supply n hn T ht p e
  have le : F ⊔ padQ e ≤ V ⊔ ur e := sup_le_sup hV le_sup_left
  obtain ⟨free, wide, cmp⟩ := mixed n w c hB hr hr' small m b (fun j => (hb j).mono le)
    0 hm hb0 g mem seg upper lower
  obtain ⟨test, cover, clear⟩ := covers n w c
  obtain ⟨a, ha, ha', robust⟩ := choose hn res e g mem free test clear
  have hm j := mix_mem g (a j) mem
  have hu j := mix_bound g (a j) upper (ha' j)
  refine ⟨fun j => mix g (a j), fun j => ⟨hm j, ?_, hu j⟩, ?_, ?_⟩
  · exact mix_cov g (a j) (sup_le_sup_right hV _) cov
      (fun i => (show V ≤ V ⊔ padQ e from le_sup_left) (ha j i))
  · exact fun j => cmp (a j) (fun i => (show V ≤ V ⊔ ur e from le_sup_left) (ha j i)) (ha' j)
  · intro f fm near
    obtain ⟨good, sep⟩ := cover.perturb wide robust hm hu f fm near
    exact ⟨(clear f fm).mp good, sep⟩

end SAV.Trap
