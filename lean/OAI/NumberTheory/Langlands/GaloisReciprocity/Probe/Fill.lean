module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.TwistAPI
import OAI.NumberTheory.Langlands.IsLocallyConstant.LCTranslate

/-!
# Filling ordinary places

`Filler` records enough auxiliary twisting data for one pulse and a finite
set of places reserved for marking. Choose it after the color neighborhood
`U` is fixed, but before choosing amplitudes (constant on right translates
of `U`, and chord invariant). The amplitudes can thus undo the twist's phase
at an anchor. The resulting modulation passes all preparation tests at
ordinary places.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
open Set Filter
open scoped ComplexConjugate

lemma map_equal_prolongation (ψ : AbsGal ℚ →* ℂ) (q : Nat.Primes)
    (α β : ClosureHom ℚ ℚ_[q.val]) (w) :
    ψ (α.galMap w) = ψ (β.galMap w) := by
  obtain ⟨σ, rfl⟩ := β.exists_auto α (Subsingleton.elim ..)
  rw [ClosureHom.comp_galMap_apply, ClosureHom.auto_galMap_apply,
    map_mul, map_mul, mul_comm (ψ _ * _), ← mul_assoc, ← map_mul]
  simp

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {S : OpenSubgroup (AbsGal ℚ)}

section Twist
variable {C : Nat.Primes → ℕ} {ψ : AbsGal ℚ →* ℂ}

lemma Twist.chord (h : Twist C ψ) {g : S} (hg : Chord g) : ψ g = 1 := by
  obtain ⟨σ, hσ⟩ := hg
  apply h.even
  ext x
  exact NumberField.ComplexEmbedding.isConj_apply_apply hσ x

lemma Twist.inv (h : Twist C ψ) (g) : ψ g⁻¹ = conj (ψ g) := by
  apply left_inv_eq_right_inv (show ψ g⁻¹ * ψ g = 1 by rw [← map_mul]; simp)
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h.norm]; simp

lemma Twist.ne_two (h : Twist C ψ) {g} (hg : ψ g ≠ 1) : 2*(ψ g).re ≠ 2 := by
  intro he
  have hr : (ψ g).re = 1 := by linarith
  have := Complex.sq_norm_sub_sq_re (ψ g)
  rw [h.norm, hr, sub_self] at this
  exact hg (Complex.ext hr (sq_eq_zero_iff.mp this.symm))

lemma Twist.cosine (h : Twist C ψ) {k : S} {A : S → ℂ}
    (hk : ∀ g, A (k*g) = A g) :
    Cosine (fun g : S => (ψ g * A g).re) k (2*(ψ k).re) := by
  intro g
  simp only [hk, show A (k⁻¹*g) = A g by rw [← hk (k⁻¹*g), mul_inv_cancel_left]]
  change (ψ (↑k * ↑g) * _).re + (ψ ((↑k)⁻¹ * ↑g) * _).re = _
  rw [← Complex.add_re, map_mul, map_mul, ← add_mul, ← add_mul, h.inv, Complex.add_conj,
    mul_assoc, Complex.re_ofReal_mul]
  rfl

end Twist

namespace ProbeData

open Langlands

variable {d : ProbeData ι S}

lemma Basic.exists_invar (hd : d.Basic) :
    ∃ U : OpenSubgroup S, ∀ k ∈ U, d.Invar k := by
  obtain ⟨U, _, hU⟩ := (hd.lc_x.prodMk hd.lc_y).exists_normal_translate
  exact ⟨U, fun k hk => ⟨fun g => congrArg Prod.fst (hU k hk g).1,
    fun g => congrArg Prod.snd (hU k hk g).1⟩⟩

/-- Ordinary fillers, reserving a finite set `E` of primes for marking. -/
structure Filler (d : ProbeData ι S) (N : Nat.Primes → ℕ) (p : Pulse)
    (U : OpenSubgroup S) (E : Set Nat.Primes) where
  C : Nat.Primes → ℕ
  ψ : AbsGal ℚ →* ℂ
  small : OpenSubgroup S
  menu : Menu C
  twist : Twist C ψ
  large q : C q ≠ 0 → N q ≤ C q
  le : small ≤ U
  invar : ∀ k ∈ small, d.Invar k
  skip : ∀ q ∈ E, C q = 0
  fit : ∀ q ∉ E, d.Fit small q (C q)
  zero : ∀ q ∉ E, C q = 0 → p.D < Real.log q.val ∧ q.val ≠ ℓ

private lemma far_primes (D : ℝ) (l : ℕ) :
    ∀ᶠ q : Nat.Primes in cofinite, D < Real.log q.val ∧ q.val ≠ l := by
  have h : Tendsto (fun q : Nat.Primes => q.val) cofinite atTop :=
    Nat.cofinite_eq_atTop ▸ Subtype.val_injective.tendsto_cofinite
  have h' := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h)
  filter_upwards [h'.eventually (eventually_gt_atTop D), h.eventually (eventually_gt_atTop l)]
    with q hx hy using ⟨hx, hy.ne'⟩

lemma Fittable.filler [TwistAPI] (hf : d.Fittable) (hd : d.Basic)
    (N : Nat.Primes → ℕ) (p : Pulse) (U : OpenSubgroup S) (E : Set Nat.Primes) :
    Nonempty (d.Filler N p U E) := by
  classical
  obtain ⟨U', hu⟩ := hd.exists_invar
  let W := U ⊓ U'
  have hi (q : Nat.Primes) := ((eventually_ge_atTop 3).and
    ((eventually_ge_atTop (N q)).and (hf.high W q))).exists
  choose c h3 hn hc using hi
  let Cheap (q : Nat.Primes) :=
    d.Fit W q 0 ∧ p.D < Real.log q.val ∧ q.val ≠ ℓ
  let C q := if q ∈ E ∨ Cheap q then 0 else c q
  have high q (hne : C q ≠ 0) : C q = c q := ite_eq_right fun h => hne (ite_eq_left h)
  have hm : Menu C := by
    refine ⟨fun q hne => high q hne ▸ h3 q, ?_⟩
    filter_upwards [hf.cofinite W, far_primes p.D ℓ] with q h h'
    exact ite_eq_left (Or.inr ⟨h, h'⟩)
  obtain ⟨ψ, hψ⟩ := TwistAPI.twist hm
  refine ⟨⟨C, ψ, W, hm, hψ, fun q hne => high q hne ▸ hn q,
    inf_le_left, fun g hg => hu g hg.2, fun _ h => ite_eq_left (Or.inl h), ?_, ?_⟩⟩
  · intro q hq
    unfold C
    split
    · next h => exact (h.resolve_left hq).1
    · exact hc q
  · intro q hq hz
    simp [C, hq, show c q ≠ 0 by have := h3 q; omega] at hz
    exact hz.2

variable {N : Nat.Primes → ℕ} {p : Pulse} {U : OpenSubgroup S} {E : Set Nat.Primes}

lemma Filler.prepared (F : d.Filler N p U E)
    (hp : p.Basic) (hE : E.Finite)
    {m : Modulation S} (pm : m.toPulse = p) (A : S → ℂ)
    (hb : ∀ g : S, m.b g = (F.ψ g * A g).re) (hA : IsLocallyConstant A)
    (hu : ∀ k ∈ U, ∀ g, A (k * g) = A g)
    (hc : ∀ k, Chord k → ∀ g, A (k * g) = A g)
    (ho : ∀ q ∉ E, m.toll q = .ordinary (F.C q))
    (hm : ∀ q ∈ E, ∃ M, m.toll q = .marked M ∧ d.Marked m q M) :
    d.Prepared m N := by
  subst p
  have hb' (k : S) (hk : F.ψ k = 1) (hk' : ∀ g, A (k*g) = A g) : m.Invar k := by
    intro g; rw [hb, hb, hk']; change (F.ψ (↑k * ↑g) * _).re = _
    rw [map_mul, hk, one_mul]
  have ord {q c} (h : m.toll q = .ordinary c) : q ∉ E ∧ c = F.C q := by
    by_cases hq : q ∈ E
    · obtain ⟨_, he, _⟩ := hm q hq; rw [he] at h; cases h
    · rw [ho q hq] at h; exact ⟨hq, Toll.ordinary.inj h.symm⟩
  refine ⟨⟨⟨hp, ?_, fun h => hb' _ (F.twist.chord h) (hc _ h), ?_⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [funext hb]
    exact ((F.twist.lc.comp_continuous continuous_subtype_val).mul hA).comp Complex.re
  · filter_upwards [show Eᶜ ∈ cofinite from by simpa, F.menu.sparse] with q hq hz
    rw [ho q hq, hz]
  · intro q c h
    obtain ⟨hq, rfl⟩ := ord h
    have f := F.fit q hq
    have r := cutoff_le_last q (F.C q)
    refine ⟨⟨?_, F.zero q hq, fun α _ hw => f.mem α (r hw),
      fun α _ hw => hb' _ (F.twist.unram _ _ hw) (hu _ (F.le (f.small α (r hw))))⟩,
      fun α _ hw => F.invar _ (f.small α (r hw)), fun hn α _ hw => f.away hn α (r hw)⟩
    have := F.menu.high q
    omega
  · intro q M h
    by_cases hq : q ∈ E
    · obtain ⟨_, he, h'⟩ := hm q hq; rw [he] at h; cases h; exact h'
    · rw [ho q hq] at h; cases h
  · intro q c h e
    obtain ⟨hq, rfl⟩ := ord h
    rw [show (⟨_, Fact.out⟩ : Nat.Primes) = q from Subtype.ext e.symm]
    exact F.large q fun z => (F.zero q hq z).2 e
  · intro q c h
    rw [(ord h).2]
    exact F.large q
  · intro q c h hn
    obtain ⟨hq, rfl⟩ := ord h
    obtain ⟨α, w, hw, ha⟩ := F.twist.primitive q hn
    have f := F.fit q hq
    refine ⟨w, hw, _, F.twist.ne_two ha, fun β =>
      ⟨⟨_, f.mem β hw⟩, rfl, F.invar _ (f.small β hw), ?_⟩⟩
    rw [map_equal_prolongation F.ψ q α β, funext hb]
    exact F.twist.cosine (hu _ (F.le (f.small β hw)))

/-- Produce a nonzero test with no marks. -/
lemma Fittable.prepared_ordinary [TwistAPI] (hf : d.Fittable) (hd : d.Basic)
    (N : Nat.Primes → ℕ) (hp : p.Basic) :
    ∃ m : Modulation S, m.toPulse = p ∧ d.Prepared m N ∧
      (∀ q, ∃ c, m.toll q = .ordinary c) ∧ m.b 1 = 1 := by
  obtain ⟨F⟩ := hf.filler hd N p ⊤ ∅
  let m : Modulation S := ⟨p, fun g => (F.ψ g).re, fun q => .ordinary (F.C q)⟩
  exact ⟨m, rfl, F.prepared hp finite_empty rfl (fun _ => 1) (by simp [m])
    (.const _) (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by simp), fun q => ⟨_, rfl⟩, by simp [m]⟩

end ProbeData
end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
