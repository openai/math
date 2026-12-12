module

public import OAI.NumberTheory.Transcendence.Schanuel.PhaseTest.Disk
public import OAI.NumberTheory.Transcendence.Schanuel.PhaseTest.GridEntropy
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Basic
import OAI.NumberTheory.Transcendence.Schanuel.CAT.Busemann

/-!
# Decoding by analytic disks

A vector can be decoded at a state when the state belongs to every
geodesically convex set containing the readings that approximate the
vector in mean square. We allow an analytic perturbation on a disk and
take the center of the resulting loop of states. We prove stability under
products and existence with logarithmic bounds on length and squared distance.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.PhaseTest

open OAI.Analysis.FiniteMean

open Circuit CAT Real
open scoped Alphabet

variable {X Y S S' : Type}

/-! ## Entropy to refine a statistic -/

section Packing

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation

variable [Alphabet X]

theorem meanSq_unif (q : X → ℂ) :
    meanSq q = (unif X).avg (fun i => ‖q i‖ ^ 2) := by
  let := Fintype.ofFinite X
  rw [unif_eq, Law.avg_uniform, meanSq, tsum_fintype, Nat.card_eq_fintype_card]
  rfl

theorem meanSq_cmp (q d : X → ℂ) :
    meanSq d ≤ 2 * (meanSq q + meanSq (fun i => q i - d i)) := by
  simpa using meanSq_sub q (fun i => q i - d i)

variable {s : X → S} {d q : X → ℂ} {r R : ℝ}

theorem FiberSeparated.shannon_le (h : FiberSeparated s d r) (hr : 0 < r) (hR : 1 ≤ R) :
    shannon (fun i => (s i, d i)) ≤ shannon s +
      (2 * log R + 8 + 4 / (R^2 * r^2) * meanSq d) := by
  rw [meanSq_unif]
  exact H_fiberSeparated _ hr h hR

theorem FiberSeparated.shannon_le_of_near (h : FiberSeparated s d ((1/2) / R)) (hR : 1 ≤ R)
    (near : meanSq (fun i => q i - d i) ≤ 4) :
    shannon (fun i => (s i, d i)) ≤ shannon s +
      (2 * log R + 136 + 32 * meanSq q) := by
  refine (h.shannon_le (by positivity) hR).trans ?_
  have he : 4 / (R^2 * ((1/2)/R)^2) = 16 := by field_simp; norm_num
  rw [he]
  linarith [meanSq_cmp q d]

theorem FiberSeparated.resolve (h : FiberSeparated s d (1/2)) (hr : 0 < r) (hr1 : r ≤ 1)
    (near : meanSq (fun i => q i - d i) ≤ 4 * r^2) :
    ∃ (T : Type) (t : X → T) (p : X → ℂ), Refines t s ∧ Refines t p ∧
      (∀ i, ‖q i - p i‖ ≤ r) ∧ shannon t ≤ shannon s + (160 + 32 * meanSq q) := by
  let f i := q i - d i
  let g i := cell r (f i)
  let t i := ((s i, d i), g i)
  refine ⟨_, t, q ∘ Function.invFun t ∘ t, .trans .fst .fst,
    .of_comp (g := q ∘ Function.invFun t), ?_, ?_⟩
  · intro i
    let j := Function.invFun t (t i)
    have : t i = t j := (Function.invFun_eq ⟨i, rfl⟩).symm
    simp only [t, Prod.mk.injEq] at this
    have : dist (q i) (q j) < r := by
      simpa only [f, this.1.2, dist_sub_right] using cell_diam hr this.2
    exact (dist_eq_norm ..).symm.trans_le this.le
  · have gbd : shannon g ≤ 24 := by
      refine (H_cell (unif X) f r le_rfl).trans ?_
      rw [log_one, ← meanSq_unif]
      change meanSq f ≤ _ at near
      field_simp
      linarith
    refine (shannon_pair_le _ _).trans ?_
    have hd := FiberSeparated.shannon_le_of_near (s := s) (d := d) (q := q) (R := 1) (by rwa [div_one]) le_rfl
      (near.trans (by nlinarith))
    rw [log_one] at hd
    linarith

end Packing

/-! ## Decoding predicate -/

variable {A : StateSpace} [Alphabet X] [Alphabet Y]

/-- `x` lies in the geodesically convex hull of readings refining `s` and decoding
`q` up to mean square error `ρ`. -/
def Decodes (x : A X) (s : X → S) (q : X → ℂ) (ρ : ℝ) : Prop :=
  ∀ c : Set (A X), Geoconvex c →
  (∀ (T : Type) (t : X → T) (d : X → ℂ), Refines t s → Refines t d →
    meanSq (fun i => q i - d i) ≤ ρ → A.read t 1 ∈ c) →
    x ∈ c

/-- `x` is the center of a loop decoding `p` plus an analytic perturbation.
`B` bounds its mean square on the circle. The decoding error is at most `ρ` in mean square. -/
def DiskDecodable (x : A X) (s : X → S) (p : X → ℂ) (B ρ : ℝ) : Prop :=
  ∃ (v : DiskPerturbation X B) (u : C(Circle, A X)), x = wCenter u ∧
    ∀ z : Circle, Decodes (u z) s (fun i => p i + v.d z i) ρ

namespace DiskDecodable

variable {x : A X} {y : A Y} {s : X → S} {p : X → ℂ} {B ρ B' ρ' : ℝ}

theorem nonneg (h : DiskDecodable x s p B ρ) : 0 ≤ B :=
  h.choose.nonneg

theorem mem (h : DiskDecodable x s p B ρ) {c : Set (A X)} (gc : Geoconvex c) (wc : WClosed c)
    (r : ∀ (T : Type) (t : X → T), Refines t s → A.read t 1 ∈ c) :
    x ∈ c := by
  obtain ⟨_, u, rfl, hu⟩ := h
  exact wc u fun z => hu z c gc fun T t _ h _ _ => r T t h

theorem read (A : StateSpace) (h : Refines s p) :
    DiskDecodable (A.read s 1) s p 0 0 := by
  refine ⟨DiskPerturbation.zeroPerturbation X, .const _ _, (wCenter_const _).symm,
    fun _ _ _ g => g _ s p (.refl _) h ?_⟩
  simp [DiskPerturbation.zeroPerturbation, meanSq_zero]

theorem mono (h : DiskDecodable x s p B ρ) (b : B ≤ B') (r : ρ ≤ ρ') :
    DiskDecodable x s p B' ρ' := by
  obtain ⟨v, u, h, hu⟩ := h
  exact ⟨v.mono b, u, h, fun z c gc g => hu z c gc fun _ _ _ r₁ r₂ m =>
    g _ _ _ r₁ r₂ (m.trans r)⟩

theorem coarsen (h : DiskDecodable x s p B ρ) {s' : X → S'} (r : Refines s s') :
    DiskDecodable x s' p B ρ := by
  obtain ⟨v, u, h, hu⟩ := h
  exact ⟨v, u, h, fun z c gc g => hu z c gc fun _ _ _ r₁ r₂ =>
    g _ _ _ (r₁.trans r) r₂⟩

theorem scale (h : DiskDecodable x s p B ρ) (a : ℂ) :
    DiskDecodable x s (fun i => a * p i) (‖a‖^2 * B) (‖a‖^2 * ρ) := by
  obtain ⟨v, u, h, hu⟩ := h
  refine ⟨v.scale a, u, h, fun z c gc g => hu z c gc fun _ _ d r₁ r₂ m =>
    g _ _ (fun i => a * d i) r₁ (r₂.trans (.of_comp (g := (a * ·)))) ?_⟩
  simpa only [DiskPerturbation.scale, ← mul_add, ← mul_sub, meanSq_mul]
    using mul_le_mul_of_nonneg_left m (sq_nonneg ‖a‖)

private lemma preim {U V : Type*} [MetricSpace U] [MetricSpace V] [Space U] [Space V]
    {f : U → V} (hf : Isometry f) {c : Set V} (gc : Geoconvex c) :
    Geoconvex {u | f u ∈ c} := by
  intro u hu v hv t
  exact Set.mem_ofPred.mpr ((hf.map_chord u v t).symm ▸ gc hu hv t)

theorem reindex (h : DiskDecodable x s p B ρ) (e : X ≃ Y) :
    DiskDecodable (run e x) (s ∘ e.symm) (p ∘ e.symm) B ρ := by
  obtain ⟨v, u, rfl, hu⟩ := h
  have w := PreservesInterpolation.wMap_run (X := A) e
  refine ⟨v.equiv e.symm, ⟨_, w.continuous.comp u.continuous⟩, w.map u _ (fun _ => rfl),
    fun z c gc g => hu z _ (preim (isometry_run (X := A) e) gc) ?_⟩
  intro T t d r₁ r₂ m
  rw [Set.mem_ofPred, A.run_read _ _ zero_le_one]
  refine g _ _ _ (r₁.comp _) (r₂.comp _) ?_
  exact (meanSq_equiv e.symm _).trans_le m

theorem prod (h : DiskDecodable x s p B ρ) {s' : Y → S'} {p' : Y → ℂ} (h' : DiskDecodable y s' p' B' ρ') :
    DiskDecodable (x ⊠ y) (Prod.map s s') (fun i : X × Y => p i.1 + p' i.2) (B+B') (ρ+ρ') := by
  obtain ⟨v, u, rfl, hu⟩ := h
  obtain ⟨v', u', rfl, hu'⟩ := h'
  have w := PreservesInterpolation.wMap_pack (X := A) (A := X) (B := Y)
  refine ⟨v.prod v', ⟨_, w.continuous.comp (u.continuous.prodMk u'.continuous)⟩,
    w.map u u' _ (fun _ => rfl), fun z c gc g =>
      hu z _ (preim (isometry_pack_right (u' z)) gc) fun _ t d s₁ r₁ m =>
      hu' z _ (preim (isometry_pack_left (A.read t 1)) gc) fun _ t' d' s₂ r₂ m' =>
        Set.mem_ofPred.mpr ?_⟩
  let f i := p i + v.d z i - d i
  let f' i := p' i + v'.d z i - d' i
  rw [← A.read_pair _ _ zero_le_one]
  refine g _ _ (fun i => d i.1 + d' i.2 + (mean f' - mean (v'.d z))) ?_ ?_ ?_
  · intro i j e; exact Prod.ext (s₁ (congrArg Prod.fst e)) (s₂ (congrArg Prod.snd e))
  · intro i j e
    dsimp only
    rw [r₁ (congrArg Prod.fst e), r₂ (congrArg Prod.snd e)]
  · calc
      _ = meanSq (fun i : X × Y => f i.1 + (f' i.2 - mean f')) := by
        apply congrArg meanSq
        funext i
        dsimp only [DiskPerturbation.prod, DiskPerturbation.center, f, f']
        ring
      _ ≤ _ := by
        rw [meanSq_prod_add _ (mean_center f')]
        exact add_le_add m ((meanSq_center_le f').trans m')

end DiskDecodable

/-! ## Attainment -/

private theorem length_center (u : C(Circle, A X)) :
    A.length (wCenter u) = ∫ z, A.length (u z) ∂circleMeasure := by
  simp only [A.length_def, MeasureTheory.integral_neg,
    Line.bus_wCenter _ (fun _ => A.parallel (u _))]

theorem DiskDecodable.dist_sq {x : A X} {s : X → S} {p : X → ℂ} {B ρ}
    (h : DiskDecodable x s p B ρ) :
    dist x (A.read s 1) ^ 2 ≤ A.length x - shannon s := by
  refine h.mem (c := {x | dist x (A.read s 1) ^ 2 ≤ A.length x - shannon s}) ?_ ?_ ?_
  · intro a ha b hb t
    simp only [Set.mem_ofPred, dist_comm _ (A.read s 1), StateSpace.length_chord] at *
    have h₀ := t.prop.1
    have h₁ := sub_nonneg.mpr t.prop.2
    refine (cn a b t _).trans ((sub_le_self _ (by positivity)).trans ?_)
    linear_combination (1-(t:ℝ))*ha + (t:ℝ)*hb
  · intro u hu
    have l : CircleIntegralBound (fun z => A.length (u z)) (A.length (wCenter u)) :=
      ⟨by fun_prop, (length_center u).symm.le⟩
    simpa only [Set.mem_ofPred, sub_eq_add_neg] using
      (l.add (.const (-shannon s))).sq_center u (A.read s 1) hu
  · intro T t rt
    rw [Set.mem_ofPred, A.dist_read_of_refines rt zero_le_one, A.length_read t zero_le_one,
      one_pow, one_mul, one_mul]

theorem exists_diskDecodable (ell : DiskExit.Elliptic) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (A : StateSpace) {k R : ℝ}, 1 ≤ k → 1 ≤ R →
      ∀ {X S : Type} [Alphabet X] (s : X → S) (p : X → ℂ),
        ∃ x : A X, DiskDecodable x s p (C / R^2) ((phaseRadius k / R)^2) ∧
        A.length x ≤ shannon s + log k + 2 * log R + 137 + 64 * (meanSq p + C / R^2) := by
  obtain ⟨C, c, h⟩ := exists_latticeLoop.{0,1} ell
  refine ⟨C, c, ?_⟩
  intro A k R hk hR X S _ s p
  have w := width_nonneg X
  let ε := (4 * width X + 1)⁻¹
  have e : 0 < ε := by unfold ε; positivity
  obtain ⟨F⟩ := h hk hR e p
    (fun d => A.read (fun i => (s i, d i)) 1)
    (A.read (@id X) 1)
  refine ⟨wCenter F.loop, ⟨F.perturbation, F.loop, rfl, fun z c gc g =>
    F.mem z c gc (fun d _ near => g _ _ d .fst .snd (meanSq_le fun i =>
      (dist_eq_norm ..).symm.trans_le (near i))) fun _ =>
      g _ _ (fun i => p i + F.perturbation.d z i) .id .id ?_⟩, ?_⟩
  · simp only [sub_self, meanSq_zero]; exact sq_nonneg _
  rw [length_center]
  let b := shannon s + (2 * log (√k * R) + 136)
  have q : CircleIntegralBound F.q ε := ⟨F.cont, F.small⟩
  have a := ((CircleIntegralBound.const b).add ((F.perturbation.add_integral_bound p).mul (a := 32) (by norm_num))).add
    (q.mul (a := 4 * width X) (by positivity))
  refine ((a.smaller (A.continuous_length.comp F.loop.continuous) ?_).le).trans ?_
  swap
  · unfold b
    have e1 : 4 * width X * ε ≤ 1 := by unfold ε; field_simp; linarith
    rw [log_mul (by positivity) (by positivity), log_sqrt (by positivity)]
    linarith
  intro z
  have hc (B : ℝ) : Geoconvex {x : A X | A.length x ≤ B} := by
    intro a ha b hb t
    rw [Set.mem_ofPred, A.length_chord]
    exact (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr t.prop.2))
      (mul_le_mul_of_nonneg_left hb t.prop.1)).trans_eq (by ring)
  have r : 1 ≤ √k * R := one_le_mul_of_one_le_of_one_le (by simpa using sqrt_le_sqrt hk) hR
  refine F.mem z _ (hc _) ?_ ?_
  · intro d sep near
    rw [Set.mem_ofPred, A.length_read _ zero_le_one, one_mul]
    have t : phaseRadius k / R ≤ 1 :=
      (div_le_one (by positivity)).mpr ((phaseRadius_le_one hk).trans hR)
    rw [add_assoc (shannon s)]
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (F.nonneg z))
    refine FiberSeparated.shannon_le_of_near (fun i j _ => sep i j) r ?_
    refine (meanSq_le (C := 1) fun i =>
      (dist_eq_norm ..).symm.trans_le ((near i).trans t)).trans ?_
    norm_num
  · intro hz
    rw [Set.mem_ofPred, A.length_read _ zero_le_one, one_mul, shannon_id]
    have hb : 0 ≤ b := by unfold b; linarith [shannon_nonneg s, log_nonneg r]
    exact le_add_of_nonneg_of_le (add_nonneg hb (mul_nonneg (by positivity) (meanSq_nonneg _)))
      (by nlinarith only [w, hz])

end OAI.NumberTheory.Transcendence.Schanuel.PhaseTest
