module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Public
public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.ChartBasic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.BasicCost
import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.WindowProof.ReadData
import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.WindowProof.TrayRuler
import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.WindowProof.Ordinary

/-! Given chart, cost, matrix and distance laws, assemble the survey theorem. -/

open OAI.NumberTheory.Langlands.WeightMonodromy

attribute [local instance] MT.Bank.Radial.control MT.Bank.Radial.split

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract.WindowProof

open EN
open scoped Ac
set_option autoImplicit false

open WeightMonodromy.MT WeightMonodromy.WChip Filter

variable [Env] {p : ℕ} [Fact p.Prime]
  {B : Bank} [B.Radial] {O : Optic B p .base} [O.Radial]
  {A : Sample p 1} {w : Sweep} {η : ℝ} {N : ℕ} {δ : ℝ}

local notation "T" => Register A w

namespace ReadData

variable (d : ReadData O A w η N δ)

omit [Env] in
private lemma ruler_ext {R : Type} {X Y : Ruler R}
    (h : ∀ {m : Type} [Fintype m] [DecidableEq m] {n : Type} [Fintype n] [DecidableEq n]
      {k : Type} [Fintype k] [DecidableEq k]
      (F : Matrix m k R) (G : Matrix n k R), X.d F G = Y.d F G) : X = Y := by
  cases X
  cases Y
  congr
  funext
  apply h

include d

section
omit [O.Radial]

private lemma card : Real.log (Nat.card T) = unitSize p w := by
  rw [Register, Stack.card, d.alpha.card, Nat.cast_pow, Real.log_pow, Nat.cast_pow,
    Real.log_pow, unitSize]
  ring

private lemma size_eq : EN.rate B.geo (.ofFinite T) = unitSize p w :=
  (B.physicalRad _).trans d.card

private lemma size_pos : 0 < unitSize p w := by
  unfold unitSize Sweep.d
  have := d.size
  have := Partition.logP p
  positivity

private lemma law (M : MatrixLaw B.geo) (h : ℝ) (hh : h ∈ Set.Icc 0 η) :
    TrayLaw d.v h :=
  M (d.action h hh)

end

theorem valid (L : DistanceLaw B.geo) (M : MatrixLaw B.geo) :
    (windowRuler O A w η).Valid ((key p)^N) (2*δ) := by
  have : windowRuler O A w η = trayRuler d.v η (unitSize p w) := by
    apply ruler_ext
    intros
    simp only [windowRuler, trayRuler, d.reading_eq]
  rw [this]
  exact tray_valid L (d.law M) d.pos d.size_pos d.size_eq d.cost

private lemma ordinary_formula {m k : Type} [Fintype m] [Fintype k]
    (F : Matrix m k ℤ_[p]) :
    Pulls (reading O A w η (F.map (algebraMap ℤ_[p] (Seam p))))
      (Em.c B.geo (labOf (m → T)) η)
      (fun y i ↦ ∑ j, (PadicInt.toZModPow w.m (F i j)).val • y j) := by
  classical
  have kill (y : T) : p ^ w.m • y = 0 := by
    rw [nsmul_eq_mul, Nat.cast_pow, Stack.p_pow_zero, zero_mul]
  rw [d.reading_eq]
  exact pulls_ordinary (d.action η ⟨d.pos.le, le_rfl⟩) d.pos.le kill _ F

theorem day (L : DistanceLaw B.geo) (M : MatrixLaw B.geo) :
    WindowDay O A w η where
  card := d.card
  fit := d.panel_fit
  reps := WindowProof.reps A w
  recipe F x hl _ inc b hr X := by
    classical
    rw [d.reading_eq]
    have r := d.beam_recipe F x hl inc b hr
    exact ⟨fun h ↦ recipe_unique h r, fun e ↦ e.symm ▸ r⟩
  norm F hF := by
    rw [Em.c_zero, d.reading_eq]
    exact tray_norm L (d.law M) d.pos d.size_eq hF
  ordinary := d.ordinary_formula

end ReadData

/-! Produce reading data: descend the chart action at each relevant height. -/

local notation "S" => B.geo.socket

variable [WChip.Theorem]

omit [Env] [WChip.Theorem] in
private lemma seam_action {X : Type*} [Ring X]
    (r : AinfC p →+* X) (hr : r (post p) = 0) :
    ∃ q : Seam p →+* X, ∀ x, r x = q (toSeam p x) := by
  have h : postIdeal p ≤ RingHom.ker r :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hr)
  exact ⟨Ideal.Quotient.lift _ r (fun _ ha ↦ h ha), fun _ ↦ (Ideal.Quotient.lift_mk ..).symm⟩

private theorem evaluate (c : ChipBound p w η N δ) (span : 0 < w.span)
    (P : Chart O A w.m w.d w.t) (l : Seam p → AinfC p)
    (hl : ∀ x, toSeam p (l x) = x)
    (h : ℝ) (hh : h ∈ Set.Icc 0 η) :
    let v := fun x ↦ P.act w.span (l x)
    let F := (S).W.eval h
    ActFits v h ∧
    (h - δ * η) * unitSize p w ≤ mass (v ((key p)^N)) h ∧
    ∀ x, F.map (v (toSeam p x)) = F.map (P.act w.span x) := by
  intro v F
  have kill : F.map (P.act w.span (post p)) = 0 := by
    rw [Chart.act_apply]
    exact diag_zero _ _ _ fun i ↦ (c.bound (Nat.mod_lt _ span) _ h hh).1
  obtain ⟨r, hr⟩ := seam_action ((F.endHom _).comp (P.act w.span)) kill
  change ∀ x, F.map (P.act w.span x) = r (toSeam p x) at hr
  have act x : F.map (v x) = r x := by dsimp only [v]; rw [hr, hl]
  have agree x : F.map (v (toSeam p x)) = F.map (P.act w.span x) := by rw [act, hr x]
  refine ⟨⟨r, act⟩, ?_, agree⟩
  have key_eq : key p ^ N = toSeam p ((p * mu p)^N) := by simp [key]
  rw [mass, key_eq, agree, Chart.act_apply, diag_rank]
  calc
    _ = ∑ _ : Fin w.d, (h - δ * η) * (w.m * Real.log p) := by
      simp [unitSize]; ring
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ (c.bound (Nat.mod_lt _ span) _ h hh).2

private theorem canRead {H : ℝ} (law : ChartLaw O) (ha : w.adapted H η)
    (a : Alphabet A w.d) (c : ChipBound p w η N δ) : Nonempty (ReadData O A w η N δ) := by
  obtain ⟨-, size, div, pos, -⟩ := ha
  have nd : 0 < w.d := by unfold Sweep.d; positivity
  have count : w.J * w.span = w.d := Nat.mul_div_cancel' div
  have span := Nat.pos_of_mul_pos_left (show 0 < w.J * w.span by rwa [count])
  obtain ⟨P⟩ := law.make A w.m w.d w.t nd a.card a.width a.frob
  choose l hl using (show Function.Surjective (toSeam p) from Ideal.Quotient.mk_surjective)
  have ev := evaluate c span P l hl
  refine ⟨{
    alpha := a, pos, size, span, count
    fit := fun C r ↦ law.fit C w.m r pos.le c.precision
    basis := P.basis
    v := fun x ↦ P.act w.span (l x)
    action := fun h hh ↦ (ev h hh).1
    cost := fun h hh ↦ (ev h hh).2.1
    tile_rule := ?_
  }⟩
  intro C inc i
  have read := law.reading P inc w.span i rfl
    (Nat.add_sub_of_le (Nat.mod_le ..)).symm pos.le c.precision
  refine ⟨read.push, fun x b hb ↦ ?_⟩
  rw [(ev η ⟨pos.le, le_rfl⟩).2.2 x, coefficient, Socket.castAt_comp]
  exact (read.action x b hb).symm

variable (p)

public theorem assemble (L : ∀ B : Bank, ∀ [B.Radial], DistanceLaw B.geo)
    (M : ∀ B : Bank, ∀ [B.Radial], MatrixLaw B.geo)
    (C : CostLaw p)
    (charts : ∀ {B : Bank} [B.Radial] (O : Optic B p .base) [O.Radial], ChartLaw O) :
    WindowTheorem p where
  day H := by
    obtain ⟨c, _, h⟩ := C 0
    filter_upwards [h H] with m hm w η hw ha B _ O _ A hb
    obtain ⟨d⟩ := canRead (charts O) ha hb (hm w η hw ha)
    exact d.day (L B) (M B)
  accuracy N := by
    obtain ⟨c, hc, h⟩ := C N
    refine ⟨2*c, by positivity, fun H ↦ ?_⟩
    filter_upwards [h H] with m hm J t η ha R hR
    obtain ⟨B, O, A, _, _, hb, rfl⟩ := hR
    obtain ⟨d⟩ := canRead (charts O) ha hb (hm _ _ rfl ha)
    rw [mul_assoc]
    exact d.valid (L B) (M B)

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract.WindowProof
