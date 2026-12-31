module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.LensSeq.Conveyor
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Trial
import OAI.NumberTheory.Langlands.UFrame.Saturation
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Traveling beams

Reading analytic directions via `Travel`. It suffices to realize the bank
key by a direction at **one micro window** per sample. We recover
the direction as recession velocity. In the diagonal argument the
temperature diverges slowly relative to the sequence of travel
experiments.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open ArithmeticGeometry.Langlands.Adic _root_.Filter

variable {p : ℕ} [Fact p.Prime]

section

variable {X : GradeSys} {Key : Drift p → Type*} {d : Drift p}

/-- Analytic key on the given window realizes a direction. -/
def Bank.Beam (A : Bank X Key) (k : Key d) (x : d.T.X) (w : PosReal)
    (r : Score2 (X.win w)) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ a,
    A.cut k x w t a = (coneAdd (X.vertical w) (dilate t r)).ge a

private theorem Bank.Beam.ge {A : Bank X Key} {k : Key d} {x : d.T.X}
    {w : PosReal} {r : Score2 (X.win w)}
    (h : A.Beam k x w r) {t : ℝ} (ht : 0 < t) (a : ℝ) :
    (coneAdd (dilate t⁻¹ (X.vertical w)) r).ge a = A.cut k x w t (a / t⁻¹) := by
  let V := X.vertical w
  have hi := inv_pos.mpr ht
  have eq : coneAdd (dilate t⁻¹ V) r = dilate t⁻¹ (coneAdd V (dilate t r)) := by
    rw [dilate_coneAdd _ _ hi.le, dilate_dilate _ hi.le ht.le, inv_mul_cancel₀ ht.ne',
      one_dilate]
  rw [eq, h t ht.le, Score2.dilate_eq]
  exact Score.ge_scale _ hi _

end

namespace Travel

variable {I : Type} {U : UFrame I} {X S : GradeSeq.{0,0} U}
  {G : I → Type} {H : I → ℝ} {B : Batch.{0,0} U}
  {w v : I → PosReal}
  [∀ i, Mul (G i)] {Key : I → Drift p → Type*}
  {L : LensSeq X S G H} {M : Route G H B}
  {ρ : ∀ i, Gp p → G i} {d : I → Drift p} {q : ∀ i, (d i).Trial}
  {A : ∀ i, Bank (X.sys i) (Key i)} {keys : ∀ i, Finset (Key i (d i))}
  (T : Travel L M ρ q w v A keys)

abbrev source (c : T.C.Path) : Route G H B :=
  fun i => src M ρ q i (T.x i (c i))

/-- A key realizes given directions at one stage of travel,
at the sampled terminals and center. -/
def Up (i : I) (u : T.C.shares i → Score2 ((X.win w).L i))
    (z : Score2 ((X.win v).L i)) : Prop :=
  ∃ k ∈ keys i,
    (∀ s, (A i).Beam k (T.x i s).val (w i) (u s)) ∧
    (A i).Beam k (q i).c (v i) z

variable [CutRepAPI] [U.CI]

private theorem tilt {t : I → ℝ} (ht : Tendsto t U.f atTop)
    {f : (X.win w).Flags} {x : (X.win w).Rows} (h : (X.win w).Rep x f) :
    (X.win w).Rep (fun i => coneAdd
      (dilate (t i)⁻¹ ((X.sys i).vertical (w i))) (x i)) f := by
  simpa using CutRepAPI.coneAdd
    (CutRepAPI.dilate (X.vertical_rep w) (tendsto_inv_atTop_zero.comp ht)) h

/-- Traveling analytic directions indexed by markers. -/
theorem beam {f : T.C.Path → B.Path → (X.win w).Flags}
    {g : B.Path → (X.win v).Flags}
    (x : (i : I) → T.C.shares i → B.shares i → Score2 ((X.win w).L i))
    (y : (i : I) → B.shares i → Score2 ((X.win v).L i))
    (hx : ∀ c j, (X.win w).Rep (fun i => x i (c i) (j i)) (f c j))
    (hy : ∀ j, (X.win v).Rep (fun i => y i (j i)) (g j))
    (hu : ∀ᶠ i in U.f, ∀ j, T.Up i (fun s => x i s j) (y i j)) :
    T.flow.Carries (fun c => L.image (T.source c) w (f c)) (L.image (tgt M ρ q) v g) := by
  obtain ⟨n, hn, hc⟩ := U.diagonal (fun m => T.key m (Nat.cast_nonneg _))
  have ht : Tendsto (fun i => (n i : ℝ)) U.f atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  refine T.ferry.carries
    (fun i s j => coneAdd (dilate (n i : ℝ)⁻¹ ((X.sys i).vertical (w i))) (x i s j))
    (fun i j => coneAdd (dilate (n i : ℝ)⁻¹ ((X.sys i).vertical (v i))) (y i j))
    (fun c j => tilt ht (hx c j)) (fun j => tilt ht (hy j)) ?_
  filter_upwards [hu, hc, ht.eventually (eventually_gt_atTop 0)] with i hi hc' ht' h j a
  obtain ⟨k, hk, hl, hr⟩ := hi j
  simp only [(hl _).ge ht', hr.ge ht']
  exact hc' _ le_rfl h k hk _

/-- Traveling one plain analytic direction. -/
theorem plain {f : T.C.Path → (X.win w).Flags} {g : (X.win v).Flags}
    (x : (i : I) → T.C.shares i → Score2 ((X.win w).L i))
    (y : (X.win v).Rows)
    (hx : ∀ c, (X.win w).Rep (fun i => x i (c i)) (f c))
    (hy : (X.win v).Rep y g)
    (hu : ∀ᶠ i in U.f, T.Up i (x i) (y i)) :
    T.flow.Carries (fun c => L.plain.copyFlag w (f c)) (L.plain.copyFlag v g) := by
  have hs (c) : L.Full (T.source c) w := T.ferry.full_src c
  rw [← funext (fun c => L.image_const (hs c) (f c)), ← L.image_const T.ferry.full_tgt]
  exact T.beam (fun i s _ => x i s) (fun i _ => y i) (fun c _ => hx c)
    (fun _ => hy) (hu.mono fun _ hi _ => hi)

end Travel
end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
