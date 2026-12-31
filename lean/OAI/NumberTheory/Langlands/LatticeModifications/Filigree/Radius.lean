module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Gem

/-!
Contact depth comparisons for minted paths.
Time is measured in arc years.
Positive panel weights induce contact balls sandwiching nearby isotropic balls.
Include profiles with no legs: then the latitude at the only vertex
uses the unscaled depth parameter. Nevertheless a small rescaling
is harmless, thanks to the return twist.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Wall MGL FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

abbrev Box (q : l.Quake) (d : (q.profile false).BoxIdx → ℝ)
    (x y : q.String false) : Prop :=
  Tags.String.Box l.field.depth d x y

abbrev Disc (q : l.Quake) (t : ℝ) := Box q (fun _ => t)

namespace Span

variable (q : l.Quake) {x y : q.String false}

lemma migrate {d e} (h : Box q d x y)
    (hout : ∀ i, e ((q.profile false).outIdx i) ≤ d ((q.profile false).outIdx i))
    (hzero : e (.inl 0) ≤ (p : ℕ) * d (.inl (Fin.last _))) :
    Box q e x y := by
  constructor
  · intro i
    cases i using Fin.cases with
    | succ i =>
      exact (h.lat _).mono (l.field.depth_anti (hout (.inl i)))
    | zero =>
      rw [x.start, y.start]
      unfold Tags.twist
      apply Coset.Close.shiftMap _ _ _ _ (h.lat _)
      intro z hz
      rw [Ideal.mem_comap]
      refine l.field.depth_anti hzero ?_
      change Witt.Frame.frob z ∈ Witt.Frame.ideal (p:ℕ) _ (_ * _ / _)
      rw [mul_div_assoc]
      exact Witt.Frame.frob_mem_ideal.mpr hz
  · intro i
    exact (h.aux i).mono (l.field.depth_anti (hout (.inr i)))

abbrev steps (w : S.clock.Panel → ℝ) (t : ℝ) : (q.profile false).BoxIdx → ℝ :=
  fun i => (q.arr false).boxSpeed (p:ℕ) w i * t

lemma out (w t i) :
    steps q w t ((q.profile false).outIdx i)
      = w ((q.arr false).panelEquiv i) * t :=
  congrArg (· * t) ((q.arr false).boxSpeed_out _ _ _)

/-- The missing comparison at the zero vertex.
`hnil` is only required in the leg-free case. -/
lemma toward_steps {d w t} (h : Box q d x y)
    (hout : ∀ i, w ((q.arr false).panelEquiv i) * t ≤ d ((q.profile false).outIdx i))
    (hnil : Fin.last (q.profile false).word.length = 0 →
      t ≤ (p : ℕ) * d (.inl 0)) :
    q.Contact w t x y := by
  change Box q (steps q w t) x y
  refine migrate q h (fun i => by rw [out]; exact hout i) ?_
  rcases (q.profile false).boxWeight_frame (p:ℕ) (w ∘ (q.arr false).panelEquiv)
    with ⟨hz,hw⟩ | ⟨i,hz,hw⟩
  · have hs : steps q w t (.inl 0) = t :=
      (congrArg (· * t) hw).trans (one_mul _)
    rw [hs,hz]; exact hnil hz
  · have hs : steps q w t (.inl 0) = (p : ℕ) * (w ((q.arr false).panelEquiv (.inl i)) * t) :=
      (congrArg (· * t) hw).trans (mul_assoc ..)
    rw [hs,hz]
    exact mul_le_mul_of_nonneg_left (hout (.inl i)) (by positivity)

lemma nil (hnil : Fin.last (q.profile false).word.length = 0)
    (w t) : steps q w t (.inl 0) = t := by
  unfold steps Arrangement.boxSpeed
  rw [Profile.boxWeight_zero, hnil, Fin.cases_zero, one_mul]

lemma compare {w t w' t'} (h : q.Contact w t x y) (hcmp : ∀ i, w' i * t' ≤ w i * t)
    (hnear : t' ≤ (p : ℕ) * t) : q.Contact w' t' x y := by
  apply toward_steps q (d := steps q w t) h
  · intro i; rw [out]; exact hcmp _
  · intro hn; rwa [nil q hn]

lemma last_le {w : S.clock.Panel → ℝ} {t} (ht : 0 ≤ t) (h : ∀ i, 1 ≤ w i) :
    t ≤ steps q w t (.inl (Fin.last _)) := by
  generalize he : Fin.last _ = i
  cases i using Fin.cases with
  | zero => exact (nil q he _ _).ge
  | succ i =>
    change t ≤ steps q w t ((q.profile false).outIdx (.inl i))
    rw [out]
    exact le_mul_of_one_le_left ht (h _)

end Span

variable {q : l.Quake} {w : S.clock.Panel → ℝ} {x y : q.String false}
  {D : ℝ}

lemma contact_inner (h : q.Contact w D x y) (hD : 0 ≤ D) (hw : ∀ i, 1 ≤ w i) :
    Disc q D x y := by
  apply Span.migrate q (d := Span.steps q w D) h
  · intro i; rw [Span.out]; exact le_mul_of_one_le_left hD (hw _)
  · refine (le_mul_of_one_le_left hD (show (1:ℝ) ≤ (p:ℕ) from ?_)).trans ?_
    · exact_mod_cast p.property.one_lt.le
    exact mul_le_mul_of_nonneg_left (Span.last_le q hD hw) (by positivity)

lemma contact_outer (h : Disc q D x y) (hD : 0 ≤ D) {μ : ℝ} (hμ : 1 ≤ μ)
    (hw : ∀ i, w i ≤ μ) : q.Contact w (D/μ) x y := by
  apply Span.toward_steps q h
  · intro i
    have hp : 0 < μ := one_pos.trans_le hμ
    rw [← mul_div_assoc, div_le_iff₀ hp, mul_comm D]
    exact mul_le_mul_of_nonneg_right (hw _) hD
  · intro _
    exact (div_le_self hD hμ).trans (le_mul_of_one_le_left hD
      (by exact_mod_cast p.property.one_lt.le))

lemma contact_rescale (hD : 0 ≤ D) {η : ℝ} (lo : 1/2 ≤ η) (hi : η ≤ 1) :
    q.Contact (η⁻¹ • w) (η * D) x y ↔ q.Contact w D x y := by
  have eta : 0 < η := lt_of_lt_of_le (by norm_num) lo
  have p2 : (2:ℝ) ≤ (p:ℕ) := by exact_mod_cast p.property.two_le
  have agree (i) : (η⁻¹ • w) i * (η * D) = w i * D := by
    change η⁻¹ * _ * _ = _
    field_simp
  constructor
  · intro h
    refine Span.compare q h (fun i => (agree i).ge) ?_
    rw [← mul_assoc]
    exact le_mul_of_one_le_left hD (by
      calc
        (1 : ℝ) = 2 * (1/2) := by norm_num
        _ ≤ _ := mul_le_mul p2 lo (by norm_num) (by positivity))
  · intro h
    exact Span.compare q h (fun i => (agree i).le)
      (mul_le_mul_of_nonneg_right (hi.trans (one_le_two.trans p2)) hD)

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
