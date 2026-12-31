module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Letters
public import OAI.SetTheory.Langlands.Few

/-!
# The kicking action

An extra, passive, long word x. Translate x by θ y, and z
by a cocycle. Controlled traffic with shift-adjusted readings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

open ArithmeticGeometry.Langlands Combinatorics.Langlands SetTheory.Langlands

open Word Real

private lemma traffic {Ω W : Type} [Finite Ω] [Nonempty Ω] (r s : Reading Ω)
    {e : Ω → W} {k} (h : Few k e)
    (he : ∀ w v, e w = e v → r.part.same w v → s.part.same w v) :
    r.traffic s ≤ log k := by
  obtain ⟨x, hx⟩ := r.exists_degree s
  let f (w : r.part.cell x) := s.part.label w
  have hh : Few k f := (h.comp Subtype.val).of_ker fun w v t => Quotient.sound
    (he _ _ t (Partn.same.trans (Partn.same.symm w.property) v.property))
  unfold Reading.traffic
  apply log_nat_mono
  rw [hx]
  exact (Set.ncard_le_ncard (show _ ⊆ Set.range f from
    by rintro _ ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩)).trans hh.ncard_le

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {G : Type} [Group G] [TopologicalSpace G]
variable (c : Codec E K) (R : Rows G K) {H Z : Type} {a b n : ℕ}

abbrev Total (H Z : Type) (a n : ℕ) := Active R H Z a n × Word K n

/-- Kicks use additively accumulated rows, acting as linear forms. -/
abbrev Row (n : ℕ) := Tape R n →+ Word K n

variable [AddCommGroup Z] (F : Word K n → Z) (θ : Row R n)

def slide (w : Total R H Z a n) : Total R H Z a n :=
  let x := w.2 - θ w.1.1
  ((w.1.1, w.1.2.1, w.1.2.2 + (F x - F w.2)), x)

lemma action (φ : Row R n) (w : Total R H Z a n) :
    slide R F θ (slide R F φ w) = slide R F (θ+φ) w := by
  simp only [slide, AddMonoidHom.add_apply]
  rw [add_comm (θ _), ← sub_sub]
  congr 3
  abel

lemma slide_zero (w : Total R H Z a n) : slide R F 0 w = w := by simp [slide]

def pulse : Equiv.Perm (Total R H Z a n) :=
  ⟨slide R F θ, slide R F (-θ),
    fun _ => by rw [action, neg_add_cancel, slide_zero],
    fun _ => by rw [action, add_neg_cancel, slide_zero]⟩

def turn (f : Z → U K H a) : Equiv.Perm (Total R H Z a n) where
  toFun w := ((w.1.1, w.1.2.1 - f w.1.2.2, w.1.2.2), w.2)
  invFun w := ((w.1.1, w.1.2.1 + f w.1.2.2, w.1.2.2), w.2)
  left_inv _ := by simp
  right_inv _ := by simp

variable (ha : a ≤ n) (g : G) (τ : Word K a → Z)

def lamp : Reading (Total R H Z a n) :=
  ((low c R ha g 0 τ).prod ⊥).comap (pulse R F θ)

lemma lamp_add (φ : Row R n) :
    (lamp c R (H := H) F θ ha g τ).comap (pulse R F φ) = lamp c R F (θ+φ) ha g τ := by
  ext; simp [lamp, pulse, action]

/-- Triangular loss: one label tracks another up to two controlled errors. -/
private lemma tri {Ω Y U : Type} [AddCommGroup U] [Finite Ω] [Nonempty Ω]
    (r s : Reading Ω) (s₁ s₂ : Ω → Y × U × Z)
    (hr : ∀ x y, r.part.same x y ↔ s₁ x = s₁ y) (hs : ∀ x y, s.part.same x y ↔ s₂ x = s₂ y)
    (h : ∀ x, (s₁ x).1 = (s₂ x).1)
    (f : Z → U) (g : Y → Z)
    {m n : ℕ}
    (hu : Few m fun x => (s₁ x).2.1 - (s₂ x).2.1 + f (s₂ x).2.2)
    (hz : Few n fun x => (s₁ x).2.2 - (s₂ x).2.2 + g (s₂ x).1) :
    r.toll s ≤ 2 * log ((m*n:ℕ) : ℝ) := by
  rw [two_mul]
  refine add_le_add (traffic r s (hu.pair hz) ?_) (traffic s r (hu.pair hz) ?_)
  · intro x y e d
    rw [hr] at d
    have b : (s₂ x).1 = (s₂ y).1 := by rw [← h, ← h, d]
    simp [d, b] at e
    rw [hs]
    exact Prod.ext b (Prod.ext (by simpa [e.2] using e.1) e.2)
  · intro x y e d
    rw [hs] at d
    simp [d] at e
    exact (hr x y).mpr (Prod.ext (by rw [h, h, d]) (Prod.ext e.1 e.2))

/-- f decodes σ with multiplier d, up to a controlled number of
errors (in the application, Taylor rounding errors). -/
structure Decodes (k : ℕ) (f : Z → U K H a) (σ : Word K a → Z)
    (d : U K H a) : Prop where
  adds : FewAdd k f
  tracks : Few k (fun m => f (σ m) - m • d)

def Delivered (σ : Word K a → Z) (k : ℕ) : Prop :=
  Few k (fun m => F (θ ((pull c R ha g).plug m)) + τ m - σ m)

theorem toll_bound [Finite H] [Finite Z] {k : ℕ} (hf : FewAdd k F)
    {f : Z → U K H a} {σ : Word K a → Z} {d}
    (near : Decodes k f σ d) (far : Delivered c R F θ ha g τ σ k) :
    ((lamp c R F θ ha g τ).comap (turn R f)).toll
      ((low c R ha g d σ).prod ⊥) ≤ 10 * log k := by
  let p := pull c R ha g
  let m (w : Total R H Z a n) := p.tap w.1.1
  have l : 2 * log ((k*k*(k*k*k) : ℕ) : ℝ) = 10 * log k := by
    push_cast
    rw [show (k:ℝ)*k*(k*k*k)= (k:ℝ)^5 by ring, log_pow]; ring
  rw [← l]
  refine tri _ _
    (fun w => tag c R ha g 0 τ (pulse R F θ (turn R f w)).1)
    (fun w => tag c R ha g d σ w.1) (by simp [lamp, low_same]) (by simp [low_same])
    (fun _ => rfl) f (fun y => F (θ y)) ?_ ?_
  · refine ((near.adds.sub_errors (fun w : Total R H Z a n => w.1.2.2) (σ ∘ m)).sub
      (near.tracks.comp m)).congr (fun w => ?_)
    change _ = (w.1.2.1 - f w.1.2.2 - m w • 0) - (w.1.2.1 - m w • d)
      + f (w.1.2.2-σ (m w))
    rw [smul_zero, Function.comp_apply]
    abel
  · let r (w : Total R H Z a n) := θ w.1.1
    let s w := θ (p.plug (m w))
    refine (((hf.sub_errors Prod.snd r).add (hf.sub_errors r s)).sub
      (Few.comp far m)).congr fun w => ?_
    change (F (w.2 - r w) - F w.2 + F (r w) + (F (r w - s w) - F (r w) + F (s w)))
      - (F (s w) + τ (m w) - σ (m w)) =
      w.1.2.2 + (F (w.2-r w)-F w.2) - τ (m w) - (w.1.2.2 - σ (m w)) +
        F (θ (w.1.1 - p.plug (m w)))
    rw [show θ (w.1.1 - p.plug (m w)) = r w - s w from map_sub ..]
    abel

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
