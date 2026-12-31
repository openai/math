module

public import OAI.NumberTheory.Langlands.Tensor.SheetAPI
public import OAI.NumberTheory.Langlands.Tensor.ForkMk
public import Mathlib.Algebra.Module.LinearMap.End

/-! # Endpoint witness calculus -/

noncomputable section

@[expose] public section
namespace OAI.NumberTheory.Langlands.Tensor.Price

variable {K X V U : Type} [Field K]

/-!
`Probe p s`: a contextual tester on sheets supported in `s` (arguments and
all intermediate sheets except the final tester can be taken supported there).
`Weak p s x y fee`: `x` costs no more than `y` (plus `fee`) in all such contexts.
-/

inductive Probe (p : Price X K) (s : Finset X) :
    {V : Type} → [AddCommGroup V] → [Module K V] → (Sheet X V → EReal) → Prop where
  | read {V : Type} [AddCommGroup V] [Module K V] (z : Sheet X (V →ₗ[K] K)) :
      Probe p s (fun x => p.cost (x.zipWith z (fun v f => f v)))
  | zip {V U : Type} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
      {q : Sheet X U → EReal} (hq : Probe p s q)
      (z : Sheet X (V →ₗ[K] U)) (hz : z.support ⊆ s) :
      Probe p s (fun x => q (x.zipWith z (fun v f => f v)))
  | fork {V : Type} [AddCommGroup V] [Module K V] {q : Sheet X V → EReal} (hq : Probe p s q)
      (hs : s.Nonempty) (z : Sheet X V) (hz : z.support ⊆ s) :
      Probe p s (fun x => q (.fork s x z))

variable [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  {p : Price X K} {s : Finset X}

def Weak (p : Price X K) (s : Finset X) (x y : Sheet X V) (fee : ℝ) : Prop :=
  ∀ ⦃q : Sheet X V → EReal⦄, p.Probe s q → q x ≤ q y + fee

namespace Weak

variable {x y z : Sheet X V} {c d : ℝ}

theorem mono (h : p.Weak s x y c) (le : c ≤ d) : p.Weak s x y d :=
  fun _ hq => (h hq).trans (add_le_add le_rfl (by simpa))

theorem refl (x : Sheet X V) : p.Weak s x x 0 :=
  fun _ _ => by simp

theorem trans (h : p.Weak s x y c) (k : p.Weak s y z d) : p.Weak s x z (c+d) :=
  fun _ hq => by
    rw [add_comm c, EReal.coe_add, ←add_assoc]
    exact (h hq).trans (add_le_add (k hq) le_rfl)

theorem left (h : p.Weak s x y 0) (k : p.Weak s y z d) : p.Weak s x z d := by
  simpa using h.trans k

theorem right (h : p.Weak s x y c) (k : p.Weak s y z 0) : p.Weak s x z c := by
  simpa using h.trans k

theorem map (h : p.Weak s x y c) (f : V →ₗ[K] U) :
    p.Weak s (x.map f) (y.map f) c :=
  fun _ hq => by simpa using h (hq.zip (.singleton f) (by simp))

theorem shift (h : p.Weak s x y c) (a : ℝ) :
    p.Weak s (x.shift a) (y.shift a) c :=
  fun _ hq => by
    simpa [Sheet.zipWith_shift_right, show (fun v : V => v) = id from rfl] using
      h (hq.zip ((Sheet.singleton (LinearMap.id : V →ₗ[K] V)).shift a) (by simp))

theorem zip (h : p.Weak s x y c) {A : Type} {z : Sheet X A} (hz : z.support ⊆ s)
    (f : A → V →ₗ[K] U) :
    p.Weak s (x.zipWith z (fun v a => f a v)) (y.zipWith z (fun v a => f a v)) c :=
  fun _ hq => by
    simpa only [Sheet.zipWith_map_right] using h (hq.zip (z.map f) (by simpa))

theorem fork (h : p.Weak s x y c) (hs : s.Nonempty) (hz : z.support ⊆ s) :
    p.Weak s (.fork s x z) (.fork s y z) c :=
  fun _ hq => h (hq.fork hs z hz)

theorem read (h : p.Weak s x y c) {A : Type} (z : Sheet X A)
    (f : A → V →ₗ[K] K) :
    p.cost (x.zipWith z (fun v a => f a v)) ≤ p.cost (y.zipWith z (fun v a => f a v)) + c := by
  simpa only [Sheet.zipWith_map_right] using h (.read (z.map f))

end Weak

namespace Probe

variable {α β γ : Type}

private theorem pads_prod
    {a : Format X α} {v : α → V} {b : Format X β} {w : β → V} {f}
    (k : Pads a v b w f) (c : Format X γ) (g : γ → V →ₗ[K] U) :
    Pads (a.prod c) (fun i => g i.2 (v i.1)) (b.prod c) (fun i => g i.2 (w i.1))
      (fun i => (f i.1, i.2)) where
  fmt _ _ _ := and_congr (k.fmt ..) .rfl
  coeff _ := by rw [k.coeff]
  zero := by
    rintro ⟨j,l⟩ h
    rw [k.zero, map_zero]
    rintro ⟨i,rfl⟩
    exact h ⟨(i,l),rfl⟩

variable [Countable α] [Countable β]
variable [SheetAPI] {τ} (hp : p.Law τ)
variable {q : Sheet X V → EReal}
include hp

theorem pad (hq : p.Probe s q)
    {a : SFormat X α} {v : α → V} {b : SFormat X β} {w : β → V}
    (hb : b.fmt.On s) (f)
    (k : Pads a.fmt v b.fmt w f) (sc : ∀ i, a.score i = b.score (f i)) :
    q (.mk a v) = q (.mk b w) := by
  induction hq generalizing α β with
  | read z =>
    induction z using Sheet.inductionOn
    simp only [Sheet.zipWith_mk, hp.sheet.cost_mk]
    exact hp.sheet.pad _ (pads_prod k _ _) (fun _ _ => congrArg (· + _) (sc _))
  | zip _ z hz ih =>
    induction z using Sheet.inductionOn
    dsimp only
    rw [Sheet.zipWith_mk, Sheet.zipWith_mk]
    exact ih (hb.prod (Sheet.mk_on hz)) _ (pads_prod k _ _) (fun _ => congrArg (· + _) (sc _))
  | fork _ hs z hz ih =>
    induction z using Sheet.inductionOn
    have ha : a.fmt.On s := fun _ h _ _ => (k.fmt ..).mp (hb h _ _)
    dsimp only
    rw [Sheet.fork_mk hs (Sheet.mk_on' ha) hz, Sheet.fork_mk hs (Sheet.mk_on' hb) hz]
    apply ih (SFormat.on_sum ..) (Sum.map f id)
    · constructor
      · rintro _ (_|_) (_|_) <;> simp [k.fmt]
      · rintro (_|_) <;> simp [k.coeff]
      · rintro (j|l) h
        · apply k.zero
          rintro ⟨i,rfl⟩
          exact h ⟨.inl i,rfl⟩
        · exact (h ⟨.inr l,rfl⟩).elim
    · rintro (_|_) <;> simp [sc]

theorem mono (hq : p.Probe s q)
    {a b : SFormat X α} (v : α → V)
    (ha : a.fmt.On s) (e : a.fmt = b.fmt)
    {c : ℝ} (hc : 0 ≤ c) (sc : ∀ i, a.score i ≤ b.score i + c) :
    q (.mk a v) ≤ q (.mk b v) + c := by
  induction hq generalizing α with
  | read z =>
    induction z using Sheet.inductionOn
    simp only [Sheet.zipWith_mk, hp.sheet.cost_mk]
    apply hp.sheet.mono (congrArg (Format.prod · _) e)
    simp only [SFormat.prod_score]
    intro i _
    rw [add_right_comm _ _ c]
    exact add_le_add (sc _) le_rfl
  | zip _ z hz ih =>
    induction z using Sheet.inductionOn
    dsimp only
    rw [Sheet.zipWith_mk, Sheet.zipWith_mk]
    apply ih _ (ha.prod (Sheet.mk_on hz)) (congrArg (Format.prod · _) e)
    intro
    simp only [SFormat.prod_score]
    rw [add_right_comm _ _ c]
    exact add_le_add (sc _) le_rfl
  | fork _ hs z hz ih =>
    induction z using Sheet.inductionOn
    have hb : b.fmt.On s := e ▸ ha
    dsimp only
    rw [Sheet.fork_mk hs (Sheet.mk_on' ha) hz, Sheet.fork_mk hs (Sheet.mk_on' hb) hz]
    apply ih _ (SFormat.on_sum ..)
    · apply Format.ext; rintro _ (_|_) (_|_) <;> simp [e]
    · rintro (_|_)
      · exact sc _
      · exact le_add_of_nonneg_right hc

end Probe

namespace Law

variable [SheetAPI] {τ} (hp : p.Law τ)
include hp

theorem weak_pad {α β : Type} [Countable α] [Countable β]
    {a : SFormat X α} {v : α → V} {b : SFormat X β} {w : β → V}
    (hb : b.fmt.On s) (f) (k : Pads a.fmt v b.fmt w f)
    (sc : ∀ i, a.score i = b.score (f i)) :
    p.Weak s (.mk a v) (.mk b w) 0 ∧ p.Weak s (.mk b w) (.mk a v) 0 := by
  constructor <;> intro q hq <;> rw [hq.pad hp hb f k sc] <;> simp

theorem weak_shift {x : Sheet X V} (hx : x.support ⊆ s)
    {a b c : ℝ} (hc : 0 ≤ c) (h : a ≤ b + c) :
    p.Weak s (x.shift a) (x.shift b) c := by
  intro q hq
  exact hq.mono hp (a := x.shape.shift a) (b := x.shape.shift b) _ (Format.on_iff.mpr hx) rfl hc (by
    intro
    simp only [SFormat.shift_score, add_assoc]; exact add_le_add le_rfl h)

end Law
end OAI.NumberTheory.Langlands.Tensor.Price
