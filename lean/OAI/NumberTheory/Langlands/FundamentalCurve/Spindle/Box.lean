module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Calorimeter
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Stamp

/-!
# The equipment box: semantics for stop cards
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]

variable {X : C} (a : Album S) (b : Calorimeter S)
variable {s : Sheet S X}

def Quota (l : Sleeve S X) (p : l.Band) (v : Plane → ℝ) :=
  ∀ u r x, b.heat l (wave p u r x) ≤ r^4 * v x

/-- Card realized via a graded riding sleeve. -/
structure Draw (l : Sleeve S X) (p : l.Band) (tok : a.Token l.s) (c : Card)
    (f : Fin l.n ≃ c.Ω) : Prop where
  valid : l.Valid
  rides : a.rides tok l.F (c.t ∘ f) c.w
  prob (i) : l.prob i = c.r (f i)
  labels : l.Labels p (c.g ∘ f)
  error : l.error p = c.e
  quota : Quota b l p c.v

def box {X : C} {s : Sheet S X} (tok : a.Token s) (p : Matrix s.slot (Fin 2) ℝ) : Set Card :=
  {c | ∃ n F f, Draw a b ⟨s,n,F⟩ p tok c f}

def store : Bank :=
  {B | ∃ (X : C) (s : Sheet S X), s.Valid ∧ 0 < len C X ∧
    ∃ (tok : a.Token s), ∃ p, box a b tok p = B}

variable {a b} {l : Sleeve S X} {p : l.Band} {tok : a.Token l.s}
variable {c : Card} {f : Fin l.n ≃ c.Ω}

lemma Quota.lower {v} (h : Quota b l p v) (hb : b.Valid) (hl : l.Valid) (x) :
    l.cool (slotSq M p x) ≤ v x := by
  simpa only [wave_sq, one_pow, one_smul, one_mul]
    using (hb.lower hl _).trans (h 1 1 x)

lemma quota_zero (hb : b.Valid) (hl : l.Valid) : Quota b l 0 0 := by
  intro u r x
  have hy := hb.upper hl 0 u 0 x
  have e : castProbe M (ι := l.s.slot) 0 x u = 0 := by funext i; simp [castProbe]
  simpa [wave,e] using hy

namespace Draw

variable (h : Draw a b l p tok c f)
include h

lemma mem : c ∈ box a b tok p := ⟨_,_,_,h⟩
lemma placed : box a b tok p ∈ store a b :=
  ⟨_,_,h.valid.sheet,h.valid.pos,_,_,rfl⟩

lemma avg (v) : c.avg v = l.expect (v ∘ f) := by
  rw [Card.avg, ← Equiv.sum_comp f]
  simp only [Sleeve.expect, Function.comp_apply, h.prob]

lemma legal [Abel N] [Measured N] (L : S.Laws) (ha : a.Valid) :
    c.Legal where
  nn k := by
    obtain ⟨i,rfl⟩ := f.surjective k
    rw [← h.prob]; exact h.valid.prob_nn i
  mass := by
    rw [← Equiv.sum_comp f]
    simp only [← h.prob, h.valid.sum_prob]
  g j := by rw [h.avg]; exact h.labels.sum h.valid L j
  t j := by
    rw [h.avg]
    simp only [Sleeve.expect, Sleeve.prob, Function.comp_apply, div_mul_eq_mul_div, ← Finset.sum_div]
    have e := (ha.quality h.rides h.valid).1 j
    simp only [Function.comp_apply] at e
    rw [e, zero_div]

lemma scale {u v : ℝ} (hu : 0 ≤ u) {tok' : a.Token l.s}
    (hr : a.rides tok' l.F (v • (c.t ∘ f)) (v^2 • c.w)) :
    Draw a b l (Real.sqrt u • p) tok' (c.scale u v) f where
  valid := h.valid
  rides := hr
  prob := h.prob
  labels := by
    have e := h.labels.smul (Real.sqrt u)
    rw [Real.sq_sqrt hu] at e
    exact e
  error := by
    funext x y
    rw [l.error_smul, h.error, show (4:ℕ)=2*2 by decide, pow_mul, Real.sq_sqrt hu]
    rfl
  quota q r x := by
    rw [wave_smul]
    refine (h.quota q _ x).trans ?_
    rw [mul_pow, show (4:ℕ)=2*2 by decide, pow_mul (Real.sqrt u), Real.sq_sqrt hu, mul_assoc]; exact le_rfl

end Draw

def issue (l : Sleeve S X) (p : l.Band) (g t : Fin l.n → Triple) (v w : Plane → ℝ) : Card where
  Ω := Fin l.n
  r := l.prob
  g := g
  t := t
  e := l.error p
  v := v
  w := w

lemma draw_issue (hl : l.Valid) {t w} (hr : a.rides tok l.F t w) {g} (hg : l.Labels p g)
    {v} (hv : Quota b l p v) :
    Draw a b l p tok (issue l p g t v w) (Equiv.refl _) :=
  ⟨hl, hr, fun _ => rfl, hg, rfl, hv⟩

lemma coin_box (hb : b.Valid) {tok : a.Token s} {q} (h : a.Coin tok q) :
    box a b tok 0 ∈ store a b ∧ ∃ c ∈ box a b tok 0, Move c q := by
  rcases h with ⟨n,F,t,hl,ht,hr⟩
  have d := draw_issue hl hr (Sleeve.labels_zero _) (quota_zero hb hl)
  refine ⟨d.placed,_,d.mem,rfl,?_,rfl,rfl,ht⟩
  funext x y; exact Sleeve.error_zero ..

lemma scale_box (ha : a.Valid) {B} (h : B ∈ store a b) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ Z ∈ store a b, ∀ c ∈ B, c.scale u v ∈ Z := by
  rcases h with ⟨X,s,hs,hX,tok,p,rfl⟩
  obtain ⟨tok',ht⟩ := ha.scale tok v hv
  refine ⟨box a b tok' (Real.sqrt u • p), ⟨_,_,hs,hX,_,_,rfl⟩,?_⟩
  rintro c ⟨_,_,_,d⟩
  exact (d.scale hu (ht d.rides d.valid)).mem

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
