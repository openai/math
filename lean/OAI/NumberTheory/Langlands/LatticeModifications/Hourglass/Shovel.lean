module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Fill
public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Interval
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.LooseWidths

/-!
# A mixed width word fits the twinkle test with a metered packet
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Filter Supply PIT FullTest
open scoped Ac Topology

variable {I : Type} {l : Hardware I} {s : Station I} {M : Machine I}


def peg (D : I → Tokens) (x : Col → ℚ) : Term I Idle :=
  ⟨D, ⟨x, fun i => (D i).width, 0⟩⟩

@[simp] theorem use_text (M : Machine I) (D : I → Tokens) : (Batch.text M D).use = D :=
  Batch.use_word ..

@[simp] theorem weight_text (M : Machine I) (D : I → Tokens) (i) :
    weight M (Batch.text M D) i = 1 := by
  simp [Batch.text]

@[simp] theorem word_text (M : Machine I) (D : I → Tokens) (i j) :
    word ((Batch.text M D i).term j) = D i :=
  Batch.word_term ..

theorem clean_text (M : Machine I) (D : I → Tokens) (U : UFrame I) :
    (Batch.text M D).Clean U := by
  refine .of_forall fun i j => ?_
  rw [word_text]
  rfl

theorem tight {N : I → Ac.{0}} {p : Sheet N Idle} (h : WideL s p) (c ε) (pos : 0 < ε) :
    ∀ᶠ i in s.U.f, ∀ j, |(word ((p.box i).term j)).widthR c - p.tag.width c| < ε := by
  obtain ⟨r,hr,re⟩ := exists_rat_btwn pos
  filter_upwards [h.uniform.approaches c r (by exact_mod_cast hr)] with i k j
  apply lt_trans _ re
  unfold Tokens.widthR
  exact_mod_cast k j

theorem close {p : Sheet M.N Idle} (h : BroadL M s (mixed I) p) : Close s l p :=
  ⟨h.usage, h.clean, h.bound, tight h.toWideL _⟩

variable {m : I → Marker} {p : Sheet M.N Idle}

def spot (l : Hardware I) (x : ℝ) : Col → ℝ := fun c => if c = l.col then x else 0

theorem splash (b : Bare s l) (h : MeterL s m p)
    {y : Turn s l} (o : y.Opens p) (e : s.Before y.Y fun i => (m i).word) :
    Twinkle s (spot l (y.width + p.tag.width l.col)) m (p.box.mul (.text M y.Y)) := by
  have u : Fresh s.U p.box (.text M y.Y) := by
    simpa only [Fresh, use_text] using o.disjoint.mono fun _ h => h.symm
  let a := p.box.mul (.text M y.Y)
  have cat := h.clean.cat (clean_text ..) u
  have supp : ∀ᶠ i in s.U.f, ∀ j, s.F.supports (word ((a i).term j)).width := by
    filter_upwards [cat, h.uniform.terms, b.support y.usage.toAllowed] with i c t sY
    rintro ⟨j,k⟩
    rw [(c j k).2.2, Tokens.width_union (c j k).2.1, word_text]
    intro d hd
    rw [Pi.add_apply, (t j).2 d hd, sY d hd, add_zero]
  let x := y.width + (p.tag.width l.col : ℝ)
  have lim (ε : ℝ) (pos : 0 < ε) : ∀ᶠ i in s.U.f, ∀ j,
      |(word ((a i).term j)).widthR l.col - x| < ε := by
    filter_upwards [cat, tight h.toWideL l.col _ (half_pos pos),
      (Metric.tendsto_nhds.mp y.limit _ (half_pos pos))] with i c t w
    rintro ⟨j,k⟩
    specialize t j
    unfold Tokens.widthR at t ⊢
    rw [(c j k).2.2, Tokens.width_union (c j k).2.1, word_text, Pi.add_apply,
      Rat.cast_add, abs_lt]
    rw [Real.dist_eq, abs_lt] at w
    rw [abs_lt] at t
    unfold x
    constructor <;> linarith only [w,t]
  have zero (d : Col) (hd : d ≠ l.col) : d ∉ s.F := by simpa [b.face]
  refine ⟨(h.allowed.union ?_).mono (h.clean.use_mul (clean_text ..)), ?_,
    h.badge.mono (fun _ k => k.2.1.1), ?_, ?_, ?_⟩
  · rw [use_text]
    exact y.usage.toAllowed
  · filter_upwards [cat, h.badge, e, supp, lim x o.positive] with i c g before hs w
    rintro ⟨j,k⟩
    refine ⟨(c j k).1, hs _, fun d => ?_, ?_⟩
    · by_cases hd : d = l.col
      · subst d
        have w := (abs_lt.mp (w ⟨j,k⟩)).1
        unfold Tokens.widthR at w
        have r : 0 < ((word ((a i).term ⟨j,k⟩)).width l.col : ℝ) := by linarith only [w]
        exact le_of_lt (by exact_mod_cast r)
      · exact (hs _ _ (zero d hd)).ge
    · rw [(c j k).2.2, word_text]
      exact (g.1 j).union before
  · intro d ε pos
    by_cases hd : d = l.col
    · simpa [hd,spot] using lim ε pos
    · filter_upwards [supp] with i hs j
      change |(word ((a i).term j)).widthR d - spot l x d| < ε
      simp [spot, hd, Tokens.widthR, hs j _ (zero d hd), pos]
  · intro r hr
    obtain ⟨⟨r,k⟩,he,rfl⟩ := Finset.mem_image.mp hr
    have hc : (r,k) = l.col := by simpa [b.face] using he
    exact ⟨k,he,by simpa [spot,hc] using o.positive⟩
  · simpa only [weight_mul, weight_text, mul_one] using h.mass

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
