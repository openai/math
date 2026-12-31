module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Encoder

/-!
# Working blocks, moving all slots at once
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

lemma zero_inCube {J : Type*} : InCube (0 : J → ℝ) := fun _ => by simp

lemma InCube.neg {J : Type*} {x : J → ℝ} (hx : InCube x) : InCube (-x) :=
  fun j => by simpa using hx j

namespace Book

variable {M : Ac.{0}} {J L I : Type} [Fintype J] (B : Book M J L) (q : Params)

omit [Fintype J] in
def resting : I → M → ℝ := fun _ => B.fixed q

lemma rates_zero (s : I → Dial L) : B.rates q s 0 = B.resting q :=
  funext fun _ => B.rate_zero ..

end Book

namespace Block

variable {C D M : Ac.{0}} [Tensor C] [Tensor D]
    [Abel C] [Abel D] [Abel M] [Measured D]
    {W : Backstage C M} {f : TFun C D}
variable {J L I K : Type} [Fintype J]

structure Works (X : Block W f I) (B : Book M J L) (q : Params) : Prop
    extends Regime W f B q where
  rest : X.Fair (B.resting q) q.R
  spin (s : I → Dial L) {x} : InCube x → X.Fair (B.rates q s x) q.R

namespace Works

variable {B : Book M J L} {q : Params}
variable {X : Block W f I} {Y : Block W f K}

lemma pad (h : X.Works B q) (Z : Stage f) : (X.pad Z).Works B q :=
  ⟨h.toRegime,h.rest.pad Z, fun s _ hx => (h.spin s hx).pad Z⟩

lemma wire {σ} (h : X.Works B q) (e : X.Wire Y σ) : Y.Works B q :=
  ⟨h.toRegime,h.rest.move e (fun _ => rfl), fun s _ hx =>
    (h.spin (s ∘ σ) hx).move e (fun _ => rfl)⟩

lemma tensor (hx : X.Works B q) (hy : Y.Works B q) : (X.tensor Y).Works B q := by
  have split (d : I ⊕ K → M → ℝ) : d = Sum.elim (d ∘ Sum.inl) (d ∘ Sum.inr) :=
    funext (by rintro (_|_) <;> rfl)
  refine ⟨hx.toRegime,?_,?_⟩
  · rw [split (B.resting q)]
    exact hx.rest.tensor hy.rest
  · intro s x h
    rw [split (B.rates q s x)]
    exact (hx.spin (s ∘ Sum.inl) h).tensor (hy.spin (s ∘ Sum.inr) h)

lemma sum [Finite K] (g : Regime W f B q) {Z : K → Block W f I}
    (h : ∀ k, (Z k).Works B q) : (sum Z).Works B q :=
  ⟨g,
   Fair.sum g.toStudio g.valid.R_pos.le (fun _ => g.fixed) (fun k => (h k).rest),
   fun s _ hx => Fair.sum g.toStudio g.valid.R_pos.le (fun i => g.rate (s i) _)
    (fun k => (h k).spin _ hx)⟩


variable [LengthComplete D] [Fintype I]

lemma fees_total (h : X.Works B q) (s) {x} (hx : InCube x) :
    2 * X.fees (B.resting q) q.R ⊤ =
      X.fees (B.rates q s x) q.R ⊤ + X.fees (B.rates q s (-x)) q.R ⊤ := by
  rw [h.rest.fees_top,(h.spin s hx).fees_top,(h.spin s hx.neg).fees_top,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (B.rate_neg q (s i) ..).symm

lemma fees_mid (h : X.Works B q) (s) {x} (hx : InCube x) (u) :
    2 * X.fees (B.resting q) q.R u ≤
      X.fees (B.rates q s x) q.R u + X.fees (B.rates q s (-x)) q.R u := by
  rw [fees,fees,fees,Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← le_div_iff₀' (by norm_num : (0:ℝ) < 2)]
  apply ciSup_le
  intro y
  rw [le_div_iff₀' (by norm_num : (0:ℝ) < 2)]
  apply le_trans _ (add_le_add (((h.spin s hx).paid i).sound.offer_le u y)
    (((h.spin s hx.neg).paid i).sound.offer_le u y))
  dsimp only [offer,Book.rates,Book.resting]
  linarith only [B.rate_neg q (s i) x y.obj]

lemma collect_mid (h : X.Works B q) (s) {x} (hx : InCube x)
    {F : Score (Sb X.out)} (hF : F.L1) :
    2 * collect (X.fees (B.resting q) q.R) F ≤
      collect (X.fees (B.rates q s x) q.R) F +
      collect (X.fees (B.rates q s (-x)) q.R) F :=
  ((h.rest.regular.ticket hF).mul 2).le
    (((h.spin s hx).regular.ticket hF).add ((h.spin s hx.neg).regular.ticket hF))
    (h.fees_total s hx) (fun _ => h.fees_mid s hx _)

end Works
end Block

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
