module

public import OAI.NumberTheory.Langlands.Probe.PricingAPI
public import OAI.NumberTheory.Langlands.Probe.Repaint
public import OAI.NumberTheory.Langlands.Probe.Reindex
public import OAI.NumberTheory.Langlands.Probe.Reframe
public import OAI.NumberTheory.Langlands.DG.Post
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
# Reindexing and coefficient displays
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory DG

variable [ComparisonAPI] {ι κ : Type} [Fintype ι] [Fintype κ]
  {d : ι → ℕ} {e : κ → ℕ}
  {A B : DGCat.{0}} [Stable A] [Stable B]

section

variable {P : Price A.triCat} {Q : Price B.triCat}

lemma display_relabel (r : Relabel d e) {V W}
    (v : View e (tests ℚ e A) P V)
    (w : Model d (tests ℚ d A) P W) {z} (hz : z ∈ upper) :
    (V (r.level z)).Display (W z) (r.res A).h := by
  refine (v.reframe r.reframe).display w _
    ⟨(r.res A).enh,⟨eqToIso (Strict.enh_h _)⟩⟩ ?_ hz
  intro x X
  change Tuned P ((eval ℚ e A (r.level x)).obj _) _ _
  rw [← r.eval_res A x]
  exact Tuned.refl ..

lemma display_zoom (u : Zoom ι) {V W}
    (v : View d (tests ℚ d A) P V)
    (w : Model d (tests ℚ d A) P W) {z} (hz : z ∈ upper) :
    (V z).Display (W (u.param z)) (u.res d A).h := by
  nth_rw 1 [← u.symm_param z]
  refine (v.reframe (u.reframe d)).display w _
    ⟨(u.res d A).enh,⟨eqToIso (Strict.enh_h _)⟩⟩ ?_ (u.param_mem hz)
  intro x X
  change Tuned P ((eval ℚ d A (u.level x)).obj _) _ _
  rw [← u.eval_res d A x]
  exact Tuned.refl ..

omit [ComparisonAPI] [Fintype ι] in
lemma post_square (d : ι → ℕ) (F : Enh A B) :
    Square (tests ℚ d A) (tests ℚ d B) (F.post (shape ℚ d)).h F.h :=
  fun _ _ => ⟨Iso.refl _⟩

lemma display_post {V W}
    (v : View d (tests ℚ d A) P V) (w : Model d (tests ℚ d B) Q W)
    {F : Enh A B} (f : P.Display Q F.h)
    {z} (hz : z ∈ upper) :
    (V z).Display (W z) (F.post (shape ℚ d)).h :=
  (post_square d F).display ⟨_,⟨Iso.refl _⟩⟩ f v w hz

lemma reach_post {V W}
    (v : View d (tests ℚ d A) P V) (w : Model d (tests ℚ d B) Q W)
    (F : Enh A B) {a b : ℝ}
    (ge : ∀ ⦃p X⦄, P.Ge p X → Q.Ge (p-a) (F.ob X))
    (low : ∀ ⦃p X⦄, P.Low p X → Q.Low (p+b) (F.ob X))
    (mass : ∃ K : ℝ, ∀ X, Q.mass (F.ob X) ≤ K * P.mass X)
    {z} (hz : z ∈ upper) :
    Reached (V z) (W z) (F.post (shape ℚ d)).h a b :=
  ComparisonAPI.reach _ v w ((post_square d F).relay ge low mass) hz

end

variable [PricingAPI] (P : {p : Price A.triCat // p.Complete})

lemma Relabel.display (r : Relabel d e) {z} (hz : z ∈ upper) :
    (price e P (r.level z)).Display (price d P z) (r.res A).h :=
  display_relabel r (model e P).toView (model d P) hz

lemma Zoom.display (u : Zoom ι) (d : ι → ℕ) {z} (hz : z ∈ upper) :
    (price d P z).Display (price d P (u.param z)) (u.res d A).h :=
  display_zoom u (model d P).toView (model d P) hz

variable {P} {Q : {q : Price B.triCat // q.Complete}}

lemma price_display_post {F : Enh A B}
    (f : P.val.Display Q.val F.h)
    (d : ι → ℕ) {z} (hz : z ∈ upper) :
    (price d P z).Display (price d Q z) (F.post (shape ℚ d)).h :=
  display_post (model d P).toView (model d Q) f hz

end OAI.NumberTheory.Langlands.Probe
