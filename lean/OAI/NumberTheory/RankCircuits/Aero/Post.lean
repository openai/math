module

public import OAI.NumberTheory.RankCircuits.Aero.Issue

/-! # Unscored assets -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

variable {S K A B C : Type} [Field K] {P : Market S K}
variable [CommSemiring A] [Algebra K A] [CommSemiring B] [Algebra K B]
variable [CommSemiring C] [Algebra K C]

variable {X Y : Type} {L : Layout S X} {M : Layout S Y} {f : X → A} {g : Y → A}

/-- Post an asset on a layout, no scores. -/
def post (P : Market S K) (L : Layout S X) (f : X → A) : Asset P A :=
  mint P (baseDev L f)

lemma charge_post [Finite X] (T : A →ₗ[K] K) (L : Layout S X) (f) :
    charge T (post P L f) = embedBot (P.q.val L (fun x => T (f x))) := by
  rw [post, charge_mint]
  exact P.base ..

lemma post_eq (e : X ≃ Y) (he : L.Local M e) (hf : ∀ x, f x = g (e x)) :
    post P L f = post P M g :=
  mint_eq e he hf fun _ => rfl

@[simp] lemma issue_post (h : A →ₐ[K] B) (L : Layout S X) (f) :
    issue h (post P L f) = post P L (fun x => h (f x)) :=
  issue_mint ..

lemma post_zero : post P (Layout.subsingle S Unit) (fun _ => (1:A)) = 0 := rfl

lemma post_add (L : Layout S X) (M : Layout S Y) (f : X → A) (g) :
    post P L f + post P M g = post P (L.prod M) (fun p => f p.1 * g p.2) := by
  unfold post
  rw [← mint_prod]
  exact mint_eq (.refl _) (fun _ _ _ h => h) (fun _ => rfl) (fun _ => zero_add _)


lemma post_sum {I : Type} [Fintype I] {X : I → Type}
    (L : ∀ i, Layout S (X i)) (f : ∀ i, X i → A) :
    ∑ i, post P (L i) (f i) = post P (Layout.pi L) (fun x => ∏ i, f i (x i)) := by
  unfold post
  rw [← mint_pi]
  exact mint_eq (.refl _) (fun _ _ _ h => h) (fun _ => rfl) (by simp)

lemma post_eq_coin [Finite X] (f : X → K) {c : ℝ} (hc : P.q.val L f = c) :
    post P L (fun x => algebraMap K A (f x)) = coin c :=
  scalar_eq A (D := baseDev L f) (by rw [P.base, hc]; rfl)

lemma post_le_coin [Finite X] (f : X → K) {c : ℝ} (hc : P.q.val L f ≤ c) :
    post P L (fun x => algebraMap K A (f x)) ≤ coin c :=
  scalar_le A (D := baseDev L f) (by
    rw [P.base]
    exact embedBot_le.mpr hc)

lemma post_kernel [Fintype X] [Fintype Y] (G : X × Y → K)
    (hp : (L.prod M).Pure G) (hc : ∀ x, ColumnBound P.v P.na 1 (fun y => G (x,y)))
    (hg : ∀ y, g y = ∑ x, G (x,y) • f x) :
    post P M g ≤ post P L f :=
  asset_le fun R => by
    rw [post, post, run_mint, run_mint]
    exact P.kernel G hp hc hg R


lemma post_forward [Fintype X] [Finite Y] (G : X × Y → K)
    (hp : (L.prod M).Pure G) (hc : ∀ p, P.v (G p) ≤ 1)
    (hu : ∀ x y z, G (x,y) ≠ 0 → G (x,z) ≠ 0 → y = z)
    (hg : ∀ y, g y = ∑ x, G (x,y) • f x) :
    post P M g ≤ post P L f := by
  let := Fintype.ofFinite Y
  exact post_kernel G hp
    (fun x => ColumnBound.of_single zero_le_one (fun _ => hc _) (hu x)) hg

lemma post_pull [Finite X] [Finite Y] (h : Y → X)
    (hl : M.Local L h) (hi : Function.Injective h) (hg : ∀ y, g y = f (h y)) :
    post P M g ≤ post P L f := by
  let := Fintype.ofFinite X
  refine post_forward _ (Layout.pure_eq (L.local_fst M) (hl.comp (L.local_snd M))) ?_ ?_ ?_
  · intro p; split <;> simp
  · simp only [ne_eq,ite_eq_right_iff,one_ne_zero]
    intro x y z hy hz
    exact hi (by grind)
  · simpa [ite_smul]

lemma post_push [Fintype X] [Finite Y] [DecidableEq Y] (h : X → Y)
    (hl : L.Local M h) (hg : ∀ y, g y = ∑ x, if h x = y then f x else 0) :
    post P M g ≤ post P L f := by
  refine post_forward _ (Layout.pure_eq (hl.comp (L.local_fst M)) (L.local_snd M)) ?_ ?_ ?_
  · intro p; split <;> simp
  · simp
  · simpa [ite_smul]
