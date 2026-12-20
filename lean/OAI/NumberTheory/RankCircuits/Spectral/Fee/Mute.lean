module

public import OAI.NumberTheory.RankCircuits.Flags.Prox
public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Sum

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Loss

open NSA Dynamo Tally

set_option synthInstance.maxSize 1024

variable {G : Scale} {A : Arena G} {V : A.Obj} {S T : Set V.Aut}
  {L M : Loss V}

/-- Supported on `S` in that comparison of all hinges there implies
comparison of the loss itself. -/
def Mute (S : Set V.Aut) (L : Loss V) : Prop :=
  ∀ (w : Weights) (X : Pin → V.Pt) (Y : V.Pt),
    (∀ i ∈ S, ∀ a, (i Y).owe Y a ≤ w.E (fun p => (i (X p)).owe (X p) a)) →
    L Y ≤ w.E (fun p => L (X p))

theorem mute_owe {i} (hi : i ∈ S) (a) : Mute S (owe i a) :=
  fun _ _ _ d => d i hi _

theorem mute_zero : Mute S (0 : Loss V) := by
  intro w X Y _
  rw [zero_apply]
  focus_sum; intro; exact le_rfl

namespace Mute

lemma mono (h : Mute S L) (g : S ⊆ T) : Mute T L :=
  fun _ _ _ d => h _ _ _ fun _ hi => d _ (g hi)

lemma add (h : Mute S L) (g : Mute S M) : Mute S (L+M) := by
  intro w X Y d
  simp only [add_apply]
  refine (add_le_add (h w X Y d) (g w X Y d)).trans ?_
  focus_sum; intro; exact le_rfl

lemma smul (h : Mute S L) (s : G.R) : Mute S (s • L) := by
  intro w X Y d
  simp only [smul_apply]
  refine (mul_le_mul_of_nonneg_left (h w X Y d) (le_max_right s 0)).trans ?_
  focus_sum; intro; exact le_rfl

lemma rsum {I : NSA.Obj.{0}} [G.Small I] {f : I → Loss V}
    (hf : ∀ i, Mute S (f i)) : Mute S (rsum f) := by
  by_cases lf : Legal f
  · intro w X Y d
    simp only [rsum_apply lf, Weights.E]
    have hf' : Legal f := lf
    focus_sum
    exact fun i => hf i w X Y d
  · rw [Loss.rsum, dite_eq_right lf]
    exact mute_zero

lemma pin (h : Mute S L) {X Y : V.Pt}
    (d : ∀ i ∈ S, ∀ a, (i Y).owe Y a ≤ (i X).owe X a) :
    L Y ≤ L X := by
  simpa [Weights.E_const] using h .unary (fun _ => X) Y (by simpa [Weights.E_const])

lemma silent (h : Mute S L) {j : V.Aut}
    (c : ∀ i ∈ S, Commute i j) (X) : L (j X) = L X := by
  have e (i) (hi : i ∈ S) (a) : (i (j X)).owe (j X) a = (i X).owe X a := by
    change ((i*j) X).owe _ a = _
    rw [(c i hi).eq]; exact j.owe _ _ _
  exact le_antisymm (h.pin fun i hi a => (e i hi a).le)
    (h.pin fun i hi a => (e i hi a).ge)

lemma stable (h : Mute S L) {w} {P : (Pin → V.Pt) → V.Pt} (s : Stable w P)
    (c : ∀ i ∈ S, ∀ X, i (P X) = P (fun p => i (X p)))
    (X) : L (P X) ≤ w.E (fun p => L (X p)) :=
  h w X _ fun i hi _ => by rw [c i hi]; exact s.owe ..

variable [A.BoxCompact]

lemma prox (h : Mute S L) (c : ∀ i ∈ S, ∀ Z, M (i Z) = M Z)
    (w) (X) : L (M.prox w X) ≤ w.E (fun p => L (X p)) :=
  h.stable (M.stable w) (fun i hi _ => M.commute w _ _ (c i hi)) X

lemma cross (h : Mute S L) (g : Mute T M)
    (c : ∀ i ∈ S, ∀ j ∈ T, Commute i j)
    (w) (X) : L (M.prox w X) ≤ w.E (fun p => L (X p)) :=
  h.prox (fun i hi => g.silent (fun j hj => (c i hi j hj).symm)) w X

end Mute
end OAI.NumberTheory.RankCircuits.Arena.Loss
