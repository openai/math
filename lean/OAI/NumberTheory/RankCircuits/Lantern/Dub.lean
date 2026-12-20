module
public import OAI.NumberTheory.EllipticRank.XTR.Lookup.Compile

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SceneDub
open Equiv (Perm)
open XTR.Lookup

variable {A S X Y W : Type} (φ : Perm X →* Perm W)

/-- Two permutations obey the same choreography: same transition
on scratch, with corresponding actions on payload. -/
def Dub (p : Perm (S × X)) (q : Perm (S × W)) : Prop :=
  ∀ s, ∃ t, ∃ r : Perm X, (∀ x, p (s,x) = (t,r x)) ∧ (∀ y, q (s,y) = (t,φ r y))

lemma dub_dirty (g : Perm S) : Dub φ (dirty g) (dirty g) :=
  fun s => ⟨g s,1,fun _ => rfl, fun _ => by rw [map_one]; rfl⟩

lemma dub_ask (g : S → Perm X) : Dub φ (ask g) (ask (φ ∘ g)) :=
  fun s => ⟨s,g s,fun _ => rfl,fun _ => rfl⟩

variable {φ}
lemma Dub.mul {p p' : Perm (S × X)} {q q'}
    (h : Dub φ p q) (k : Dub φ p' q') : Dub φ (p*p') (q*q') := by
  intro s
  obtain ⟨t',r',e',f'⟩ := k s
  obtain ⟨t,r,e,f⟩ := h t'
  exact ⟨t,r*r',by simp [e',e],by simp [f',f]⟩

lemma dub_word {n} {p : Fin n → Perm (S × X)} {q : Fin n → Perm (S × W)}
    (h : ∀ i, Dub φ (p i) (q i)) : Dub φ (word p) (word q) := by
  induction n with
  | zero => simpa [word] using dub_dirty φ (1 : Perm S)
  | succ n ih =>
    rw [word_succ,word_succ]
    exact (h 0).mul (ih (fun i => h i.succ))

lemma Dub.payload_eq [Nonempty X] {r : Perm X} {q : Perm (S × W)}
    (h : Dub φ (payload r) q) : q = payload (φ r) := by
  apply Equiv.ext; rintro ⟨s,y⟩
  obtain ⟨t,g,e,f⟩ := h s
  change ∀ x, (s,r x) = (t,g x) at e
  obtain rfl : s = t := (Prod.mk.inj (e (Classical.arbitrary _))).1
  obtain rfl : r = g := Equiv.ext (fun x => (Prod.mk.inj (e x)).2)
  exact f y

variable (φ)

def Caption (ok : Perm X → Prop) (g : A → Perm (S × W)) :=
  (∀ a s y, (g a (s,y)).2 = y) ∨
  ∃ q : S → Perm X, (∀ s, ok (q s)) ∧ ∀ a, g a = ask (φ ∘ q)

lemma caption_gate {ok} {f : A → Perm (S × X)} (h : Gate ok f) :
    ∃ g, Caption φ ok g ∧ ∀ a, Dub φ (f a) (g a) := by
  rcases h with ⟨p,h⟩|⟨q,h,e⟩
  · have w (a) : ∃ r : Perm S, f a = dirty r :=
      (h a).elim (fun l => ⟨1,by rw [l,map_one]⟩) (fun l => ⟨p,l⟩)
    choose r e using w
    exact ⟨dirty ∘ r, Or.inl (fun _ _ _ => rfl), fun a => by rw [e]; exact dub_dirty φ _⟩
  exact ⟨fun _ => ask (φ ∘ q), Or.inr ⟨q,h,fun _ => rfl⟩,
    fun a => by rw [e]; exact dub_ask φ _⟩

/-- Lift a compilation via the payload action. -/
lemma captioned [Nonempty X] {ok n} {p : A → Perm X} (h : Compiles S ok n p) :
    ∃ g : Fin n → A → Perm (S × W), (∀ i, Caption φ ok (g i)) ∧
      ∀ a, word (fun i => g i a) = payload (φ (p a)) := by
  obtain ⟨f,h,e⟩ := h
  choose g h' d using fun i => caption_gate φ (h i)
  refine ⟨g,h',fun a => Dub.payload_eq ?_⟩
  dsimp only at e
  rw [← e a]
  exact dub_word fun i => d i a

end OAI.NumberTheory.RankCircuits.SceneDub
