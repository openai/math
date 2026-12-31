module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion.Fades

/-! # Forcing with the Ore condition -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion.Ore
open AG

variable {R : Roster} {S : Shape R} {σ : Type} {B : Battalion S σ}
  [B.Rich] {i j k : B.I} (o : B.Ore)

include o

lemma merge (f : B.Move i j) (g : B.Move i k) :
    ∃ l, ∃ s : B.Move j l, ∃ t : B.Move k l, s.comp f = t.comp g :=
  let ⟨l,s,a,t,b,h⟩ := o f.mem g.mem
  ⟨l,⟨s,a⟩,⟨t,b⟩,Move.ext h⟩

lemma later {p : ∀ k, B.Move i k → Prop} (f : B.Move i j)
    (h : Later j (fun _ g => p _ (g.comp f))) : Later i p := by
  intro k g
  obtain ⟨l,s,t,e⟩ := o.merge f g
  obtain ⟨n,a,b⟩ := h s
  refine ⟨n,a.comp t,fun _ r => ?_⟩
  rw [Move.assoc t,← e]
  exact b r

lemma after {p : ∀ k, B.Move i k → Prop} (f : B.Move i j)
    (h : ∀ k (g : B.Move j k), p k (g.comp f)) : Later i p :=
  o.later f (.always h)

lemma fades [Finite σ] (f : B.Move i j) {s x}
    (h : Fades j (f.region s) (f.poly x)) : Fades i s x := by
  refine .later (o.after f (fun _ g => ?_))
  rw [Move.comp_region,Move.comp_poly]
  exact h.move g

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion.Ore
