module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Shot
public import OAI.NumberTheory.Langlands.EN.Adapted

/-!
# Captured samples and lift tickets

Combine shot simulation and adapted action to obtain tickets
for every good family of states depending only on shot samples (a.e.).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open ArithmeticGeometry.Langlands.Adic Rack Filter EN

namespace Shot

variable {p : ℕ} [Fact p.Prime] {d : Drift p} {q : d.Trial}
  (s : Shot q)

/-- Choose full samples representing the finite samples of the shot. -/
def sample : s.toSplit.Ω → q.Ω :=
  Sum.elim Sum.inl (Sum.elim (fun i => .inr (.inl (s.x i))) (fun _ => .inr (.inr q.c)))

/-- Captured modulo null sets. Adequate if outer constant
and the terminal partition captured. -/
def Captured {X : Type*} (y : q.Ω → X) : Prop :=
  ∀ᶠ i in q.J.source.ae, y (s.sample (s.cut i)) = y i

lemma captured {X : Type*} {y : q.Ω → X} (z : X)
    (ht : s.Has (fun x => y (.inr (.inl x))))
    (ho : ∀ i, y (.inr (.inr i)) = z) :
    s.Captured y :=
  s.ae_cut (P := fun i t => y (s.sample t) = y i) ht fun i => (ho _).trans (ho i).symm

variable {C : Ac.{0}} [Tensor C] [Rows C] {K : LabelKit} {S : LMS C} {G : Geo K}
  {F : SGFun K.groupoid (Row.core C)} (L : LiftGeo G S F)

lemma raw {j : JAction G q.J.h}
    (ha : L.Adapted q.J j) (hp : j.Patch q.J) :
    ∃ g, Joint s.toSplit.J S g ∧
      ∀ {A} (y : q.Ω → State G A), j.good y → s.Captured y →
        (fun i => L.map (y (s.sample i))) ∈ g _ := by
  obtain ⟨g, hg, hl⟩ := ha
  refine ⟨s.gens g, s.joint hg, ?_⟩
  intro A y hj hy
  apply hl (x := fun i => y (s.sample (s.cut i)))
  exact hp.mem hj ((HasBound.of_finite (fun i => y (s.sample i))).comp s.cut)
    rfl (Eventually.mono hy fun i h => h.symm)

end Shot
end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
