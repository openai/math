module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Mirror
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Hitch.Draw
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Punctual

/-!
# Echoing a Rank plaque on the final frame
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Travel Emission _root_.CategoryTheory Filter Lab
open scoped Ac

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y y' : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {S : Script} {q : Film l K S}
variable {s : ℕ → ℕ} {c F : Face} {T : J → Terrain l y} {T' : J → Terrain l y'} {W : J → ℝ}
  {d : q.Dials} {γ : TempoBand (stage V)}


variable [Serre.Available.{0}] {D : Depot K}
  {R : Script} {x : Year K R} {e : (show Years K (R.theme I) from fun _ => x).Buttons}
  {β : TempoBand U} {A A' : (R.theme I).Patch}
  {b : U.Branch (stage V)} {k : Hitch Unit x q.year} {r r' : Face → ℝ}
  {i : (R.theme I).Pad U}

/-- Rank patch repeated to the Stage; unary pose. -/
structure Wake (q : Film l K S) (k : Hitch Unit x q.year) (b : U.Branch (stage V))
    (γ : TempoBand (stage V)) (e : (show Years K (R.theme I) from fun _ => x).Buttons)
    (s : ℕ → ℕ) (F : Face) (A : (R.theme I).Patch) (T : J → Terrain l y) : Prop where
  rise : (show Years K (R.theme _) from fun _ => x).Sunrise γ
    (e.pull b.base) s (A.pull b.base) F
  passage {u} : γ.Over u F →
    (k.cable (.id (stage V)) (fun _ => ())).Passage (.id _) u (A.pull b.base) (q.finalPatch T)

/-- Every solution of the repeated right patch solves the left one. -/
def RepeatsTo (F : Face) (b : U.Branch (stage V)) (A' A : (R.theme I).Patch) :=
  ∀ ⦃u : Deck (stage V)⦄ ⦃m⦄, u.Under F →
    (A'.pull b.base).OK u m → (A.pull b.base).OK u m

variable (h : q.Finale β γ e d s A F T W (k.shift b (fun _ => ()) (W ∘ Sigma.fst)) r)
include h

lemma Finale.repeats (hi : A.Fits β F F i) :
    (A.pull b.base).Fits γ F F (i.roll b (i.data.pull b.base)) := by
  refine Theme.Patch.fits hi.pal (h.rolls hi.in_time) ?_
  exact (Theme.Patch.ok_reindex b.reindex
    (Deck.sync_singleton ⟨(β.valid hi.in_time).sync_roll b, rfl, rfl⟩)).mp hi.works

variable [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw]

theorem Finale.echo
    (h' : q.Finale β γ e d s A' F T' W (k.shift b (fun _ => ()) (W ∘ Sigma.fst)) r')
    (l : D.Law) (ne : F.Nonempty)
    (hi : A.Fits β F F i) (hi' : A'.Fits β F F i)
    (proper : k.Proper)
    (left : q.Wake k b γ e s F A T)
    (right : q.Wake k b γ e s F A' T')
    (repeatable : RepeatsTo F b A' A)
    {ρ : ℝ}
    (fare : (q.finalPatch T).Fare (q.finalPatch T') (stage V) F ρ)
    (fees : ∀ᶠ j in V.f, (q.patch fun _ => T j).Fare (q.patch fun _ => T' j) frame F ρ) :
    q.Mirrors D F F T T' W (k.shift b (fun _ => ()) (W ∘ Sigma.fst)) i (fun _ => ρ) := by
  have yard : Yard (fun _ => x) _ γ (e.pull b.base) (d.finalButtons W) s (A'.pull b.base)
      (q.finalPatch T) (q.finalPatch T') F F
      (k.strip id (q.finalPatch T)) (k.strip id (q.finalPatch T')) ρ := by
    refine ⟨⟨⟨right.rise,ne,by rfl⟩,⟨h.active.sunrise,ne,by rfl⟩,?_,?_⟩,
      ⟨⟨right.rise,ne,by rfl⟩,⟨h'.active.sunrise,ne,by rfl⟩,?_,?_⟩,?_,fare⟩
    · intro _ _ over ok
      exact proper.ok over.valid.sync_id (left.passage over)
        (repeatable over.toUnder ok)
    · exact fun v => k.agree_strip tendsto_id v.sync_id
    · exact fun over => proper.ok over.valid.sync_id (right.passage over)
    · exact fun v => k.agree_strip tendsto_id v.sync_id
    · exact fun _ _ => .of_forall fun _ _ _ => rfl
  have s := hi.works.sound ((Years.Ground.over ⟨h.sunrise,ne,le_rfl⟩ hi).valid)
  exact h.mirrors h' l ne hi hi' yard (fun _ => rfl) (h'.repeats hi')
    (proper.links (B := q.finalPatch T) s _) (proper.links (B := q.finalPatch T') s _)
    ⟨ρ,fare.pos,tendsto_const_nhds⟩ fees

end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
