module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Panels

/-!
# Central matrix grids for scores
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt



open scoped Ac

open Filter Topology Supply PIT Matches Month _root_.CategoryTheory

variable {I : Type} {M : Machine I} {U : UFrame I} {v : Viewer M}

open DG Probe

variable {ι : Type} {d : ι → ℕ} {s : Set (ι → ℚ)}

structure Staff (U : UFrame I) (v : Viewer M) (d : ι → ℕ) (s : Set (ι → ℚ)) where
  tile : SubLine d s → Post M
  line (x y : SubLine d s) (m : Monom d x.level y.level) : Link v (tile x) (tile y)
  id x : ∀ᶠ i in U.f, line x x (.id d _) i = .id _ _ _
  comp x y z m n : ∀ᶠ i in U.f,
    line x z (Monom.comp m n) i = (line x y m i).seq (line y z n i)
  clear x y m : ∀ᶠ i in U.f, Banked (v.lamp i).eye.store ⊥ (line x y m i)

namespace Album
variable (a : Album U v) (w : Staff U v d s)

lemma tack (x y m) : a.Tack (w.line x y m) :=
  (w.clear x y m).mono fun _ h => slides disjoint_bot_right h

def Plays : Prop := ∀ x, a.Staked (w.tile x)

variable [GenerationAPI]

def score (h : a.Plays w) : Scores U a.Hearts (LampYear v) d s where
  test x := a.look (w.tile x)
  jump x y m := a.hit (w.line x y m)
  paid x := a.paid (h x)
  id x := by
    filter_upwards [w.id x,(h x).funded,a.tack w x x (.id d _)] with i e k t
    have c := slide_spec (t := a.t i) k k t
    have d : Clears (a.s i) (a.t i) k k (w.line x x (.id d _) i) (.id _) :=
      e.symm ▸ clears_id
    exact fun X => congrArg (fun g => g.app X) (c.unique d)
  comp x y z m n := by
    filter_upwards [w.comp x y z m n,(h x).funded,(h y).funded,(h z).funded,
      a.tack w x y m,a.tack w y z n,a.tack w x z (Monom.comp m n)] with i e p q r u b c
    have d := (slide_spec (t := a.t i) p q u).seq (slide_spec q r b)
    rw [← e] at d
    exact fun X => congrArg (fun g => g.app X) ((slide_spec p r c).unique d)

end Album
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt
