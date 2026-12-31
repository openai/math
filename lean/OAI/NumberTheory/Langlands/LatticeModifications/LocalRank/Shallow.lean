module

public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Bouquet
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Same
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert

/-!
# The active reading in isolation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank

open FieldSetup Scope
variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

variable {q : l.Quake} {s : Bool}

def solo (x : q.Site s) : (q.solo s).Site s :=
  ⟨x.string,x.label⟩

lemma solo_traj (x : q.Site s) :
    (solo x).traj = x.traj := by
  funext d b
  cases b <;> rfl

lemma solo_songs (x : q.Site s) :
    (solo x).songs = x.songs := by
  funext t m j r
  unfold Quake.Site.songs
  rw [solo_traj]

def together (x : q.Pair) (s : Bool) : (q.solo s).Pair where
  string _ := x.string s
  label := x.label
  compat := (Quake.ordinary_compat (q := q.solo s) rfl).mpr (by
    constructor
    · intro i j h; have : i = j := Fin.ext h
      cases this
      rfl
    · intro; rfl)

def crop (w : q.Loupe (fun _ => s)) : (q.solo s).Loupe (fun _ => s) where
  center := together w.center s
  frame := w.frame
  pre := w.pre
  post := w.post

lemma together_surjective (qc : q.Complete) (s : Bool) :
    Function.Surjective (fun x : q.Pair => together x s) := by
  intro y
  obtain ⟨x,hx⟩ := (qc s).2 ⟨y.string s,y.label⟩
  exact ⟨x,(Quake.ordinary_complete (q := q.solo s) rfl s).1 (congrArg solo hx)⟩

private lemma initial (s₁ s₂ : Bool) (x : q.Pair) :
    (x.string s₁).lat 0 = (x.string s₂).lat 0 := by
  have e := x.compat.2 0 0 (by simp)
  cases s₁ <;> cases s₂ <;> simp [e]

lemma shell_of_together {x : q.Pair} {w : q.Loupe (fun _ => s)} {z : S.clock.Osc → ℝ}
    (h : together x s ∈ (crop w).shell z) : x ∈ w.shell z := by
  refine ⟨fun he s' => ?_, h.2⟩
  rw [initial s' s w.center, initial s' s x]
  exact h.1 he s

end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
