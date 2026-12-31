module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drift.Placed
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Fleck
public import OAI.NumberTheory.Langlands.LatticeModifications.PointDawn
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.LatticeModificationsWindow

/-! # The native assay region of a Tray -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Drift.Tray

open FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
  {I : Type} {U : UFrame I} {y : ℕ → S.QuakeShape}

/-- After window change (trivial arch), spot belongs to the tray, time `d`
at native speed `w`. -/
def Freeze {q : l.Quake} {h : Neutral l.perm (q.profile false).word}
    (T : Tray l (yaw q false h)) (w : S.clock.Panel → ℝ)
    (d : ℝ) (x : q.Pair) : Prop :=
  ∃ j, ∃ g : l.Window, g.1 = 1 ∧
    (x.window g).label ∈ (T.foot j).trace ∧
    Tags.String.LinkBox (d • (q.arr false).boxSpeed p w)
      ((x.window g).string false) (radio (T.root j))

def snow (r : Station I l y) {A : Badges} (z : A.slots)
    {h : Neutral l.perm ((y z).profile false).word}
    (T : Tray l ((y z).one false h)) (w : S.clock.Panel → ℝ) (d : ℝ) :
    Set (Σ i, r.poses A i) :=
  {x | x.2.Inside r.x (r.micro x.1) A ∧
    T.Freeze (q := (r.v x.1).quake z) (h := h) w d (x.2.pair z)}

end OAI.NumberTheory.Langlands.LatticeModifications.Drift.Tray


namespace OAI.NumberTheory.Langlands.LatticeModifications.Fleck

open FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
  {I : Type} {U : UFrame I} {y : ℕ → S.QuakeShape}
  {v : I → Venue l y} {z : ℕ}

open Filter

structure Focus (f : Fleck v z) (U : UFrame I) (x : l.RootDay (y z)) (d : ℝ) : Prop where
  pos : 0 < d
  tags : ∀ᶠ i in U.f, TagSynch d ((v i).tag z) (fun _ => Tag.residual _ _)
  center : ∀ᶠ i in U.f, ∃ t ∈ f.center i, Tags.String.Synch d t x

lemma Focus.down {f : Fleck v z} {x d} (acc : f.Focus U x d)
    {d'} (pos : 0 < d') (le : d' ≤ d) : f.Focus U x d' where
  pos := pos
  tags := acc.tags.mono fun _ h => h.mono le
  center := acc.center.mono fun _ h => let ⟨t,ht,k⟩ := h; ⟨t,ht,k.mono le⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fleck
