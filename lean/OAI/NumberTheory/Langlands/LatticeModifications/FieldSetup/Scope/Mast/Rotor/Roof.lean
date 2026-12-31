module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Mast.Rotor.Extract

/-!
# Canopies on a rotor
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Mast.Rotor

open MGL Gale Tags.String

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {X : Sheet p} {P r : ℝ} {N : ℕ}
  {y : ℕ → S.QuakeShape} {v : Venue l y} {Z : Finset ℕ}
  {k : Z} {a : l.Mast} {z : S.Timbre p} {c : ℕ}
  {o : a.Rotor z (v.quake k) c} {solo : ∀ i : Z, i = k}
  {b : v.Pose Z} {u : a.U z}
  {rain : v.Pose Z → ℝ} {allowed : Set (v.Pose Z)}
  {w : Arrays S Z} {n n₀ : ℕ} {H ε C K : ℝ}

variable (o)

abbrev Root (a : l.Mast) (z : S.Timbre p) :=
  Canopy (q := a.cue z) (s := a.side) (fun d : a.Seat z => d.2)

structure Roof where
  panel (s : Bool) : Canopy (q := v.quake k) (s := s) (fun d : a.Seat z => o.ride s d.2)

namespace Roof

variable {o} (roof : o.Roof) (solo b)

abbrev camp : Camp v Z where
  D := a.Seat z
  pose := o.pose solo b
  canopy i s := by
    have e := solo i
    subst i
    exact roof.panel s

lemma canopy_k (s : Bool) :
    (roof.camp solo b).canopy k s = roof.panel s := rfl

abbrev wind : (roof.camp solo b).Wind where
  go := Seat.go
  comp := Seat.comp
  pose := o.shift_pose solo b

structure Works (root : Root a z) (B : ℕ) (P : ℝ) (N : ℕ) : Prop where
  good : (roof.camp solo b).Good P N
  accent {X : Sheet p} {r} (hr : r ∈ Set.Icc (0:ℝ) 1)
      {g : X.Pt → a.Seat z} {ξ}
      (label : ∀ s t, (g s).1 = (g t).1)
      (acc : root.Accent X 1 r N g ξ) :
    ∃ η, (roof.camp solo b).Accent X P (B*r) N g η

end Roof

variable {o}

lemma Pumps.roof {B} (hp : o.Pumps B r)
    (solo : ∀ i, i = k) (b : v.Pose Z)
    {root : Root a z} (ok : root.Good 1 0) (hP : B * max 1 r ≤ P) (hN : B ≤ N) :
    ∃ roof : o.Roof, roof.Works solo b root B P N := by
  choose panel good arc using fun s => hp s zero_le_one ok
  let roof : o.Roof := ⟨panel⟩
  refine ⟨roof,⟨?_,?_⟩⟩
  · intro i s
    have ei := solo i; subst i
    exact (good s).mono hP (by simpa using hN)
  · intro X r hr g ξ label acc
    choose η hη using fun s => arc s X hr acc
    refine ⟨fun z _ s => η s z, ⟨?_, fun _ _ => rfl, ?_⟩⟩
    · intro z z'
      funext i
      have ei := solo i; subst i
      exact label z z'
    · intro i s
      have ei := solo i; subst i
      exact (hη s).mono hP le_rfl le_rfl

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Mast.Rotor
