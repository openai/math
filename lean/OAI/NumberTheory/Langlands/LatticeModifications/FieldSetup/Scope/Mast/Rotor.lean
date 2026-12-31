module

public import OAI.NumberTheory.Langlands.LatticeModifications.Updraft
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Marina

/-!
# Re-indexing single-slot poses
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Mast

open MGL Gale Tags.String

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {X : Sheet p} {P r : ℝ} {N : ℕ}
  {y : ℕ → S.QuakeShape} {v : Venue l y} {Z : Finset ℕ}
  {k : Z} {a : l.Mast} {z : S.Timbre p} {c : ℕ}

structure Rotor (a : l.Mast) (z : S.Timbre p) (q : l.Quake) (c : ℕ) where
  ride (s : Bool) : a.String z ≃ q.String s
  compat (x) : q.Compat (ride false x) (ride true x)
  all (b : q.Pair) : ∃ x, ∀ s, ride s x = b.string s
  shift (x s j) : ride s ((a.cue z).shift j x) = q.shift j (ride s x)
  bound (x s) (n : ℕ) : x.Bounded n → (ride s x).Bounded (n+c : ℕ)
  back (x s) (n : ℕ) : (ride s x).Bounded n → x.Bounded (n+c : ℕ)

abbrev Seat (a : l.Mast) (z : S.Timbre p) :=
  AutoSpace S.n F × a.String z

def Seat.go (d : a.Seat z) (j : l.J) : a.Seat z :=
  letI := l.action
  (MulOpposite.op j⁻¹ • d.1, (a.cue z).shift j d.2)

lemma Seat.comp (d : a.Seat z) (j k : l.J) :
    (d.go k).go j = d.go (j*k) := by
  let := l.action
  simp [go, mul_smul, Quake.shift_mul]

namespace Rotor

variable (o : a.Rotor z (v.quake k) c) (solo : ∀ i : Z, i = k)
  (b : v.Pose Z)

def pose (d : a.Seat z) : v.Pose Z where
  pair i := (solo i).symm ▸
    (⟨fun s => o.ride s d.2,d.1,o.compat _⟩ : (v.quake k).Pair)
  offset := b.offset

lemma string (d : a.Seat z) (s) :
    ((o.pose solo b d).pair k).string s = o.ride s d.2 :=
  rfl

lemma label (d : a.Seat z) :
    ((o.pose solo b d).pair k).label = d.1 := rfl

lemma shift_pose (d : a.Seat z) (j) :
    o.pose solo b (d.go j) = (o.pose solo b d).remark (fun _ => j) := by
  refine Venue.Pose.ext (funext fun i => ?_) rfl
  obtain rfl := solo i
  exact Quake.Pair.ext (funext fun _ => o.shift d.2 _ j) rfl

lemma tier {d : a.Seat z} {n} (hd : d.1 ∈ S.levels n) (hx : d.2.Bounded n) :
    (o.pose solo b d).Tier (n+c) := by
  intro i
  obtain rfl := solo i
  exact ⟨S.levels.subset (Nat.le_add_right ..) hd, fun s => o.bound _ s n hx⟩

lemma exists_pose {b' : v.Pose Z} {n}
    (off : b'.offset = b.offset) (t : b'.Tier n) :
    ∃ d ∈ S.levels (n+c), ∃ x : a.String z, x.Bounded (n+c : ℕ) ∧
      o.pose solo b (d,x) = b' := by
  obtain ⟨x,hx⟩ := o.all (b'.pair k)
  refine ⟨_,S.levels.subset (Nat.le_add_right ..) (t k).label, x, o.back _ false _ ?_,
    Venue.Pose.ext (funext fun i => ?_) off.symm⟩
  · rw [hx]
    exact (t k).bound _
  · obtain rfl := solo i
    exact Quake.Pair.ext (funext hx) rfl

end Rotor

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Mast
