module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.String.Mood

/-!
# A refined mood at dormant orbits
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


variable {n p : ℕ} {E : Type}

namespace Coset

variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R]

def pier (x : Coset n E A R) (e : E) : Coset n Unit A R :=
  lift (fun g => mk A (fun _ => g e))
    (fun g a => mk_mul_map (fun _ : Unit => g e) (fun _ => a e)) x

lemma pier_mk (g : Gauge n E R) (e) :
    (mk A g).pier e = mk A (fun _ => g e) := rfl

lemma pier_smul (g : Gauge n E R) (x : Coset n E A R) (e) :
    (g • x).pier e = (fun _ : Unit => g e) • (x.pier e) := by
  cases x; rfl

end Coset

def Profile.Dormant (P : Profile n E) (σ : Equiv.Perm E) (e : E) : Prop :=
  ∀ t ∈ P.word, ∀ k : ℤ, (σ ^ k) e ≠ t.factor

namespace Tags.String

open Classical

variable {P : Profile n E} [Fact p.Prime]
  {K : Type} [NormedField K] [IsUltrametricDist K] [CharP K p] [PerfectRing K p]
  {D D' : Tags P (WittVector p (unitBall K)) (Witt.Frame p K)}

def spirit (x : D.String) :=
  (x.mood, fun e => if P.Dormant D.perm e then some ((x.lat (Fin.last _)).red.pier e) else none)

lemma Synch.spirit {x : D.String} {y : D'.String} {t}
    (h : Synch t x y) (hp : D.perm = D'.perm) (ht : 0 < t) :
    x.spirit = y.spirit := by
  unfold String.spirit
  rw [hp,h.mood ht,(h.lat _).red ht]

end Tags.String

end OAI.NumberTheory.Langlands.LatticeModifications
