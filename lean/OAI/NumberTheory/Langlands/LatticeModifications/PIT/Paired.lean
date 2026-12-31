module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Frame
public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.LensGrade

/-!
# Comparing grids across a lens

Two frames (an old year and years of a fiber) match if they are presented
by paired input data. The left presentation is exact; the right presentations
need only be exact eventually — with a **single** exceptional set despite the
infinite grid tests.

The predicate's consequence (the matrices on *all* lines then match) follows
separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
variable {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
variable {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
variable {L : Lens e U e'}
variable {R : Graded B.N Grade} {R' : ∀ i, Graded (B' i).N Grade}

variable (C : L.Grade R R')

namespace Rack

structure Paired (J : Type) where
  ped : B.N
  ped' : ∀ i, (B' i).N
  pedCross : L.Cross ped ped'
  word : J → Tokens
  grab (w : Finset J) : Car R B.A (deg (w.biUnion word)) ped ped
  grab' (i : I) (w : Finset J) : Car (R' i) (B' i).A (deg (w.biUnion word)) (ped' i) (ped' i)
  grabRel (w : Finset J) : C.CarRel pedCross pedCross (grab w) (fun i => grab' i w)

variable {C} {J : Type} (p : Paired C J)

@[instance_reducible] def Paired.left : Frame R J := ⟨p.ped, p.word, p.grab⟩

@[instance_reducible] def Paired.right (i : I) : Frame (R' i) J :=
  ⟨p.ped' i, p.word, p.grab' i⟩

variable (C)

def Matched (F : Frame R J) (F' : ∀ i, Frame (R' i) J) : Prop :=
  ∃ p : Paired C J, F = p.left ∧ ∀ᶠ i in U.f, F' i = p.right i

end Rack

namespace Grid

structure Paired (n : ℕ) where
  k : ℕ
  rack : Rack.Paired C (Keys (n+1) k)
  anchor : Tokens
  aux : B.N
  aux' : ∀ i, (B' i).N
  auxCross : L.Cross aux aux'

variable {C} {n : ℕ} (p : Paired C n)

@[instance_reducible] def Paired.left : Frame R n :=
  ⟨p.k, p.rack.left, p.anchor, p.aux⟩

@[instance_reducible] def Paired.right (i : I) : Frame (R' i) n :=
  ⟨p.k, p.rack.right i, p.anchor, p.aux' i⟩

variable (C)

def Matched (F : Frame R n) (F' : ∀ i, Frame (R' i) n) : Prop :=
  ∃ p : Paired C n, F = p.left ∧ ∀ᶠ i in U.f, F' i = p.right i

variable {C}

theorem Matched.of_rack {F : Frame R n} {F' : ∀ i, Frame (R' i) n}
    (r : ∀ i, Rack.Frame (R' i) (Keys (n+1) F.k)) (X : ∀ i, (B' i).N)
    (x : L.Cross F.aux X)
    (hr : Rack.Matched C F.rack r)
    (h : ∀ᶠ i in U.f, F' i = ⟨F.k, r i, F.anchor, X i⟩) : Matched C F F' := by
  obtain ⟨p, hL, hR⟩ := hr
  refine ⟨⟨F.k, p, F.anchor, F.aux, X, x⟩, ?_, ?_⟩
  · exact congrArg (fun r => Frame.mk F.k r F.anchor F.aux) hL
  · filter_upwards [h, hR] with i hi hi'
    rw [hi, hi']
    rfl

end Grid

namespace Atlas

variable {σ : Type} {d : σ → ℕ}

structure Paired (d : σ → ℕ) where
  origin : L.Pkt Grade
  axis (a : σ) : Grid.Paired C (d a)

variable {C} (p : Paired C d)

@[instance_reducible] def Paired.left : Frame R d :=
  ⟨p.origin.left, fun a => (p.axis a).left⟩

@[instance_reducible] def Paired.right (i : I) : Frame (R' i) d :=
  ⟨p.origin.right i, fun a => (p.axis a).right i⟩

variable (C)

def Matched (F : Frame R d) (F' : ∀ i, Frame (R' i) d) : Prop :=
  ∃ p : Paired C d, F = p.left ∧ ∀ᶠ i in U.f, F' i = p.right i

variable {C}

theorem Matched.of_axis [Finite σ] {F : Frame R d} {F' : ∀ i, Frame (R' i) d}
    (ho : ∃ q : L.Pkt Grade, F.origin = q.left ∧ ∀ᶠ i in U.f, (F' i).origin = q.right i)
    (ha : ∀ a, Grid.Matched C (F.axis a) (fun i => (F' i).axis a)) : Matched C F F' := by
  obtain ⟨q, hL, hR⟩ := ho
  choose p h1 h2 using ha
  refine ⟨⟨q, p⟩, Frame.ext hL (funext h1), ?_⟩
  filter_upwards [hR, eventually_all.mpr h2] with i hi hi'
  exact Frame.ext hi (funext hi')

end Atlas
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
