module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Basic

/-!
Lemmas used by the Circuit tactic.
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

namespace Checks
universe u v
variable {R : Type u} [GateSystem R] {A B C D E F : R}
section States
variable {X : R → Type v} [Wires X]

/-! ## Tracing structural gates on pure inputs -/

theorem ev_id (x : X A) : run idG x = x := run_id x

theorem ev_seq {g : A ⇝ B} {h : B ⇝ C} {x : X A} {y : X B} {z : X C}
    (i : run g x = y) (j : run h y = z) : run (g ⨟ h) x = z := by
  rw [run_seq, i, j]

theorem ev_par {g : A ⇝ C} {h : B ⇝ D} {x : X A} {y : X B} {z : X C} {w : X D}
    (i : run g x = z) (j : run h y = w) :
    run (g ⨷ h) (x ⊠ y) = z ⊠ w := by rw [run_par, i, j]

theorem ev_inv {g : A ⇝ B} {x : X A} {y : X B} (i : run g x = y) :
    run (invG g) y = x := by rw [← i, run_inv]

theorem ev_uninv {g : A ⇝ B} {x : X A} {y : X B} (i : run (invG g) y = x) :
    run g x = y := by rw [← i, run_inv']

theorem ev_compile {g : A ⇝ B} {x : X A} {y : X B}
    (h : B ⇝ C) (i : run g x = y) :
    run (g ⨟ h) x = run h y := by rw [run_seq, i]

/-! ## Extending from pure inputs -/

variable (T : Token X)

def Hard {A B} (f : X A → X B) :=
  ∀ ⦃C⦄ ⦃h : X C → X A⦄, T.ctx h → T.ctx (fun x => f (h x))

/-- A sample type sufficiently rich for testing on a register. -/
def Rich {S : Type v} (e : S → X A) :=
  ∀ ⦃B⦄ ⦃f g : X A → X B⦄, Hard T f → Hard T g →
    (∀ s, f (e s) = g (e s)) → ∀ x, f x = g x

theorem richLeaf (A) : Rich T (fun x : X A => x) :=
  fun _ _ _ _ _ h => h

theorem richVac : Rich T (fun _ : PUnit => vac) :=
  fun _ _ _ hf hg h => T.by_vac (hf (T.self _)) (hg (T.self _)) (h .unit)

theorem richPair {S L : Type v} {e : S → X A} {d : L → X B}
    (i : Rich T e) (j : Rich T d) :
    Rich T (fun x : S × L => e x.1 ⊠ d x.2) := by
  intro _ f g hf hg h
  apply T.by_pair (hf (T.self _)) (hg (T.self _))
  intro a b
  refine i (f := fun a => f (a ⊠ b)) (g := fun a => g (a ⊠ b))
    (fun _ _ r => hf (T.pack_left b r))
    (fun _ _ r => hg (T.pack_left b r)) ?_ a
  intro s
  exact j (f := fun b => f (e s ⊠ b)) (g := fun b => g (e s ⊠ b))
    (fun _ _ r => hf (T.pack_right (e s) r))
    (fun _ _ r => hg (T.pack_right (e s) r))
    (fun t => h (s,t)) b

theorem richRun {S : Type v} {e : S → X A} (g h : A ⇝ B) (i : Rich T e)
    (j : ∀ s, run g (e s) = run h (e s)) :
    ∀ x : X A, run g x = run h x :=
  i (fun _ _ r => T.run_ctx g r) (fun _ _ r => T.run_ctx h r) j

end States

/-! ## Sliding gates along the path -/

theorem seqcongr {g g' : A ⇝ B} {h h' : B ⇝ C}
    (i : g = g') (j : h = h') : g ⨟ h = g' ⨟ h' := i ▸ j ▸ rfl

theorem parcongr {g g' : A ⇝ B} {h h' : C ⇝ D}
    (i : g = g') (j : h = h') : g ⨷ h = g' ⨷ h' := i ▸ j ▸ rfl

theorem invcongr {g g' : A ⇝ B}
    (i : g = g') : invG g = invG g' := i ▸ rfl

variable [Coherent R] {G : R}

theorem slide (g : A ⇝ B) (f : C ⇝ D) :
    g ⨷ idG ⨟ idG ⨷ f = idG ⨷ f ⨟ g ⨷ idG := by
  simp [par_seq_par]

theorem eclipse (g : A ⇝ B) (f : C ⇝ D) (h : B ⇝ A) (ih : h = invG g) :
    (g ⨷ idG ⨟ idG ⨷ f) ⨟ h ⨷ idG = idG ⨷ f := by
  simp [par_seq_par, ih]

noncomputable abbrev hop : (A ◇ B ◇ C) ⇝ (B ◇ A ◇ C) :=
  invG assocG ⨟ swapG ⨷ idG ⨟ assocG

theorem cross (g : A ⇝ B) (h : C ⇝ D) (f : E ⇝ (C ◇ G)) (j : (B ◇ G) ⇝ F) :
    (g ⨷ idG ⨟ (idG ⨷ f ⨟ hop ⨟ idG ⨷ j)) ⨟ h ⨷ idG =
      ((((idG ⨷ f ⨟ hop) ⨟ h ⨷ idG) ⨟ hop) ⨟ g ⨷ idG) ⨟ (hop ⨟ idG ⨷ j) := by
  apply cancel_seq_left (idG ⨷ invG f)
  apply Coherent.ext
  intro X _ t
  refine richRun t _ _ (richPair t (richLeaf t A)
    (richPair t (richLeaf t C) (richLeaf t G))) ?_
  intro
  simp [run_seq, hop]

theorem sewseq (k : D ⇝ (A ◇ E)) (g : A ⇝ B) (h : B ⇝ C)
    (j : D ⇝ (B ◇ E)) (z : D ⇝ (C ◇ E))
    (p : k ⨟ g ⨷ idG = j)
    (q : j ⨟ h ⨷ idG = z) :
    k ⨟ (g ⨟ h) ⨷ idG = z := by
  rw [← q, ← p, seq_assoc, par_seq_par, id_seq]

theorem sewpar (k : E ⇝ ((A ◇ C) ◇ F)) (g : A ⇝ B) (h : C ⇝ D)
    (p0 : E ⇝ (A ◇ C ◇ F)) (p1 : E ⇝ (B ◇ C ◇ F))
    (p2 : E ⇝ (C ◇ B ◇ F)) (p3 : E ⇝ (D ◇ B ◇ F))
    (z : E ⇝ ((B ◇ D) ◇ F))
    (a : k ⨟ assocG = p0)
    (b : p0 ⨟ g ⨷ idG = p1)
    (c : p1 ⨟ hop = p2)
    (d : p2 ⨟ h ⨷ idG = p3)
    (e : p3 ⨟ (invG assocG ⨟ swapG ⨷ idG) = z) :
    k ⨟ (g ⨷ h) ⨷ idG = z := by
  rw [← e, ← d, ← c, ← b, ← a]
  simp only [seq_assoc]
  apply seqcongr rfl
  apply Coherent.ext
  intro X _ t
  refine richRun t _ _ (richPair t
    (richPair t (richLeaf t A) (richLeaf t C))
    (richLeaf t F)) ?_
  intro
  simp [run_seq]

theorem sewn (g : A ⇝ B)
    (p : A ⇝ (B ◇ unitR)) (z : A ⇝ B)
    (a : invG rightG ⨟ g ⨷ idG = p)
    (b : p ⨟ rightG = z) : g = z := by
  rw [← b, ← a]
  exact Coherent.ext fun _ _ _ _ => by simp [run_seq]

/- Compare path P(g,a) and Q(g,b) recursively, returning phase u on input.
Given desired permutation d on output, bridge c: a;d = (id⊗v);b.
Then recurse asking output permutation id⊗v.
Construct c via finding v from trace of a;d;b^-1 and permEquality witness.
(Snoc path brackets ((P ⨟ atom) ⨟ perm).) -/
variable {H I : R}

theorem compare (p : E ⇝ (A ◇ C)) (q : F ⇝ (A ◇ D))
    (g : A ⇝ B)
    (a : (B ◇ C) ⇝ G) (b : (B ◇ D) ⇝ H)
    (u : E ⇝ F) (v : C ⇝ D) (d : G ⇝ H)
    (c : a ⨟ d = idG ⨷ v ⨟ b) (r : p ⨟ idG ⨷ v = u ⨟ q) :
    ((p ⨟ g ⨷ idG) ⨟ a) ⨟ d = u ⨟ ((q ⨟ g ⨷ idG) ⨟ b) := by
  rw [seq_assoc, seq_assoc, c, ← seq_assoc (g ⨷ idG), slide]
  rw [seq_assoc, ← seq_assoc p, r]
  simp only [seq_assoc]

theorem cancelStep (p : E ⇝ (A ◇ C))
    (g : A ⇝ B)
    (mid : (B ◇ C) ⇝ (B ◇ D))
    (h : B ⇝ A) (out : (A ◇ D) ⇝ F)
    (f : C ⇝ D)
    (q : E ⇝ F)
    (ih : h = invG g)
    (im : mid = idG ⨷ f)
    (iq : p ⨟ (idG ⨷ f ⨟ out) = q) :
    ((((p ⨟ g ⨷ idG) ⨟ mid) ⨟ h ⨷ idG) ⨟ out) = q := by
  rw [im, seq_assoc p, seq_assoc p, eclipse _ _ _ ih, seq_assoc p, iq]

theorem swapStep (p : H ⇝ (A ◇ E))
    (g : A ⇝ B)
    (mid : (B ◇ E) ⇝ (C ◇ F))
    (h : C ⇝ D) (out : (D ◇ F) ⇝ I)
    (f : E ⇝ (C ◇ G)) (j : (B ◇ G) ⇝ F)
    (q : H ⇝ (C ◇ A ◇ G))
    (im : mid = idG ⨷ f ⨟ hop ⨟ idG ⨷ j)
    (iq : p ⨟ (idG ⨷ f ⨟ hop) = q) :
    ((((p ⨟ g ⨷ idG) ⨟ mid) ⨟ h ⨷ idG) ⨟ out) =
    ((((q ⨟ h ⨷ idG) ⨟ hop) ⨟ g ⨷ idG) ⨟ (hop ⨟ idG ⨷ j ⨟ out)) := by
  rw [im, seq_assoc p, seq_assoc p, cross g h f j, ← iq]
  simp only [seq_assoc]

theorem abraid (g : A ⇝ C) (h : B ⇝ C) (u : A ⇝ B)
    (i : g ⨟ idG = u ⨟ h) : g = u ⨟ h := by rw [← i, seq_id]

theorem finished_gate (g h : A ⇝ B) (u : A ⇝ A)
    (i : g = u ⨟ h) (j : u = idG) : g = h := by rw [i, j, id_seq]

omit [Coherent R] in
theorem finished_state {X : R → Type v} [Wires X]
    (g : A ⇝ C) (h : B ⇝ C) (u : A ⇝ B)
    (x : X A) (y : X B) (z w : X C)
    (p : run g x = z) (q : run h y = w)
    (i : g = u ⨟ h) (j : run u x = y) : z = w := by
  rw [← p, ← q, i, run_seq, j]

omit [Coherent R] in
theorem ev_via {X : R → Type v} [Wires X] (g h : A ⇝ B) (x : X A) (y : X B)
    (i : g = h) (j : run h x = y) : run g x = y := by rw [i, j]

end Checks

end OAI.NumberTheory.Transcendence.Schanuel.Circuit
