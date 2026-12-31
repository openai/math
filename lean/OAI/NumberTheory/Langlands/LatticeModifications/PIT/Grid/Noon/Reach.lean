module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon.Spray
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon.Net
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon.Blade
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterBasic
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Arrow
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MX

/-!
# Shifting into the grid and authorizing unary paths

Part of the grid construction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon

open Supply Filter
open scoped Ac Topology

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {e : Edict M D ι} {n : ℕ}

open Cube Box

section square

variable {i : I}

private lemma recolor {X : M.N i}
    (f : ∀ g, Car (M.R i) (M.bench i).A g X X)
    {g g'} (eq : g = g') :
    (f g).regrade eq = f g' := by
  subst g'
  rfl

variable {J : Type} [DecidableEq J] (a : Rack M i J) (j : M.Mask i)

private lemma walk_wl (w v : Finset J) (z : Atom (M.N i) Grade) :
    (a.walk j w v).wl z = (a.take j (v \ w) _).whiskL z.aux :=
  recolor (fun g => (a.take j (v \ w) g).whiskL z.aux) _

private lemma peg_square (X : M.N i)
    (f : ∀ g, Car (M.R i) (M.bench i).A g X X) {g g' h h' : Grade}
    (eg : Atom.mk g X = Atom.mk g' X)
    (eh : Atom.mk h X = Atom.mk h' X) :
    Ent.seq (x := ⟨g, X⟩) (f _) (peg M i eh) =
      Ent.seq (z := ⟨h', X⟩) (peg M i eg) (f _) := by
  obtain rfl : g = g' := congrArg Atom.g eg
  obtain rfl : h = h' := congrArg Atom.g eh
  exact (Ent.seq_id _).trans (Ent.id_seq _).symm

theorem walk_square {w v w' v' : Finset J} {z z' : Atom (M.N i) Grade}
    (eg : z.mul (a.pos w) = z'.mul (a.pos w'))
    (eh : z.mul (a.pos v) = z'.mul (a.pos v'))
    (aux : z.aux = z'.aux)
    (d : v \ w = v' \ w') :
    ((a.walk j w v).wl z).seq (peg M i eh) =
      (peg M i eg).seq ((a.walk j w' v').wl z') := by
  obtain ⟨_,X⟩ := z
  obtain ⟨_,Y⟩ := z'
  obtain rfl : X = Y := aux
  rw [walk_wl, walk_wl, d]
  exact peg_square _ (fun g => (a.take j (v' \ w') g).whiskL X) eg eh
end square

namespace Blade

variable (b : Blade e n) {t h u v : ℚ} {s r : Vtx (n+1)}

/-- Placement translates convoy indices into the target box. -/
def Reaches (f : Net e ((b.spray t h).board.obj s) (b.sheet u)) : Prop :=
  ∀ i hi x, Shifts n (b.g.k i) (sprout h s)
    (t := t) (s := u) x ((f.val i hi).f x)

lemma reaches (hh : 0 ≤ h) (hu : t + ∑ j, sprout h s j = u) :
    ∃ f : Net e ((b.spray t h).board.obj s) (b.sheet u), b.Reaches f := by
  let P (i) := (b.g.rack i).Sound ∧ ∀ x : idx n (b.g.k i) t,
    ∃ y : idx n (b.g.k i) u, Shifts _ _ (sprout h s) x y
  have large := b.lic.sound.and (b.lic.grows.eventually (moves (sprout_nn hh s) hu))
  choose y hy using fun i (hi : P i) => hi.2
  have inj (i hi) : Function.Injective (y i hi) := by
    intro x x' eq
    apply (hy i hi x).left_unique
    rw [eq]
    exact hy i hi x'
  exact ⟨⟨b.tag _ _ hu, P, large, fun i hi =>
    ⟨y i hi, inj i hi, fun x => b.fit t h hi.1 (hy i hi x)⟩⟩, hy⟩

lemma onto_bot {f : Net e ((b.spray t h).board.obj ⊥) (b.sheet t)}
    (hf : b.Reaches f) (i hi) : Function.Surjective (f.val i hi).f := by
  intro y
  refine ⟨y, ?_⟩
  have m := hf i hi y
  rw [sprout_bot] at m
  exact m.right_unique (.refl y)

variable {f : Net e ((b.spray t h).board.obj s) (b.sheet u)}
  {g : Net e ((b.spray t h).board.obj r) (b.sheet v)}

lemma natural (hf : b.Reaches f) (hg : b.Reaches g) (le : s ≤ r) :
    (((b.spray t h).board.map le).seq g.push).Same e.st.U
      (f.push.seq (b.g.path u v (sprout h r - sprout h s))) := by
  filter_upwards [f.large, g.large] with i fi gi
  intro j
  change (((b.spray t h).board.map le).val i j).seq (g.push.val i j) =
    (f.push.val i j).seq ((b.g.path u v _).val i j)
  rw [spray_map, f.push_val fi, g.push_val gi, Place.push, Place.push]
  refine Mat.ext fun x y => ?_
  have sh := shifts_diff le (hf i fi x) (hg i gi x)
  rw [Mat.rows_seq_at, Mat.rows_seq_at, path_at]
  by_cases hy : (g.val i gi).f (id x) = y
  · subst y
    rw [Mat.rows_same, ite_eq_left]
    swap
    · exact sh
    exact walk_square (b.g.rack i) j (z := b.start t i x)
      (z' := ⟨deg (b.g.anchor i), b.g.aux i⟩)
      (w := band h x s) (v := band h x r)
      (w' := keys n _ u ((f.val i fi).f x)) (v' := keys n _ v ((g.val i gi).f x))
      ((f.val i fi).fit x) ((g.val i gi).fit x) rfl
      (band_diff (hf i fi x) (hg i gi x))
  · rw [Mat.rows_ne _ _ hy, ite_eq_right, Ent.seq_zero, Ent.seq_zero]
    exact fun a => hy (sh.right_unique a)

end Blade

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon

open Supply Filter
open scoped Ac Topology

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {e : Edict M D ι} {n : ℕ}

open Cube

namespace Blade

variable (b : Blade e n) (a : e.Basic)
include a

private lemma go_sprout {t u h : ℚ} (s : Vtx (n+1)) (hh : 0 < h)
    (hu : t + ∑ j, sprout h s j = u) :
    e.program.Go false (b.sheet t) (b.sheet u) (b.g.path t u (sprout h s)) := by
  have cand := b.candidate t hh a
  have ht : t + ∑ j, sprout h (⊥ : Vtx (n+1)) j = t := by simp [sprout_bot]
  obtain ⟨f,hf⟩ := b.reaches hh.le ht
  obtain ⟨g,hg⟩ := b.reaches hh.le hu
  let X := (b.spray t h).board
  let le : ⊥ ≤ s := bot_le
  have step : e.program.Go false (X.obj ⊥) (X.obj s) (X.map le) :=
    .invited ⟨.convoy _ cand le, cand.legal le⟩
  refine ((f.pull_go a).seq (cand.ok _) (step.seq (cand.ok _) (g.push_go a))).congr ?_
  have nat := b.natural hf hg le
  rw [sprout_bot, sub_zero] at nat
  refine ((MX.Same.refl f.pull).seq nat).trans ?_
  rw [← MX.assoc]
  have q := (f.pull_push (b.onto_bot hf)).seq (.refl (b.g.path t u (sprout h s)))
  rwa [MX.id_seq] at q

lemma go {t u : ℚ} {v : Fin (n+1) → ℚ} (hv : ∀ j, 0 ≤ v j)
    (hu : t + ∑ j, v j = u) :
    e.program.Go false (b.sheet t) (b.sheet u) (b.g.path t u v) := by
  let P (v : Fin (n+1) → ℚ) := (∀ j, 0 ≤ v j) ∧
    ∀ (t u : ℚ), t + ∑ j, v j = u →
      e.program.Go false (b.sheet t) (b.sheet u) (b.g.path t u v)
  have base : P 0 := by
    refine ⟨fun _ => le_rfl, ?_⟩
    intro t u h
    obtain rfl : t = u := by simpa using h
    exact .congr (.id _) (b.path_zero t).symm
  have add (v w) (pv : P v) (pw : P w) : P (v + w) := by
    refine ⟨fun j => add_nonneg (pv.1 j) (pw.1 j), ?_⟩
    intro t u h
    simp only [Pi.add_apply, Finset.sum_add_distrib, ← add_assoc] at h
    exact .congr (.seq (b.ok _) (pv.2 t _ rfl) (pw.2 _ u h))
      (b.path_seq pv.1 pw.1 rfl h).symm
  let single (i : Fin (n+1)) : Vtx (n+1) := fun j => decide (i = j)
  have gen (i) : P (sprout (v i) (single i)) := by
    rcases (hv i).eq_or_lt with h|h
    · have zero : sprout (v i) (single i) = 0 := by ext; simp [sprout, ← h]
      rwa [zero]
    · exact ⟨sprout_nn h.le _, fun _ _ => b.go_sprout a _ h⟩
  have decomp : ∑ i, sprout (v i) (single i) = v := by
    ext
    simp [sprout, single, Finset.sum_apply]
  have val : P v := by
    rw [← decomp]
    exact Finset.sum_induction _ _ add base (fun i _ => gen i)
  exact val.2 t u hu

end Blade

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon
