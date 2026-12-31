module

public import OAI.NumberTheory.Langlands.LatticeModifications.PoleTurn

/-!
# Sector change in rotation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space

namespace Ground

variable (G : Ground) {u v : List (Step G.n G.E)}

lemma index_cast (e : u = v) (x : (marked G.p G.k G.σ u).Pt) :
    G.indexEnd (ptMap (marked.cast G.p G.k G.σ e) x) = G.indexEnd x := by
  subst v; simp [marked.cast]

private lemma cast_surj (e : u = v) :
    Function.Surjective (ptMap (marked.cast G.p G.k G.σ e)) := by
  subst v; intro x; exact ⟨x, by simp [marked.cast]⟩

lemma index_rotate (x : (marked G.p G.k G.σ (u++v)).Pt) :
    G.indexEnd (ptMap (marked.rotate G.p G.k G.σ u v) x) =
      G.indexEnd x + (v.map Step.charge).sum := by
  induction v generalizing u with
  | nil =>
      rw [marked.rotate_nil]
      exact (G.index_cast (List.append_nil u) x).trans (by simp)
  | cons a v ih =>
      obtain ⟨y,rfl⟩ := G.cast_surj (List.append_assoc u [a] v) x
      have z := congrArg (fun f => G.indexEnd (ptMap f y))
        (marked.rotate_append (u := u) (v := [a]) (w := v))
      simp only [ptMap_comp, index_cast, indexEnd_rotate, ih] at z
      refine z.symm.trans ?_
      refine (Eq.trans ?_ (congrArg (· + _) (G.index_cast (List.append_assoc u [a] v) y).symm))
      simp
      omega

end Ground
variable {R : Roster} {S : Shape R} {A : R.Alg} [PerfectRing A R.p]

lemma Badge.stemEnd_index (b : Badge S A) (i : R.I) {w} (ew : (S.profile i).word = w)
    (z : PrimeSpectrum A) : R.indexEnd (point (b.stemEnd i ew) z) = b.sector i z := by
  subst w; rfl

lemma Shape.Rotor.sector_turn [SageRotor R] {r : S.Rotor} {i : R.I} {u v}
    (h : (r.wheel i).Ahead u v) {b : Badge S A} {c : Badge r.dst A}
    (hc : r.Halo c b) (z : PrimeSpectrum A) :
    b.sector i z = c.sector i z + -(v.map Step.charge).sum := by
  have e := Shape.Rotor.pole_turn hc h 1
  rw [one_smul, one_smul] at e
  rw [← c.stemEnd_index i h.dst, ← e, ← ptMap_point,
    Ground.index_rotate, b.stemEnd_index, add_neg_cancel_right]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
