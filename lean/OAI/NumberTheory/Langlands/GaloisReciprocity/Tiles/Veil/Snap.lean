module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil.Shadow
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil.Dither

/-! Snap to a fiberwise exact sensor nearby by choosing one good anchor per suffix orbit. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil

open ArithmeticGeometry.Langlands.Pack Real
open scoped Fin.CommRing

private lemma anchors {A B : Alphabet} (p : Port A B) (s : Set B) :
    ∃ m : B → B, (∀ x y, p.Orbit x y → m x = m y) ∧
      ∀ x ∉ s, m x ∉ s ∧ p.Orbit x (m x) := by
  classical
  let P (f : A → B) (x : B) := x ∉ s ∧ f = p.put x
  let pick (f : A → B) := if h : ∃ x, P f x then h.choose else Classical.ofNonempty
  refine ⟨fun x => pick (p.put x), fun _ _ h => congrArg pick (p.orbit_iff_put.mp h), ?_⟩
  intro x hx
  rw [Port.orbit_iff_put]
  have H : ∃ y, P (p.put x) y := ⟨x,hx,rfl⟩
  dsimp [pick]
  rw [dite_eq_left H]
  exact H.choose_spec

variable {K : Type} [NormedField K] {a : Pad K} [NeZero a.radix] {Core : Alphabet}
    {v : Port (Word a) Core} {f : Phase a Core}
    {base : PhaseBase K} {s : K} {t : Fin a.digits → K}

private lemma exactify (ha : a.Valid) (forw : Forwards v f base s t) {k : ℕ}
    (z : a.Word → a.Row)
    (h : ∀ x y : a.Word, a.same k x y →
      ∀ j, dist (base (t j * (s * (a.shift x - a.shift y))))
        (cell (z x j) - cell (z y j)) ≤ a.tol) :
    ∃ g : Phase a Core, Near f g ∧ ∀ x y,
      ((tail a k).trans (all v)).Orbit x y →
      (send g).get x - z ((all v).get x) = (send g).get y - z ((all v).get y) := by
  obtain ⟨bad,hbad,F⟩ := forw
  obtain ⟨m,constant,M⟩ := anchors ((tail a k).trans v) bad
  let g : Phase a Core := fun x j =>
    (f (m x) j - cell (z (v.get (m x)) j)) + cell (z (v.get x) j)
  refine ⟨g,⟨bad,hbad,?_⟩,?_⟩
  · intro x hx j
    obtain ⟨hm,rel⟩ := M x hx
    rw [Port.orbit_trans, tail_orbit] at rel
    have eqn : g x j = f (m x) j + (cell (z (v.get x) j) - cell (z (v.get (m x)) j)) := by
      dsimp [g]; abel
    rw [eqn, add_comm, ← dist_sub_right _ _ (f (m x) j), add_sub_cancel_right, two_mul]
    refine (dist_triangle ..).trans (add_le_add (F x hx _ hm rel.1 j) ((h _ _ rel.2 j).trans ?_))
    rw [Pad.tol, exp_le_exp]
    linarith [g_pos ha, ha.margin]
  · intro x y rel
    rw [all, ← Port.trans_assoc, Port.orbit_trans, Port.orbit_left] at rel
    have eqn : m x.1 = m y.1 := constant _ _ rel.2
    funext j
    change x.2.2 j + digit a (g x.1 j) x.2.1 - z (v.get x.1) j =
      y.2.2 j + digit a (g y.1 j) y.2.1 - z (v.get y.1) j
    simp only [g, digit_add, ← add_assoc, add_sub_cancel_right, eqn, rel.1]

lemma snap_stops (ha : a.Valid) (forw : Forwards v f base s t) {k : ℕ}
    (h : a.stops base s t k) :
    ∃ g : Phase a Core, Near f g ∧ ∀ x y,
      ((tail a k).trans (all v)).Orbit x y → (send g).get x = (send g).get y := by
  obtain ⟨g,hg,G⟩ := exactify ha forw (k := k) (fun _ => 0) (by simpa [Pad.stops] using h)
  exact ⟨g,hg,fun _ _ e => sub_left_inj.mp (G _ _ e)⟩

lemma snap_reads (ha : a.Valid) (forw : Forwards v f base s t) {k : Fin a.layers}
    (h : a.reads base s t k) :
    ∃ g : Phase a Core, Near f g ∧ ∃ e : Equiv.Perm a.Row, ∀ x y,
      ((tail a k).trans (all v)).Orbit x y →
      (send g).get x - e ((all v).get x k) = (send g).get y - e ((all v).get y k) := by
  obtain ⟨e,h⟩ := h
  obtain ⟨g,hg,G⟩ := exactify ha forw (fun x => e (x k)) h
  exact ⟨g,hg,e,G⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil
