module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil.Temperature
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag

/-! Controlled station: when sensed row is a recoding along each suffix orbit, heat cancels exactly the current layer's cooling. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil

open ArithmeticGeometry.Langlands.Pack Real
open scoped Fin.CommRing

variable {S : Static} {C : Climate S}

/-- Hot column cancels the second part of a joint cooling
if along each joint orbit it reads a permutation of that part. -/
lemma cancel (hc : C.Valid) {t : ℝ} (ht : 0 ≤ t)
    {A B D : Alphabet} [AddCommGroup B] {p : Port A D} {q : Port B D}
    (h : p.Apart q) (r : Port B D) (e : Equiv.Perm B)
    (read : ∀ x y, h.pair.Orbit x y →
      r.get x - e (q.get x) = r.get y - e (q.get y)) :
    C.tag h.pair (-t) + C.tag r t = C.tag p (-t) := by
  let z (x : D) := r.get x - e (q.get x)
  have key x y (o : h.pair.Orbit x y) : z x = z y := read _ _ o
  have left x a : z (p.put x a) = z x := by
    symm; apply key
    rw [Port.orbit_iff_exists]
    exact ⟨(a,q.get x), by simp⟩
  have right x b : z (q.put x b) = z x := by
    symm; apply key
    rw [Port.orbit_iff_exists]
    exact ⟨(p.get x,b), by rw [Port.Apart.put_pair, h, p.put_get]⟩
  have get x : r.get x = z x + e (q.get x) := (sub_add_cancel ..).symm
  let q' : Port B D := {
    get := r.get
    put := fun x b => q.put x (e.symm (b - z x))
    get_put := fun _ _ => by rw [get, right, q.get_put, e.apply_symm_apply, add_sub_cancel]
    put_get := fun _ => by rw [get, add_sub_cancel_left, e.symm_apply_apply, q.put_get]
    put_put := fun _ _ _ => by rw [right, q.put_put] }
  have h' : p.Apart q' := by
    intro x a b
    dsimp [q']
    rw [left, h]
  have hot : C.tag r t = C.tag q' t := hc.tag_eq_hot ht (fun _ _ => .rfl)
  have cold : C.tag h.pair (-t) = C.tag h'.pair (-t) := by
    apply hc.tag_eq_cold (neg_nonpos.mpr ht)
    intro x y
    rw [Port.orbit_iff_exists, Port.orbit_iff_exists]
    constructor
    · rintro ⟨⟨a,b⟩, rfl⟩
      refine ⟨(a, z x + e b), ?_⟩
      simp [q']
    · rintro ⟨⟨a,b⟩, rfl⟩
      exact ⟨(a, e.symm (b - z x)), rfl⟩
  rw [hot, cold, hc.tag_cancel_joint h', neg_neg]

variable {K : Type} (a : Pad K) [NeZero a.radix] {Core : Alphabet}

def current (k : Fin a.layers) : Port (Row a) (Word a) where
  get x := x k
  put x b i := if i = k then b else x i
  get_put _ _ := ite_eq_left rfl
  put_get _ := funext fun i => by split <;> simp_all
  put_put _ _ _ := funext fun i => by split <;> simp_all

lemma layer (k : Fin a.layers) :
    (tail a (k.val + 1)).Apart (current a k) := by
  intro _ _ _
  funext i
  simp only [tail, select, current]
  split <;> split <;> first | rfl | omega

variable {a}

lemma layer_orbit (w : Port (Word a) Core) (k : Fin a.layers) (x y : Core) :
    (((layer a k).post w).pair.Orbit x y) ↔ ((tail a k).trans w).Orbit x y := by
  unfold Port.Orbit
  simp only [Port.Apart.put_pair, Port.Apart.get_pair, Port.get_trans, Port.put_trans,
    Port.get_put, Port.put_put]
  apply iff_of_eq
  congr 2
  funext i
  simp only [tail, select, current]
  by_cases h : i = k
  · subst i
    simp
  · split <;> split <;> first | rfl | omega

lemma exact_step (hc : C.Valid) (v : Port (Word a) Core) (k : Fin a.layers)
    (g : Phase a Core) (e : Equiv.Perm a.Row)
    (read : ∀ x y, ((tail a k).trans (all v)).Orbit x y →
      (send g).get x - e ((all v).get x k) = (send g).get y - e ((all v).get y k)) :
    low C v k + high C g = low C v (k.val + 1) := by
  have cold : low C v k = C.tag ((layer a k).post (all v)).pair (-temp a) :=
    hc.tag_eq_cold (neg_nonpos.mpr (temp_nonneg a)) (fun _ _ => (layer_orbit ..).symm)
  rw [cold]
  apply cancel hc (temp_nonneg a) _ (send g) e
  exact fun x y o => read x y ((layer_orbit ..).mp o)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil
