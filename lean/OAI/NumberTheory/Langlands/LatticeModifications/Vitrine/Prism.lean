module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vitrine.Motif
public import OAI.NumberTheory.Langlands.LatticeModifications.Bare

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vitrine

open _root_.CategoryTheory AG Space Wall

set_option autoImplicit false

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
  (hp : ∀ x : k, ∃ i : ℕ, 0 < i ∧ x ^ (p ^ i) = x)
variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChowCharge k]
  [JetOrientation p k 2 Unit] [ChainOrientation p k 2 Unit]
  [MarkerOrientation p k 2 Unit] [Crossing p k 2 Unit]

section
variable {p k}
  {w w' : List (Step 2 Unit)} (L : SlotLevel w) (L' : SlotLevel w')
  (a : Op (L.spine p k σ)) (a' : Op (L'.spine p k σ))

/-- The two supported operations differ, **even after posting to the base**
(forgetting support); also they have Wick representatives, and those
representatives cannot have the same pullback either (even as measured
by non-equivariant charge) on the common palette with its selection support. -/
structure Apart {Y Z : Space k} {q : Z ⟶ Y} {u v u' v'}
    (s : IsPullback v q (L.spine p k σ) u) (s' : IsPullback v' q (L'.spine p k σ) u') :
    Prop where
  bareGap :
    (a.base s).post q (Category.comp_id _) ≠ (a'.base s').post q (Category.comp_id _)
  lamp : Nonempty (Wick L a)
  lamp' : Nonempty (Wick L' a')
  gap (d : Wick L a) (d' : Wick L' a') :
    charge (locus.incl (palette.cap q Unit)) _ (d.pull s) ≠ charge (locus.incl _) _ (d'.pull s')

end

section
variable {a t m : ℕ}

/-- Common actor level = `throttle m`. -/
abbrev left (i : MarkRange [y, x] a t m) : SlotLevel [y, x] :=
  ⟨a, t, m, m + (chord p k hp).shape.buffer, i, by
    rw [Nat.cast_add]
    exact (chord p k hp).z.roomNew m⟩

abbrev right (i : MarkRange [x, y] a t m) : SlotLevel [x, y] :=
  ⟨a, t, m, m + (chord p k hp).shape.buffer, i, by
    rw [Nat.cast_add]
    exact (chord p k hp).z.roomOld m⟩
end

/-- The discrepancy claim.

For both marking ranges, there is an input (and its transport)
that will work for **any** Bonfire Roll Wake at this marker precision.
Their operations differ even forgetting support; and they have
Wick representatives which must pull differently on this common palette.
For issuance use the Cyclic Bell.
-/
def Discrepancy : Prop :=
  ∀ (a t m : ℕ) (i : MarkRange [y, x] a t m) (j : MarkRange [x, y] a t m),
    ∃ α : Op (bounded p k σ [y, x] a).toPt,
    let z := (chord p k hp).z
    let β := bounded.act z.reverseCross α
    α.HasDegree (-1) ∧ β.HasDegree (-1) ∧
    ∀ {A} {o : (chord p k hp).r.Spark A} (b : (chord p k hp).r.Bonfire o)
      {B l l'} (P : (chord p k hp).r.Roll A b.M B l l')
      (k₀ : (chord p k hp).shape.Fits m l)
      (k₁ : (chord p k hp).r.dst.Fits m l')
      (w : P.Wake b.f.stamp k₀ k₁),
    -- Pull the common branch (wheel) through the special fibre's gear map.
    let q := uGear.seat p k σ [] [x, y] [y, x] [] a t m
    let h := pb.isPullback q (w.play z).map
    Apart (left p k hp i) (right p k hp j)
      (bounded.pd t m α) (bounded.pd t m β)
      (h.paste_horiz (uGear.spoke_pb p k σ j i))
      (h.paste_horiz (uGear.rim_pb ..))

open Polynomial in
/-- We can use exponents 1 and p in the discrepancy example. -/
theorem struck {G : Ground} (b : CyclicBell G) :
    ∃ T : Trait b.shape, T.q b.i = X ∧ T.q b.j = X ^ G.p ∧ b.Struck T 1 := by
  classical
  have hp := (Fact.out : G.p.Prime)
  have ne : b.i ≠ b.j := b.r.left_ne_right b.z.h
  let T : Trait b.shape := ⟨fun i => if i = b.i then X else X ^ G.p, by
    intro i
    split <;> simp [hp.ne_zero]⟩
  have hi : T.q b.i = X := ite_eq_left rfl
  have hj : T.q b.j = X ^ G.p := ite_eq_right ne.symm
  refine ⟨T, hi, hj, by decide, by simp [hi], ?_, ?_⟩
  · rw [hj]
    exact pow_dvd_pow _ hp.one_lt.le
  · simp [hi, hj, coeff_X_pow, hp.ne_one.symm]

end OAI.NumberTheory.Langlands.LatticeModifications.Vitrine

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vitrine

open _root_.CategoryTheory AG Space Wall
set_option autoImplicit false

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {A : Ordnance S} {M : Model (Layer.plain S 1) A.T}
  {B : Ordnance r.dst} {l l' m : ℕ}
  {p : r.Roll A M B l l'}
  {e : r.Hot → EStamp M.gd}
  {k : S.Fits m l} {k' : r.dst.Fits m l'}

/-- In `Panorama`, we push the special cycle along `w.map` then `focus`.
This composite has as Gear component exactly the map of the Anthem. -/
lemma focus_play (w : p.Wake e k k') (z : r.Hot) :
    ((w.map ≫ z.focus k) ≫ pb.fst .. = (w.play z).map) ∧
    ((w.map ≫ z.focus k) ≫ pb.snd .. = p.sprit) := by
  let g : p.spool.special.space ⟶ z.optic k :=
    pb.lift (w.play z).map p.sprit (by rw [z.study_voyage k]; exact (w.play z).fst)
  have : w.map ≫ z.focus k = g := by
    apply (z.view_pb k).hom_ext
    · rw [Category.assoc, z.focus_view]
      rfl
    · rw [Category.assoc, z.focus_base]
      rfl
  rw [this]; exact ⟨rfl, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Vitrine
