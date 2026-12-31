module

public import OAI.NumberTheory.Langlands.LatticeModifications.Third.ChartChange
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeRecut
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Coil
import OAI.NumberTheory.Langlands.LatticeModifications.Mist
import OAI.NumberTheory.Langlands.LatticeModifications.Trace

/-!
# Chart changes for rotation

`roll` uses `Rolls` (move last leg to front, applying Frobenius on it).
`unroll` goes the other way.

For stability we use cross-tag versions of the depth lemmas
in `../../Mist`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Third.ChartChange

open FieldSetup
open Scope.Quake Tags.String

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}

open Classical in
/-- Rotate the tag on the specified leg by a power of Frobenius. -/
def tagRoll (i : S.Leg) (e : ℤ) (t : TagList l) : TagList l :=
  fun j => if j = .inl i then Tag.F e (t j) else t j

def roll (i : S.Leg) (a b : Chart l) : ChartChange a b where
  exit := tagRoll i 1
  via _ x y := Rolls i x y

def unroll (i : S.Leg) (a b : Chart l) : ChartChange b a where
  exit := tagRoll i (-1)
  via _ y x := Rolls i x y

variable {a b : Chart l} {t u t' u' : TagList l} {d : ℝ}

private lemma depth_le (p : Nat.Primes) (hd : 0 < d) : d ≤ p * d :=
  le_mul_of_one_le_left hd.le (by exact_mod_cast p.prop.one_lt.le)

private lemma tagRoll_synch (i : S.Leg) (e : ℤ) {d' : ℝ}
    (h₁ : d ≤ d') (h₂ : d ≤ (p : ℝ) ^ e * d') (h : TagSynch d' t u) :
    TagSynch d (tagRoll i e t) (tagRoll i e u) := by
  intro j
  unfold tagRoll
  split
  · rw [Tag.F_α, Tag.F_α, ← map_sub]
    exact Tags.integralDepth_antitone h₂ ((Tags.frob_zpow_mem_integralDepth e).mpr (h j))
  · exact h.mono h₁ j

local notation "I" => Tags.depth p (Tilt p (Cp p))

private lemma all_vertices {x : a.String t} {z : a.String t'} (i : S.Leg)
    (h : ∀ j, Coset.Close (I d) (inlet x j) (inlet z j) ∧
      Coset.Close (I d) (outlet x j) (outlet z j)) :
    ∀ j, Coset.Close (I d) (x.lat j) (z.lat j) := by
  let q := quake a.shape t
  have k (j : (q.profile a.side).Leg) :
      Coset.Close (I d) (x.lat j.castSucc) (z.lat j.castSucc) ∧
      Coset.Close (I d) (x.lat j.succ) (z.lat j.succ) := by
    obtain ⟨j, rfl⟩ := (q.arr a.side).legEquiv.symm.surjective j
    exact h j
  intro j
  cases j using Fin.cases with
  | zero => exact (k ⟨0, ((q.arr a.side).legEquiv.symm i).pos⟩).1
  | succ j => exact (k j).2

variable {i : S.Leg} {x : a.String t} {z : a.String t'}
  {y : b.String u} {w : b.String u'}

private lemma forward (hd : 0 < d) (h : Rolls i x y) (g : Rolls i z w)
    (e : Synch d x z) : Synch d y w where
  lat := all_vertices i fun j => by
    by_cases hj : j = i
    · rw [hj, h.prev_i, g.prev_i, h.post_i, g.post_i]
      have le : I (p * d) ≤ I d := Tags.depth_antitone (depth_le p hd)
      exact ⟨((twist_close ..).mpr (e.lat _)).mono le,
        ((twist_close ..).mpr (e.lat _)).mono le⟩
    · rw [h.prev_leg j hj, g.prev_leg j hj, h.post_leg j hj, g.post_leg j hj]
      exact ⟨e.lat _, e.lat _⟩
  aux j := by rw [h.aux, g.aux]; exact e.aux _

private lemma backward (hd : 0 < d) (h : Rolls i x y) (g : Rolls i z w)
    (e : Synch (p * d) y w) : Synch d x z := by
  have e' := e.mono (depth_le p hd)
  constructor
  · refine all_vertices i fun j => ?_
    by_cases hj : j = i
    · subst j
      have hin : Coset.Close (I (p * d)) (inlet y i) (inlet w i) := e.lat _
      have hout : Coset.Close (I (p * d)) (outlet y i) (outlet w i) := e.lat _
      rw [h.prev_i, g.prev_i] at hin; rw [h.post_i, g.post_i] at hout
      exact ⟨(twist_close ..).mp hin, (twist_close ..).mp hout⟩
    · rw [← h.prev_leg j hj, ← g.prev_leg j hj, ← h.post_leg j hj, ← g.post_leg j hj]
      exact ⟨e'.lat _, e'.lat _⟩
  · intro j; erw [← h.aux, ← g.aux]; exact e'.aux _

/-- Rotate (last leg to front). -/
theorem roll_law (hs : QuakeShape.Rotate l.perm i a.shape a.side b.shape b.side) :
    (roll i a b).Law t := by
  have R (tags : TagList l) :
      Rotate i (quake a.shape tags) a.side (quake b.shape (tagRoll i 1 tags)) b.side :=
    { shape := hs
      tag_i := by simp [tagRoll]
      tag_leg := by intro j hj; simp [tagRoll, hj]
      tag_aux := by intro j; simp [tagRoll] }
  refine ⟨fun h j => Rolls.shift h j, fun n => ⟨n+1, ?_⟩, fun d hd => ⟨d, hd, ?_⟩⟩
  · intro tags x y h hy
    have e : (R tags).equiv.symm y = x :=
      (Equiv.symm_apply_eq ..).mpr (Rolls.unique h ((R tags).rolls_equiv x))
    rw [← e, Nat.cast_add, Nat.cast_one]
    exact (Strand.backward (c := 0) (R tags)).bounded hy
  · intro tags h
    exact ⟨tagRoll_synch i 1 le_rfl (by rw [zpow_one]; exact depth_le p hd) h,
      (R tags).forth, fun h g => forward hd h g⟩

/-- Undo a rotation. -/
theorem unroll_law (hs : QuakeShape.Rotate l.perm i a.shape a.side b.shape b.side) :
    (unroll i a b).Law u := by
  have R (tags : TagList l) :
      Rotate i (quake a.shape (tagRoll i (-1) tags)) a.side (quake b.shape tags) b.side :=
    { shape := hs
      tag_i := by simp [tagRoll, ← Tag.F_add]
      tag_leg := by intro j hj; simp [tagRoll, hj]
      tag_aux := by intro j; simp [tagRoll] }
  have hp : 0 < (p : ℝ) := by exact_mod_cast p.prop.pos
  refine ⟨fun h j => Rolls.shift h j, fun n => ⟨n+1, ?_⟩,
    fun d hd => ⟨p * d, mul_pos hp hd, ?_⟩⟩
  · intro tags y x h hx
    rw [Rolls.unique h ((R tags).rolls_equiv x), Nat.cast_add, Nat.cast_one]
    exact (Strand.forward (c := 0) (R tags)).bounded hx
  · intro tags h
    exact ⟨tagRoll_synch i (-1) (depth_le p hd)
      (by rw [zpow_neg_one, inv_mul_cancel_left₀ hp.ne']) h,
      (R tags).back, fun h g => backward hd h g⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Third.ChartChange
