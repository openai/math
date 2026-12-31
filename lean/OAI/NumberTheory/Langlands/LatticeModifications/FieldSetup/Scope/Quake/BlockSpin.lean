module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Shuttle

/-!
# Spin a block from back to front
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes}

namespace Quake

open Classical

variable {l : S.Scope p} {q r : l.Quake} {s t : Bool}

def notches (w : List S.Leg) (i : S.Leg) : ℤ :=
  if i ∈ w then 1 else 0

def rotateShape (l : S.Scope p) {a : S.QuakeShape} {v w : List S.Leg}
    (h : a.order s = v ++ w) : S.QuakeShape where
  order _ := w ++ v
  step i := if i ∈ w then (a.step i).map l.perm else a.step i
  rank_one i := by split <;> exact a.rank_one _
  nodup _ := List.perm_append_comm.nodup_iff.mpr (h ▸ a.nodup _)
  mem _ _ := List.perm_append_comm.mem_iff.mpr (h ▸ a.mem _ _)

lemma spin_block {v w : List S.Leg}
    (hq : q.shape.order s = v ++ w) (hr : r.shape.order t = w ++ v)
    (step : ∀ i, r.shape.step i = if i ∈ w then (q.shape.step i).map l.perm else q.shape.step i)
    (tag : r.tag = turned (notches w) q.tag) :
    ∃ e : q.String s ≃ r.String t, Spin (w.length + 1) e ∧ Shuttle (notches w) e := by
  induction w generalizing v r t with
  | nil =>
    have : notches (S := S) [] = 0 := funext fun i => by simp [notches]
    rw [this] at tag ⊢
    have h : Same q s r t := ⟨by simp [hq, hr],
      funext fun i => by simpa using (step i).symm, by simpa using tag.symm⟩
    exact ⟨_,.same h,h.shuttle⟩
  | cons i w ih =>
    have ni : i ∉ w := by
      have := q.shape.nodup s
      rw [hq, List.nodup_append'] at this
      exact (List.nodup_cons.mp this.2.1).1
    have : notches (i :: w) = notches w + notch i := by
      funext j
      by_cases h : j = i <;> simp [notches, notch, h, ni]
    rw [this] at tag ⊢
    have cut : q.shape.order s = (v ++ [i]) ++ w := by simp [hq]
    let b : l.Quake := ⟨rotateShape l cut, turned (notches w) q.tag⟩
    obtain ⟨e,sp,sh⟩ := ih (r := b) (t := false) cut rfl (fun _ => rfl) rfl
    replace tag : r.tag = turned (notch i) b.tag := tag.trans (turned_add ..)
    have turn : Rotate i b false r t := by
      refine ⟨⟨⟨_, (List.append_assoc w v [i]).symm, hr⟩,?_,?_⟩,?_,?_,?_⟩
      · simp [step, b, rotateShape, ni]
      · intro j h
        simp [step, b, rotateShape, h]
      · simp [tag, turned, notch]
      · intro j h
        simp [tag, turned, notch, h]
      · intro j; rw [tag]; rfl
    exact ⟨_, sp.trans (.forward turn), sh.trans turn.shuttle⟩

end Quake

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
