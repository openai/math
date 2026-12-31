module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quake

/-! The unique pair crossing in an adjacent chamber change. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace FieldSetup.QuakeShape

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F}

@[ext]
structure Pivot (a : S.QuakeShape) where
  x : S.Leg
  y : S.Leg
  pre : List S.Leg
  post : List S.Leg
  src : a.order false = pre ++ x :: y :: post
  tgt : a.order true = pre ++ y :: x :: post

namespace Pivot

variable {a : S.QuakeShape} (b : a.Pivot)

theorem adjacent : a.Adjacent b.x b.y :=
  ⟨_, _, b.src, b.tgt⟩

theorem ne : b.x ≠ b.y := by
  have h := a.nodup false
  rw [b.src] at h
  have e := (List.nodup_append.mp h).2.1
  exact fun t => (List.nodup_cons.mp e).1 (List.mem_cons.mpr (.inl t))

include b in
theorem not_ordinary : ¬ a.Ordinary := by
  unfold Ordinary
  rw [b.src, b.tgt]
  simp [b.ne]

private theorem same {α : Type} {x y x' y' : α} {l l' r r' : List α}
    (n : x ≠ y) (n' : x' ≠ y')
    (h : l ++ x :: y :: r = l' ++ x' :: y' :: r')
    (g : l ++ y :: x :: r = l' ++ y' :: x' :: r') :
    x = x' ∧ y = y' ∧ l = l' ∧ r = r' := by
  induction l generalizing l' with
  | nil =>
    cases l' <;> simp at h g
    · exact ⟨h.1, h.2.1, rfl, h.2.2⟩
    · exact (n (h.1.trans g.1.symm)).elim
  | cons _ _ ih =>
    cases l' <;> simp at h g
    · exact (n' (h.1.symm.trans g.1)).elim
    obtain ⟨hx, hy, hl, hr⟩ := ih h.2 g.2
    exact ⟨hx, hy, List.cons.injEq .. |>.mpr ⟨h.1,hl⟩, hr⟩

instance : Subsingleton a.Pivot where
  allEq b c := by
    obtain ⟨hx, hy, hl, hr⟩ := same b.ne c.ne
      (b.src.symm.trans c.src) (b.tgt.symm.trans c.tgt)
    exact Pivot.ext hx hy hl hr

end Pivot

variable {a : S.QuakeShape} {x y : S.Leg}

theorem adjacent_iff_pivot : a.Adjacent x y ↔ ∃ b : a.Pivot, b.x = x ∧ b.y = y := by
  constructor
  · rintro ⟨_, _, h, g⟩
    exact ⟨⟨_, _, _, _, h, g⟩, rfl, rfl⟩
  · rintro ⟨b, rfl, rfl⟩
    exact b.adjacent

theorem Pivot.at (b : a.Pivot) (h : a.Adjacent x y) : b.x = x ∧ b.y = y := by
  obtain ⟨c, hc⟩ := adjacent_iff_pivot.mp h
  rwa [Subsingleton.elim b c]

namespace Pivot

variable (b : a.Pivot)

def first (s : Bool) : S.Leg := if s then b.y else b.x

theorem order (s : Bool) :
    a.order s = b.pre ++ b.first s :: b.first (!s) :: b.post := by
  cases s
  · exact b.src
  · exact b.tgt

variable (s : Bool)

theorem size : b.pre.length + 1 < (a.profile s).word.length := by
  rw [(a.arr s).length_profile]
  change _ < (a.order s).length
  rw [b.order]
  simp

abbrev fst : (a.profile s).Leg := ⟨b.pre.length, Nat.lt_of_succ_lt (b.size s)⟩

abbrev snd : (a.profile s).Leg := ⟨b.pre.length+1, b.size s⟩

theorem leg_fst : (a.arr s).legEquiv (b.fst s) = b.first s := by
  rw [Arrangement.legEquiv_apply]
  simp [fst, arr, b.order, List.getElem_append_right]

theorem leg_snd : (a.arr s).legEquiv (b.snd s) = b.first (!s) := by
  rw [Arrangement.legEquiv_apply]
  simp [snd, arr, b.order, List.getElem_append_right]

end Pivot
end FieldSetup.QuakeShape
end OAI.NumberTheory.Langlands.LatticeModifications
