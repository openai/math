module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeShape.Pivot
public import OAI.NumberTheory.Langlands.LatticeModifications.CrownSignet
public import OAI.NumberTheory.Langlands.LatticeModifications.Rise.Dye
public import OAI.NumberTheory.Langlands.LatticeModifications.RattleRel

/-! From opened diadem to rattle, with the same profiles at both ends. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

namespace FieldSetup.QuakeShape

def Tiltable (a : S.QuakeShape) : Prop :=
  a.Ordinary ∨ Nonempty a.Pivot

def Pivot.data {a : S.QuakeShape} (b : a.Pivot) : TipData S.n S.Emb :=
  ⟨b.pre.map a.step, b.post.map a.step, a.step b.x, a.step b.y,
    a.rank_one _, a.rank_one _⟩

variable {a : S.QuakeShape}

open Classical in
def choicePivot (a : S.QuakeShape) : Option a.Pivot :=
  if h : Nonempty a.Pivot then some h.some else none

theorem choicePivot_some (b : a.Pivot) : a.choicePivot = some b := by
  rw [choicePivot, dite_eq_left (show Nonempty a.Pivot from ⟨b⟩)]
  congr 1
  exact Subsingleton.elim ..

variable (h : a.Tiltable)

include h in
theorem choicePivot_none : a.choicePivot = none ↔ a.Ordinary := by
  rcases h with o | ⟨⟨b⟩⟩
  · have : ¬ Nonempty a.Pivot := fun ⟨b⟩ => b.not_ordinary o
    simp [choicePivot, this, o]
  · simp [choicePivot_some b, b.not_ordinary]

abbrev tip (a : S.QuakeShape) (h : a.Tiltable) : (a.profile false).Tip where
  dstWord := (a.profile true).word
  info := a.choicePivot.map Pivot.data
  plain e := by
    have o : a.Ordinary := (choicePivot_none h).mp (by simpa using e)
    unfold profile; rw [a.arr_eq o]
  src e := by
    obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp e
    change (a.order false).map _ = _
    rw [b.src, List.map_append]; rfl
  tgt e := by
    obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp e
    change (a.order true).map _ = _
    rw [b.tgt, List.map_append]; rfl

theorem tip_none : (a.tip h).info = none ↔ a.Ordinary := by
  simp [choicePivot_none h]

theorem tip_some (b : a.Pivot) : (a.tip h).info = some b.data := by
  simp [choicePivot_some b]

theorem tip_pivot {u} (e : (a.tip h).info = some u) : ∃ b : a.Pivot, b.data = u :=
  let ⟨b,_,eb⟩ := Option.map_eq_some_iff.mp e
  ⟨b,eb⟩

theorem Pivot.tip_fst (b : a.Pivot) : (a.tip h).fst (tip_some h b) = b.fst false := by
  ext; simp [Profile.Tip.fst, data]

theorem Pivot.tip_snd (b : a.Pivot) : (a.tip h).snd (tip_some h b) = b.snd false := by
  ext; simp [Profile.Tip.snd, data]

theorem tip_move (j : ℕ) : (a.order true)[(a.tip h).move j]? = (a.order false)[j]? := by
  rcases (show a.Tiltable from h) with o | ⟨⟨b⟩⟩
  · rw [o, (a.tip h).move_none ((tip_none h).mpr o)]
    rfl
  rw [b.src, b.tgt, (a.tip h).move_some (tip_some h b),
    show b.data.pre.length = b.pre.length by simp [Pivot.data]]
  -- As Tip.get_move
  by_cases l : j < b.pre.length
  · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
      List.getElem?_append_left l, List.getElem?_append_left l]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  match k with
  | 0 => simp
  | 1 => simp
  | _+2 =>
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    simp [List.getElem?_append]

theorem tip_leg (j) :
    (a.arr true).legEquiv ((a.tip h).leg j) = (a.arr false).legEquiv j := by
  rw [Arrangement.legEquiv_apply, Arrangement.legEquiv_apply]
  simp only [List.get_eq_getElem]
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
  exact tip_move h j

theorem tip_panel (j) :
    (a.arr true).panelEquiv ((a.tip h).panel j) = (a.arr false).panelEquiv j := by
  cases j with
  | inl j => exact congrArg Sum.inl (tip_leg h j)
  | inr => rfl

theorem tip_keeps {j} (e : (a.tip h).Keeps j) :
    ((a.order false).take j).Perm ((a.order true).take j) := by
  rcases (show a.Tiltable from h) with o | ⟨⟨b⟩⟩
  · rw [o]
  rw [b.src, b.tgt]
  by_cases l : j ≤ b.pre.length
  · rw [List.take_append_of_le_length l, List.take_append_of_le_length l]
  have : j ≠ b.pre.length + 1 := by simpa [Pivot.data] using e _ (tip_some h b)
  obtain ⟨k,hk⟩ : ∃ k, j - b.pre.length = k + 2 := ⟨j-b.pre.length-2, by omega⟩
  rw [List.take_append, List.take_append, hk]
  exact List.Perm.append_left _ (List.Perm.swap _ _ _)

end FieldSetup.QuakeShape

namespace Diadem

open FieldSetup.QuakeShape

variable {l : S.Scope p} {I : Type}

variable {g : Rise l I} (D : Diadem g) (h : D.Opens)

theorem tiltable (h : D.Opens) (i) : (g.y i).Tiltable := by
  rcases h i with o | ⟨_,_,_,a,_⟩
  · exact .inl o
  obtain ⟨b,_⟩ := adjacent_iff_pivot.mp a
  exact .inr ⟨b⟩

theorem splits (h : D.Opens) {i} (b : (g.y i).Pivot) :
    ∃ e, D.stamp.Splits i (.inl b.x) (.inl b.y) e := by
  rcases h i with o | ⟨_,_,e,a,s⟩
  · exact (b.not_ordinary o).elim
  obtain ⟨rfl,rfl⟩ := b.at a
  exact ⟨e,s⟩

variable [Fintype I] [DecidableEq I]

abbrev rattle (h : D.Opens) : (g.shape g.base).Rattle :=
  ⟨fun i => (g.y i).tip (D.tiltable h i)⟩

theorem rattle_perm (j) : g.panel g.top ((D.rattle h).perm j) = g.panel g.base j :=
  Prod.ext rfl (tip_panel (D.tiltable h j.1) _)

theorem rattle_none (i) : ((D.rattle h).tip i).info = none ↔ (g.y i).Ordinary :=
  tip_none (D.tiltable h i)

variable {i : I} (b : (g.y i).Pivot)

theorem rattle_some : ((D.rattle h).tip i).info = some b.data :=
  tip_some (D.tiltable h i) _

theorem rattle_pivot {u} (e : ((D.rattle h).tip i).info = some u) :
    ∃ b : (g.y i).Pivot, b.data = u := tip_pivot (D.tiltable h i) e

theorem rattle_left :
    g.panel g.base ((D.rattle h).left (D.rattle_some h b)) = (i, .inl b.x) := by
  refine Prod.ext rfl (congrArg Sum.inl ?_)
  exact ((congrArg _ (b.tip_fst (D.tiltable h i))).trans (b.leg_fst false))

theorem rattle_right :
    g.panel g.base ((D.rattle h).right (D.rattle_some h b)) = (i, .inl b.y) := by
  refine Prod.ext rfl (congrArg Sum.inl ?_)
  exact ((congrArg _ (b.tip_snd (D.tiltable h i))).trans (b.leg_snd false))

theorem rattle_tied {z} (x : g.Sites z) :
    (D.rattle h).Tied (Rise.strings g.base x) (Rise.strings g.top x) := by
  intro i
  refine ⟨fun j e => (x i).compat.2 _ _ ?_, funext (x i).compat.1⟩
  exact tip_keeps (D.tiltable h i) e

end Diadem
end OAI.NumberTheory.Langlands.LatticeModifications
