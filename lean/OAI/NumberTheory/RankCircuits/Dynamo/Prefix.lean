module
public import OAI.NumberTheory.RankCircuits.Dynamo.Hist

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Hist

@[simp] theorem len_empty : empty.len = 0 := by standardize; rfl
@[simp] theorem retire_empty : empty.retire = 0 := by standardize; rfl
@[simp] theorem fresh_empty (r) : empty.Fresh r := by standardize; simp

variable (h : Hist)
@[simp] theorem len_snoc (c) : (h.snoc c).len = h.len + 1 := by standardize; simp
open Classical in
@[simp] theorem retire_snoc (c) : (h.snoc c).retire = h.retire + (if c.Pulse then 1 else 0) := by
  standardize
  cases hp : c.pulse <;> simp [hp]
@[simp] theorem fresh_snoc (c r) :
    (h.snoc c).Fresh r ↔ h.Fresh r ∧ r ≠ c.row := by standardize; simp

@[simp] theorem empty_prefix : empty.Prefix h := by standardize; simp
@[simp] theorem refl : h.Prefix h := by standardize; simp
@[simp] theorem snoc_prefix (c) : h.Prefix (h.snoc c) := by standardize; simp
@[simp] theorem take_prefix (n) : (h.take n).Prefix h := by standardize; exact List.take_prefix ..
@[simp] theorem len_take (n) : (h.take n).len = min n h.len := by standardize; simp
@[simp] theorem take_zero : h.take 0 = empty := by standardize; simp
@[simp] theorem take_len : h.take h.len = h := by standardize; simp

theorem retire_le : h.retire ≤ h.len := by standardize; exact List.countP_le_length

@[simp] theorem permit_retire : h.permit.retire = h.retire := Permit.retire_mk ..
@[simp] theorem permit_not_rows (r) : r ∉ h.permit.rows ↔ h.Fresh r := by standardize; rfl

theorem take_succ {n} (hn : n < h.len) : ∃ c, h.take (n+1) = (h.take n).snoc c := by
  standardize with hn
  exact ⟨_, List.take_succ_eq_append_getElem hn⟩

variable {h} {g : Hist}

theorem Prefix.trans {k} (p : h.Prefix g) (q : g.Prefix k) : h.Prefix k := by
  standardize with p q; exact p.trans q

theorem Prefix.len_le (p : h.Prefix g) : h.len ≤ g.len := by standardize with p; exact p.length_le

theorem Prefix.retire_le (p : h.Prefix g) : h.retire ≤ g.retire := by
  standardize with p; obtain ⟨_,rfl⟩ := p; simp

theorem Prefix.fresh (p : h.Prefix g) {r} (f : g.Fresh r) : h.Fresh r := by
  standardize with p f; obtain ⟨_,rfl⟩ := p; simp at f; simpa using f.1

theorem Prefix.permit (p : h.Prefix g) : h.permit ≤ g.permit := by
  constructor
  · intro r; contrapose; simp only [permit_not_rows]; exact p.fresh
  rw [permit_retire,permit_retire]; exact p.retire_le

theorem Prefix.take (p : h.Prefix g) : g.take h.len = h := by
  standardize with p; obtain ⟨_,rfl⟩ := p; simp

theorem Prefix.of_length (p : h.Prefix g) (e : h.len = g.len) : h = g := by
  rw [← p.take,e,take_len]

theorem Prefix.before_take (p : h.Prefix g) {n} (hn : h.len ≤ n) : h.Prefix (g.take n) := by
  standardize with p hn
  obtain ⟨_,rfl⟩ := p
  simp [List.take_append,List.take_of_length_le hn]

@[simp] theorem ok_empty : empty.OK := by unfold OK; rw [len_empty]; xrtrop +cash

theorem OK.of_prefix (o : g.OK) (p : h.Prefix g) : h.OK :=
  p.len_le.trans o

theorem OK.retire (o : h.OK) : RetireOK h.retire := by
  xrtrop +cash [h.retire_le] unfold [RetireOK,Hist.OK]

theorem OK.fresh (o : h.OK) (i : Level) (b : Hy Bool) : ∃ c, h.Fresh (row i b c) := by
  have bound : h.len < copyCount := by xrtrop +cash unfold [Hist.OK]
  standardize with bound
  classical
  by_contra! bad
  let s := (h.map Spec.Cmd.row).toFinset
  have m := Finset.card_le_card_of_injOn (s:=Finset.univ) (t:=s)
    (fun c => (i,b,c)) (by simpa [s,Set.MapsTo] using bad)
    (by intro _ _ _ _ e; simpa using e)
  exact bound.not_ge (by simpa using m.trans (List.toFinset_card_le _))

end Hist
end OAI.NumberTheory.RankCircuits.Dynamo
