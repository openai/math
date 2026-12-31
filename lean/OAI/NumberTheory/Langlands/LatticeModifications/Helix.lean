module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrownSunray
public import OAI.NumberTheory.Langlands.LatticeModifications.Last
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Match
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeShape.Rotate.Last
import OAI.NumberTheory.Langlands.LatticeModifications.CrownTwilight

/-! Corona rotation geometry. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}


namespace FieldSetup.QuakeShape.Rotate

variable {θ : Equiv.Perm S.Emb} {z : S.Leg} {a b : S.QuakeShape} {s t : Bool}
  (h : Rotate θ z a s b t)

open Classical

-- Shift coordinate; calculation as in Last.
lemma displacement (j : (a.profile s).Leg) :
    ((h.wheel.e j).val = j.val + 1 ∧ h.wheel.k j = 0) ∨
    ((h.wheel.e j).val = 0 ∧ j.val + 1 = (a.profile s).word.length ∧ h.wheel.k j = 1) := by
  change ((legMate a s b t j).val = _ ∧ lap a s z j = _) ∨
    ((legMate a s b t j).val = _ ∧ _ ∧ lap a s z j = _)
  obtain ⟨j,rfl⟩ := (a.arr s).legEquiv.symm.surjective j
  obtain ⟨m,ea,eb⟩ := h.order
  change (a.arr s).order = _ at ea
  change (b.arr t).order = _ at eb
  rw [legMate_name,lap,(a.arr s).legEquiv.apply_symm_apply,
    ← Arrangement.idxOf_eq,← Arrangement.idxOf_eq,(a.arr s).length_profile,ea,eb]
  split
  · rename_i e; subst j
    have hz : z ∉ m := (List.nodup_cons.mp (eb ▸ (b.arr t).nodup)).1
    simp [List.idxOf_append_of_notMem hz]
  · rename_i e
    have hj : j ∈ m := (List.mem_cons.mp (eb ▸ (b.arr t).mem j)).resolve_left e
    simp [List.idxOf_append_of_mem hj,List.idxOf_cons,show (z == j) = false by simp [Ne.symm e]]

end FieldSetup.QuakeShape.Rotate

open Polynomial

theorem Sunset.Tagged.frob {l : S.Scope p} {u : Sunset l} {x} {y}
    (h : u.Tagged x y) : u.Tagged (Tag.F 1 x) (y ^ p.val) := by
  refine ⟨by rw [eval_pow, h.1, zero_pow p.property.ne_zero], ?_⟩
  rw [Tag.F_α, zpow_one, h.2, map_sub, map_natCast, map_pow, Witt.frob_teichmuller]

namespace FieldSetup.Scope.Quake.Rotate

variable {l : S.Scope p} {q q' : l.Quake} {z : S.Leg}
  (r : Rotate z q false q' false) (h : q.SoundWave) (h' : q'.SoundWave)

/-- Rotation sends old chamber to new. The destination shape
is definitionally the new quake's form. -/
abbrev rotor (r : Rotate z q false q' false) (h : q.SoundWave) : (q.form h).Rotor where
  wheel _ := r.shape.wheel

lemma last (i) : (r.rotor h).Last i := ⟨r.shape.pos, r.shape.displacement⟩

lemma ahead {m} (e : q.shape.order false = m ++ [z]) (i) :
    ((r.rotor h).wheel i).Ahead (m.map q.shape.step) [q.shape.step z] :=
  r.shape.ahead e

lemma ray (j) : q'.ray h' ((r.rotor h).panel j) = q.ray h j := by
  rcases j with ⟨i,j|j⟩
  · exact congrArg Sum.inl ((q'.arr false).legEquiv.apply_symm_apply _)
  · rfl

lemma laps (j) :
    (q.ray h j = .inl z ∧ (r.rotor h).lap j = 1) ∨
    (q.ray h j ≠ .inl z ∧ (r.rotor h).lap j = 0) := by
  rcases j with ⟨i,j|j⟩
  · change (Sum.inl ((q.arr false).legEquiv j) = _ ∧ q.shape.lap false z j = _) ∨
      (Sum.inl ((q.arr false).legEquiv j) ≠ _ ∧ q.shape.lap false z j = _)
    rw [QuakeShape.lap]; split <;> simp_all
  · exact .inr ⟨Sum.inr_ne_inl, rfl⟩

include r

lemma tag_same (j) (ne : j ≠ Sum.inl z) : q'.tag j = q.tag j := by
  rcases j with j | j
  · exact r.tag_leg j (fun e => ne (congrArg _ e))
  · exact r.tag_aux j

lemma twist (j) : q'.tag (q.ray h j) = Tag.F ((r.rotor h).lap j) (q.tag (q.ray h j)) := by
  rcases r.laps h j with ⟨e,d⟩ | ⟨ne,d⟩
  · rw [e, d, r.tag_i]
  · rw [d, Tag.F_zero, r.tag_same _ ne]

variable {u : Sunset l}

lemma fits (f : u.Fits q) : u.Fits q' := by
  intro j
  by_cases e : j = Sum.inl z
  · rw [e, r.tag_i]
    exact ⟨_, (f _).tagged.frob⟩
  rw [r.tag_same j e]; exact f j

set_option backward.isDefEq.respectTransparency.types false in
lemma match_ord (f : u.Fits q) :
    (r.rotor h).Match (u.ord q h) (u.ord q' h') := by
  refine ⟨(r.rotor h).mild_last (r.last h), ?_, fun _ _ e => by cases e⟩
  intro j
  change u.polynomial (q'.tag (q'.ray h' _)) =
    u.polynomial (q.tag (q.ray h j)) ^ _
  rw [r.ray h h', Shape.Rotor.scale]
  rcases r.laps h j with ⟨e,d⟩ | ⟨ne,d⟩
  · rw [e,d,r.tag_i, (f _).tagged.frob.polynomial]
    simp
  rw [r.tag_same _ ne, d]
  simp

end FieldSetup.Scope.Quake.Rotate

end OAI.NumberTheory.Langlands.LatticeModifications
