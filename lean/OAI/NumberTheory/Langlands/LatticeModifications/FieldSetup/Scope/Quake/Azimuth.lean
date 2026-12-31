module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Braid
public import OAI.NumberTheory.Langlands.LatticeModifications.Pose

/-!
# Turning diagonal poses
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

open Classical Tori _root_.OAI.NumberTheory.Langlands.Witt MGL

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {q r : l.Quake} {s t : Bool}
  {i : S.Leg}

open Classical in
def notch (i : S.Leg) : S.Leg → ℤ :=
  fun j => if j = i then 1 else 0

namespace Rotate

variable (h : Rotate i q s r t)
include h

lemma angles (j : S.Leg) :
    (((r.arr t).legEquiv.symm j).val = 0 ∧
        ((q.arr s).legEquiv.symm j).val + 1 = (q.profile s).word.length ∧ j = i) ∨
    (((r.arr t).legEquiv.symm j).val =
        ((q.arr s).legEquiv.symm j).val + 1 ∧ j ≠ i) := by
  obtain ⟨m,ea,eb⟩ := h.shape.order
  change (q.arr s).order = _ at ea
  change (r.arr t).order = _ at eb
  rw [← Arrangement.idxOf_eq,← Arrangement.idxOf_eq,(q.arr s).length_profile,ea,eb]
  by_cases e : j = i
  · subst j
    have hz : i ∉ m := (List.nodup_cons.mp (eb ▸ (r.arr t).nodup)).1
    simp [List.idxOf_append_of_notMem hz]
  · have hj : j ∈ m := (List.mem_cons.mp (eb ▸ (r.arr t).mem j)).resolve_left e
    simp [List.idxOf_append_of_mem hj,Ne.symm e,e]

lemma angle_pending (j) {a : (q.profile s).Vertex} {b : (r.profile t).Vertex} (e : ℕ) (he : e ≤ 1)
    (ha : (a : (q.profile s).Vertex).val = ((q.arr s).legEquiv.symm j).val + e)
    (hb : (b : (r.profile t).Vertex).val = ((r.arr t).legEquiv.symm j).val + e) :
    notch i + pending (passed (r.arr t) b) + (fun _ => -notch i j) =
      pending (passed (q.arr s) a) := by
  funext k
  have := word_length_eq q r s t
  simp only [Pi.add_apply, pending, notch, mem_passed]
  have : ((r.arr t).legEquiv.symm j).val < (r.profile t).word.length := Fin.isLt _
  have : ((r.arr t).legEquiv.symm k).val < (r.profile t).word.length := Fin.isLt _
  rcases h.angles j with hj|hj
  · rw [ite_eq_left hj.2.2]
    rcases h.angles k with hk|hk
    · rw [ite_eq_left hk.2.2]; split_ifs <;> omega
    · rw [ite_eq_right hk.2]; split_ifs <;> omega
  · rw [ite_eq_right hj.2]
    rcases h.angles k with hk|hk
    · rw [ite_eq_left hk.2.2]; split_ifs <;> omega
    · rw [ite_eq_right hk.2]; split_ifs <;> omega

lemma turn_z : r.z = turn FF q.z (notch i) := by
  funext j
  rw [turn,z,z,notch]
  split
  · rename_i e
    rw [e,h.tag_i,← Tag.F_z,zpow_one,zpow_one]
    rfl
  · rename_i e; rw [h.tag_leg j e,zpow_zero];rfl

variable [DiagLaw] {c : S.Leg → Cochar S.n S.Emb} {D}
  (hc : l.Fits q.shape c D)
include hc

lemma angle_col (j) {a : (q.profile s).Vertex} {b : (r.profile t).Vertex} (e : ℕ) (he : e ≤ 1)
    (ha : a.val = ((q.arr s).legEquiv.symm j).val + e)
    (hb : b.val = ((r.arr t).legEquiv.symm j).val + e) :
    column l.perm (fold c l.perm (notch i)) r.z
      (D + disp c l.perm (notch i)) (passed (r.arr t) b) =
    (vfrob l.perm FF ^ notch i j)
      (column l.perm c q.z D (passed (q.arr s) a)) := by
  have hm := column_recut _ q.clean hc.degree (notch i) (-notch i j) _
    (h.angle_pending j e he ha hb)
  rw [h.turn_z,← hm,zpow_neg]
  simp

variable (hc' : l.Fits r.shape (fold c l.perm (notch i)) (D + disp c l.perm (notch i)))
  (B : Stave S.aux ℤ) (d : AutoSpace S.n F)

lemma angle_twist {a : (q.profile s).Vertex} {b : (r.profile t).Vertex} (e : ℕ) (he : e ≤ 1)
    (ha : a.val = ((q.arr s).legEquiv.symm i).val + e)
    (hb : b.val = ((r.arr t).legEquiv.symm i).val + e) :
    ((r.pose hc' B d).string t).lat b =
      (q.tags s).twist (((q.pose hc B d).string s).lat a) := by
  have hc₁ := h.angle_col hc i e he ha hb
  rw [(r.isPose hc' B d).lat,(q.isPose hc B d).lat,diagFrame,diagFrame,
    Tags.twist_mk,hc₁,show notch i i = 1 by simp [notch],zpow_one]
  exact congrArg _ (Tori.vfrob_dg _ l.perm Frame.frob).symm

lemma angle_thru (j) (hj : j ≠ i) {a : (q.profile s).Vertex} {b : (r.profile t).Vertex} (e : ℕ) (he : e ≤ 1)
    (ha : a.val = ((q.arr s).legEquiv.symm j).val + e)
    (hb : b.val = ((r.arr t).legEquiv.symm j).val + e) :
    ((r.pose hc' B d).string t).lat b = ((q.pose hc B d).string s).lat a := by
  rw [(r.isPose hc' B d).lat,(q.isPose hc B d).lat,diagFrame,diagFrame,
    h.angle_col hc j e he ha hb, show notch i j = 0 by simp [notch,hj],zpow_zero]
  rfl

lemma equiv_pose :
    h.equiv ((q.pose hc B d).string s) =
      (r.pose hc' B d).string t := by
  apply (h.rolls_equiv _).unique
  constructor
  · exact h.angle_twist hc hc' B d 0 (by decide) rfl rfl
  · exact h.angle_twist hc hc' B d 1 le_rfl rfl rfl
  · intro j hj
    exact h.angle_thru hc hc' B d j hj 0 (by decide) rfl rfl
  · intro j hj
    exact h.angle_thru hc hc' B d j hj 1 le_rfl rfl rfl
  · intro k
    erw [(r.isPose hc' B d).aux,(q.isPose hc B d).aux]
    unfold diagAux
    rw [h.tag_aux k]; rfl

end Rotate

variable [DiagLaw] {c : S.Leg → Cochar S.n S.Emb} {D}

lemma Same.equiv_pose (h : Same q s r t)
    (hc : l.Fits q.shape c D) (hc' : l.Fits r.shape c D) (B d) :
    h.equiv ((q.pose hc B d).string s) =
      (r.pose hc' B d).string t := by
  apply (h.ident_equiv _).unique
  constructor
  · intro a b e
    have pos : passed (q.arr s) a = passed (r.arr t) b := by
      ext
      rw [mem_passed_iff,mem_passed_iff,e,h.arr]
    have hz : q.z = r.z := by
      funext j; rw [z,z,h.tag]
    rw [(q.isPose hc B d).lat,(r.isPose hc' B d).lat,diagFrame,diagFrame,pos,hz]
  · intro k
    erw [(q.isPose hc B d).aux,(r.isPose hc' B d).aux]
    unfold diagAux
    rw [h.tag]; rfl
