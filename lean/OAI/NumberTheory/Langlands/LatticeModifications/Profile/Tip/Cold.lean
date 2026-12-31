module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Joints

/-!
# Cold vertices and symmetry
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile
namespace Tip
open Exchange

variable {n : ℕ} {E : Type} {P : Profile n E}
  {t : P.Tip} {a : TipData n E}

lemma symm_cold (t : P.Tip) (k) : t.symm.Cold k ↔ t.Cold k := by
  cases h : t.info
  · simp [Cold,h,t.symm_none h]
  · simp [Cold,h,t.symm_some h]

lemma symm_cool (t : P.Tip) (k) : t.symm.Cool k ↔ t.Cool k := by
  cases h : t.info
  · simp [Cool,h,t.symm_none h]
  · simp [Cool,h,t.symm_some h]

lemma Cool.same {k} (c : t.Cool k) : t.move k = k := by
  cases h : t.info
  · rw [t.move_none h]; rfl
  · rw [t.move_some h]
    exact Equiv.swap_apply_of_ne_of_ne (c _ h).1 (c _ h).2

lemma Cool.val {j : P.Leg} (c : t.Cool j) : (t.leg j).val = j.val := c.same

lemma Cool.src {j : P.Leg} (c : t.Cool j) :
    t.vertex j.castSucc = (t.leg j).castSucc := Fin.ext c.val.symm

lemma Cool.dst {j : P.Leg} (c : t.Cool j) :
    t.vertex j.succ = (t.leg j).succ := Fin.ext (congrArg Nat.succ c.val.symm)

lemma vertex_zero (t : P.Tip) : t.vertex 0 = 0 := rfl
lemma vertex_last (t : P.Tip) : t.vertex (Fin.last _) = Fin.last _ :=
  Fin.ext t.perm_word.length_eq

lemma Cold.cool {k} (c : t.Cold k) : t.Cool k :=
  fun a h => ⟨(c a h).1,(c a h).2.1⟩

lemma Cold.prev {k} (c : t.Cold (k+1)) : t.Cool k :=
  fun a h => ⟨fun e => (c a h).2.1 (congrArg Nat.succ e),
    fun e => (c a h).2.2 (congrArg Nat.succ e)⟩

lemma Cool.keeps {k} (c : t.Cool k) : t.Keeps k :=
  fun a h => (c a h).2

lemma Cool.keeps_succ {k} (c : t.Cool k) : t.Keeps (k+1) :=
  fun a h e => (c a h).1 (Nat.succ.inj e)

lemma cold_induction (t : P.Tip) {p : P.Vertex → Prop}
    (left : ∀ a (h : t.info = some a), p (t.fst h).castSucc)
    (mid : ∀ a (h : t.info = some a), p (t.snd h).castSucc)
    (right : ∀ a (h : t.info = some a), p (t.snd h).succ)
    (rest : ∀ j : P.Vertex, t.Cold j → p j) (j : P.Vertex) : p j := by
  by_cases c : t.Cold j
  · exact rest _ c
  unfold Cold at c
  push Not at c
  obtain ⟨a,h,f⟩ := c
  by_cases l : j.val = a.pre.length
  · rw [show j = (t.fst h).castSucc from Fin.ext l]
    exact left _ _
  by_cases m : j.val = a.pre.length+1
  · rw [show j = (t.snd h).castSucc from Fin.ext m]
    exact mid _ _
  rw [show j = (t.snd h).succ from Fin.ext (f l m)]
  exact right _ _

lemma cool_induction (t : P.Tip) {p : P.Leg → Prop}
    (fst : ∀ a (h : t.info = some a), p (t.fst h))
    (snd : ∀ a (h : t.info = some a), p (t.snd h))
    (rest : ∀ j : P.Leg, t.Cool j → p j) (j : P.Leg) : p j := by
  by_cases c : t.Cool j
  · exact rest _ c
  unfold Cool at c
  push Not at c
  obtain ⟨a,h,f⟩ := c
  by_cases l : j.val = a.pre.length
  · rw [show j = t.fst h from Fin.ext l]
    exact fst _ _
  rw [show j = t.snd h from Fin.ext (f l)]
  exact snd _ _

variable {A : Type} [CommRing A]
  {x : P.VertexData A} {y : t.dst.VertexData A}
  {tag : P.Panel → A} {tag' : t.dst.Panel → A}
  {u : P.Actors tag} {v : t.dst.Actors tag'}

lemma Rivets.symm (r : t.Rivets u v) : t.symm.Rivets v u where
  cool j c := by
    refine Eq.symm ((r.cool (t.symm.leg j) ?_).trans ?_)
    · rw [c.val]; exact (t.symm_cool _).mp c
    · rw [symm_leg,t.leg.apply_symm_apply]
  aux i := (r.aux i).symm
  close := r.close.symm

lemma Joins.symm (j : t.Joins tag x y)
    (ht : ∀ k, tag k = tag' (t.panel k)) :
    t.symm.Joins tag' y x where
  cold k c := (j.cold (t.symm.vertex k) ((t.symm_cold _).mp c)).symm
  aux i := (j.aux i).symm
  valid h := by
    change Option.map TipData.symm _ = _ at h
    obtain ⟨a,g,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [t.symm_square g]
    have hv := j.valid g
    rw [ht,ht] at hv
    change Square.Valid _ _ _ (tag' (.inl (t.leg _))) (tag' (.inl (t.leg _))) at hv
    rw [leg_fst,leg_snd] at hv
    exact hv.swap

end Tip

end OAI.NumberTheory.Langlands.LatticeModifications.Profile
