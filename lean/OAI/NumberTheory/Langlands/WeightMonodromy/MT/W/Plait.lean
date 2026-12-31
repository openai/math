module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Front
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Feed

/-!
# Coordinate plait

Putting probes in stack coordinates. Suppose the coordinate readings
for every ordinary state form a subgroup under stack addition.
Then the split coordinate state is itself an emitter whose readings
are exactly the coordinate readings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

variable (p : ℕ) [Fact p.Prime] {B : Bank} {l : ℕ}
    {R : Type} [CommRing R] [Finite R] {X : L}

def gate (l : ℕ) (R : Type) [CommRing R] [Finite R] :
    Lab.Gate ((pile p l R).lab.prod (labOf R).lab) (pile p (l+1) R).lab :=
  ⟨Stack.splitLast.symm,True.intro⟩

def plait : {l : ℕ} → (Fin l → Probe B R) → State B.geo (pile p l R).lab
  | 0, _ => 0
  | l+1, q => push (gate p l R)
      (plait (fun i => q i.castSucc) ⊗ₑ (q (Fin.last _)).state)

abbrev Knows (q : Fin l → Probe B R) (x : State B.geo X) (v : X → Stack p l R) :=
  ∀ i, Sees (q i) x (fun j => (v j).coeff i)

lemma gate_apply (x : Stack p l R × R) :
    gate p l R x = Stack.snoc x.1 x.2 := rfl

omit [Finite R] in
lemma last_snoc (x : Stack p l R) (a : R) :
    (Stack.snoc x a).coeff (Fin.last _) = a := Stack.last_snoc ..

lemma knows_fresh (q : Fin l → Probe B R) :
    Knows p q (plait p q) id := by
  induction l with
  | zero => exact fun i => Fin.elim0 i
  | succ l ih =>
    intro i
    rw [plait,sees_push]
    simp only [Function.comp_def,id_eq,gate_apply]
    induction i using Fin.lastCases with
    | last =>
      simp_rw [last_snoc]
      exact (Sees.self _).snd _
    | cast i =>
      simp_rw [Stack.coeff_snoc_castSucc]
      exact (ih (fun i => q i.castSucc) i).fst _

def Folds (q : Fin l → Probe B R) : Prop :=
  ∀ ⦃X : L⦄ (x : State B.geo X) {v w},
    Knows p q x v → Knows p q x w →
      Knows p q x (v+w) ∧ Knows p q x (v-w)

variable {p}
variable {q : Fin (l+1) → Probe B R} {x : State B.geo X}

lemma knows_init {v} (h : Knows p q x v) :
    Knows p (fun i => q i.castSucc) x (fun j => Stack.init (v j)) := by
  intro i
  simp only [Stack.init,Stack.coeff_trunc]
  exact h i.castSucc

lemma knows_snoc {v} (h : Knows p (fun i => q i.castSucc) x v) :
    Knows p q x (fun j => Stack.snoc (v j) 0) := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    simp_rw [last_snoc]
    exact Sees.const ..
  | cast i =>
    simp_rw [Stack.coeff_snoc_castSucc]
    exact h i

lemma Folds.smaller (h : Folds p q) : Folds p (fun i => q i.castSucc) := by
  intro _ x _ _ a b
  obtain ⟨k,t⟩ := h x (knows_snoc a) (knows_snoc b)
  simpa only [Pi.add_apply,Pi.sub_apply,map_add,map_sub,Stack.init_snoc] using!
    And.intro (knows_init k) (knows_init t)


lemma knows_emit {q : Fin l → Probe B R} (h : Folds p q)
    {v} (k : Knows p q x v) :
    Emit (pile p l R) ⟨v,True.intro⟩ x (plait p q) := by
  induction l with
  | zero =>
    have e : v = fun _ => 0 := funext fun _ => Subsingleton.elim _ _
    rw [e]
    exact emit_zero ..
  | succ l ih =>
    let y := plait p (fun i => q i.castSucc)
    let z := (q (Fin.last l)).state
    have u : Knows p q (x ⊗ₑ y) (fun j => Stack.snoc j.2 0) :=
      knows_snoc (fun i => (knows_fresh p (fun i => q i.castSucc) i).snd _)
    have w : Knows p q (x ⊗ₑ y) (fun j => v j.1) := fun i => (k i).fst y
    have t := (h _ u w).1 (Fin.last _) |>.emit.carries
    have a := (ih h.smaller (knows_init k)).carries
    have b := (Carries.assoc x y z).trans
      ((Carries.refl x).prod (.of_push (gate p l R) _))
    rw [plait]
    refine (t.trans (a.prod (.refl z))).transfer b ?_
    rintro ⟨⟨_,_⟩,_⟩
    exact Prod.ext rfl (Stack.snoc_add ..).symm

variable [Basis B]

lemma floor_assemble {v : X → Stack p l R}
    (h : ∀ i, Sees (A := labOf R) floorQ x (fun j => (v j).coeff i)) :
    Sees (A := pile p l R) floorQ x v := by
  induction l with
  | zero =>
    rw [show v = fun _ => 0 from funext fun _ => Subsingleton.elim _ _]
    exact Sees.const ..
  | succ l ih =>
    let A := pile p l R
    let C := labOf R
    have a : Low (A.prod C) ⟨fun j => (Stack.init (v j),Stack.last (v j)),True.intro⟩ x 0 := by
      change Sees (Em.c B.geo (A.prod C) 0) x (fun j => (Stack.init (v j),Stack.last (v j)))
      rw [← Em.pair_c,sees_pair_iff]
      refine ⟨ih (fun i => ?_),h (Fin.last l)⟩
      simp only [Stack.init,Stack.coeff_trunc]
      apply h
    have e : Sees (A := pile p (l+1) R) floorQ x
        (fun j => Stack.snoc (Stack.init (v j)) (Stack.last (v j))) :=
      a.comp (pile p (l+1) R) ⟨fun z => Stack.snoc z.1 z.2,True.intro⟩
    simpa only [Stack.snoc_init_last] using e

lemma plait_low (q : Fin l → Probe B R) (hq : ∀ i, floorQ ≤ q i) :
    Sees (A := pile p l R) floorQ (plait p q) id :=
  floor_assemble fun i => (knows_fresh p q i).mono (hq i)

variable (p)
def cord (q : Fin l → Probe B R) : Probe B (Stack p l R) :=
  Classical.epsilon fun P => P.state = plait p q

structure Weave (q : Fin l → Probe B R) : Prop where
  folds : Folds p q
  ge (i) : floorQ ≤ q i

namespace Weave

variable {p} {q : Fin l → Probe B R} (h : Weave p q)
include h

lemma state : (cord p q).state = plait p q := by
  have ex i : ∃ t, q i ≤ Em.c B.geo (labOf R) t :=
    let ⟨_,_,_,_,k⟩ := (q i).bounded
    ⟨_,k⟩
  choose t ht using ex
  obtain ⟨u,hu⟩ := ((Set.finite_range t).insert 0).bddAbove
  have k : Knows p q (anchor B.geo (pile p l R).lab u) id :=
    fun i => Sees.mono (by exact emit_anchor _ _ _ (hu (Set.mem_insert_of_mem _ (Set.mem_range_self i))))
      (ht i)
  have c : Caps (pile p l R) (plait p q) 0 u :=
    ⟨hu (Set.mem_insert ..),plait_low _ h.ge, knows_emit h.folds k⟩
  suffices ex : ∃ P : Probe B (Stack p l R), P.state = plait p q from Classical.epsilon_spec ex
  exact ⟨⟨_,c.capped, knows_emit h.folds (knows_fresh p q)⟩,rfl⟩

lemma floor : floorQ ≤ cord p q := by
  rw [Em.le_def,h.state]
  exact plait_low _ h.ge

lemma sees {v : X → Stack p l R} :
    Sees (cord p q) x v ↔ Knows p q x v := by
  refine ⟨fun k i => ?_, fun k => by rw [Sees,h.state]; exact knows_emit h.folds k⟩
  have u : Knows p q (x ⊗ₑ (cord p q).state) Prod.snd := by
    rw [h.state]; exact fun j => (knows_fresh p q j).snd x
  have w : Knows p q (x ⊗ₑ (cord p q).state) (fun j => j.2 + v j.1) :=
    fun j => k.feed (u j)
  apply (sees_fst (y := (cord p q).state)).mp
  simpa only [Pi.sub_apply,add_sub_cancel_left] using (h.folds _ w u).2 i

lemma read {M : Model B} {v : Ω → Stack p l R} :
    M.Read (cord p q) v ↔ ∀ i, M.Read (q i) (fun j => (v j).coeff i) := by
  constructor
  · intro k i
    exact k.yields (k.cyl.map (fun x : Stack p l R => x.coeff i)) fun _ u => h.sees.mp u i
  · intro k
    have c : Cyl v :=
      (ReadsOnly.pi (F := fun j => (v j).coeff) (fun i => (k i).cyl)).reflect
        (Stack.equiv p l).injective
    exact Model.Has.conclude (fun i => test (q i) (fun j => (v j).coeff i)) k c
      (fun _ u => h.sees.mpr u)

lemma grade (i) : front (cord p q) i = q i := by
  classical
  apply eq_by
  intro M a
  rw [read_front]
  constructor
  · rintro ⟨_,k,t⟩
    rw [← funext (fun j => (lead_iff.mp (t j)).2)]
    exact h.read.mp k i
  · intro k
    refine ⟨fun j => Stack.mk p (fun z => if z = i then a j else 0), h.read.mpr ?_, ?_⟩
    · intro z
      simp only [Stack.coeff_mk]
      by_cases h : z = i
      · subst z; simpa using k
      · simp only [ite_eq_right h]
        exact M.read_const _ _
    · simp only [lead_iff,Stack.coeff_mk]
      exact fun _ => ⟨fun _ a => ite_eq_right a.ne,ite_eq_left trivial⟩

end Weave
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
