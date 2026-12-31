module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.EmSees
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Splicing readers by a linear map

The port of a splice listens for sums x+f(y) of values audible at two
given probes r,s. The kernel listens for s and additionally wants
f(y) audible at r. Along with rank conservation this gives a nice
calculus, particularly useful for strict-filtration arguments.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN ALab

variable {G : Geo finiteKit} {A C : AL} {X : L}

def wireGate (A C : AL) (e : A ≃+ C) : Lab.Gate A.lab C.lab :=
  ⟨e.toEquiv, True.intro⟩

def rewire (C : AL) (e : A ≃+ C) (r : Em G A) : Em G C where
  state := push (wireGate A C e) r.state
  capped := r.capped.push_add _ _ (map_add e)
  emits := r.emits.transport C (.id _) _ _ (fun _ _ => map_add e _ _)

lemma sees_rewire (C : AL) (e : A ≃+ C) (r : Em G A)
    (x : State G X) (g : X → C) :
    Sees (rewire C e r) x g ↔ Sees r x (fun a => e.symm (g a)) := by
  have h := disp_transport A C ⟨fun a => e.symm (g a),True.intro⟩
    ⟨g,True.intro⟩ (.refl X) (wireGate A C e) (fun a b => by
      change e (b + e.symm (g a)) = e b + g a
      rw [map_add, e.apply_symm_apply]) x r.state
  rw [push_refl] at h
  rw [sees_iff,sees_iff]
  exact eq_iff_eq_cancel_right.mpr h

/-- In coordinates (a,c), splice reads a−f(c) at r, c at s. -/
def addGate (A C : AL) (f : C →+ A) : A.prod C ≃+ A.prod C where
  toFun z := (z.1 + f z.2,z.2)
  invFun z := (z.1 - f z.2,z.2)
  left_inv z := Prod.ext (add_sub_cancel_right ..) rfl
  right_inv z := Prod.ext (sub_add_cancel ..) rfl
  map_add' x y := by
    refine Prod.ext ?_ rfl
    change x.1 + y.1 + f (x.2 + y.2) = x.1 + f x.2 + (y.1 + f y.2)
    rw [map_add,add_add_add_comm]

def splice (r : Em G A) (s : Em G C) (f : C →+ A) : Em G (A.prod C) :=
  rewire _ (addGate A C f) (r.pair s)

variable (r : Em G A) (s : Em G C) (f : C →+ A)

lemma sees_splice (x : State G X) (g : X → A.prod C) :
    Sees (splice r s f) x g ↔
      Sees r x (fun a => (g a).1 - f (g a).2) ∧ Sees s x (fun a => (g a).2) := by
  rw [splice, sees_rewire, sees_pair_iff]
  rfl

lemma splice_mono {r r' : Em G A} {s s' : Em G C}
    (hr : r ≤ r') (hs : s ≤ s') : splice r s f ≤ splice r' s' f := by
  obtain ⟨h,k⟩ := (sees_splice _ _ _ _ _).mp (Sees.self (splice r' s' f))
  exact (sees_splice r s f (splice r' s' f).state id).mpr ⟨h.mono hr,k.mono hs⟩

lemma splice_c (a) :
    splice (Em.c G A a) (Em.c G C a) f = Em.c G _ a := by
  apply Em.ext
  rw [splice, Em.pair_c]
  exact push_anchor ..

variable [EmCore G]

/-- Listens for sums. -/
def listen (r : Em G A) (s : Em G C) (f : C →+ A) : Em G A :=
  (splice r s f).quot (.split A C)

/-- Joint test. -/
def both (r : Em G A) (s : Em G C) (f : C →+ A) : Em G C :=
  (splice r s f).ker (.split A C)

lemma rk_listen_add :
    rk (listen r s f) + rk (both r s f) = rk r + rk s := by
  rw [listen,both,Em.rk_quot_add_ker,← Em.rk_pair]
  exact lon_push ..

lemma sees_both (x : State G X) (g : X → C) :
    Sees (both r s f) x g ↔ Sees r x (fun a => f (g a)) ∧ Sees s x g := by
  rw [Sees,both, Em.emit_ker_iff]
  change Sees (splice r s f) x (fun a => (0,g a)) ↔ _
  rw [sees_splice]
  simp only [zero_sub, sees_iff, miss_neg]

lemma sees_listen {x : State G X} {g : X → A} {v : X → C}
    (h : Sees r x (fun a => g a - f (v a))) (k : Sees s x v) :
    Sees (listen r s f) x g :=
  ((sees_splice r s f x (fun a => (g a,v a))).mpr ⟨h,k⟩).emit.trans
    ((splice r s f).emit_quot (.split A C))

lemma le_listen (p : Em G A) :
    p ≤ listen r s f ↔ p ≤ r ∧ Sees p s.state f := by
  constructor
  · intro hp
    constructor
    · have h : Sees r r.state (fun a => a - f 0) := by
        simp_rw [map_zero, sub_zero]; exact Sees.self r
      exact (sees_listen r s f (x := r.state) (g := id) (v := fun _ => 0) h (Sees.const ..)).mono hp
    · refine (sees_listen r s f (g := f) ?_ (Sees.self s)).mono hp
      simp only [id_eq,sub_self]
      exact Sees.const ..
  · rintro ⟨hr,hs⟩
    rw [listen, Em.le_quot]
    obtain ⟨h,k⟩ := (sees_splice _ _ _ _ _).mp (Sees.self (splice r s f))
    have z := (h.mono hr).add (k.comp f hs)
    simp_rw [sub_add_cancel] at z
    exact z

lemma listen_id (r s : Em G A) :
    listen r s (AddMonoidHom.id A) = r ⊓ s := by
  apply eq_of_forall_le_iff
  intro p
  rw [le_listen, le_inf_iff]
  rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.MT

