module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Hear
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.OpticAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Separate

/-!
# Semantic logic internal to the stacks proofs

Axiomatic interface `[Basis B]`. In particular semantics against all
models faithfully detects order.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

class Basis (B : Bank) : Prop where
  ok : B.OK
  core : EmCore B.geo
  finite : FiniteAPI B.geo

attribute [scoped instance] Basis.ok Basis.core Basis.finite

variable {B : Bank} {A C : AL} [Basis B]

lemma by_read (p : Em B.geo A) (q : Em B.geo C) (g : A → C)
    (h : ∀ M : Model B, ∀ x, M.Read p x → M.Read q (fun a => g (x a))) :
    Sees q p.state g := by
  obtain ⟨_,_,hc⟩ := p.capped
  obtain ⟨M,f,-,H⟩ := separate (B := B) (A := A) (fun _ e => hc.low.comp _ e)
  exact (H _ _ _).mp (h M f ((H _ _ id).mpr (Sees.self p)))

lemma le_by {p q : Em B.geo A}
    (h : ∀ M : Model B, ∀ x, M.Read q x → M.Read p x) : p ≤ q :=
  by_read q p id h

lemma eq_by {p q : Em B.geo A}
    (h : ∀ M : Model B, ∀ x, M.Read p x ↔ M.Read q x) : p = q :=
  le_antisymm (le_by fun M x => (h M x).mpr) (le_by fun M x => (h M x).mp)

def floorQ : Em B.geo A := Em.c B.geo A 0

def pull (r : Em B.geo A) (C : AL) (f : C →+ A) : Em B.geo C :=
  both r floorQ f

lemma read_pull {M : Model B} {r : Em B.geo A} {f : C →+ A} {x} :
    M.Read (pull r C f) x ↔ M.Read floorQ x ∧ M.Read r (fun a => f (x a)) :=
  Model.read_both.trans and_comm

lemma pulls_iff {r : Em B.geo A} {f : C →+ A} {q} :
    Pulls q r f ↔ q = pull r C f := by
  have h : Pulls (pull r C f) r f :=
    fun _ x v => (sees_both _ _ _ x v).trans and_comm
  refine ⟨fun k => le_antisymm ?_ ?_, fun e => e.symm ▸ h⟩
  · exact (k (pull r C f).state id).mpr ((h (pull r C f).state id).mp (Sees.self _))
  · exact (h q.state id).mpr ((k q.state id).mp (Sees.self _))

lemma floor_listen {r : Em B.geo A} {s : Em B.geo C}
    (hr : floorQ ≤ r) (hs : floorQ ≤ s) (f : C →+ A) : floorQ ≤ listen r s f :=
  (le_listen _ _ _ _).mpr ⟨hr, by_read _ _ _ fun _ _ h => (h.mono hs).anchor_post _ _⟩

lemma pull_ge (r : Em B.geo A) (C : AL) (f : C →+ A) : floorQ ≤ pull r C f :=
  le_by fun _ _ h => (read_pull.mp h).1

lemma rk_floor : rk (floorQ : Em B.geo A) = 0 := by simp [floorQ]

lemma rk_pull {r : Em B.geo A} (h : floorQ ≤ r) (C : AL) (f : C →+ A) :
    rk (pull r C f) ≤ rk r := by
  simpa [rk_listen_add,pull,rk_floor] using
    add_le_add_left (rk_strictMono.monotone (floor_listen h le_rfl f)) (rk (pull r C f))


/-- The sum of read subgroups under a linear map. -/
def hear (M : Model B) (r : Em B.geo A) : AddSubgroup (Ω → A) where
  carrier := {x | M.Read r x}
  zero_mem' := M.read_const _ _
  add_mem' := Model.Read.add
  neg_mem' := Model.Read.neg

def piHom {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y) :
    (Ω → X) →+ (Ω → Y) where
  toFun x := fun i => f (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

variable (M : Model B)

lemma hear_listen (r : Em B.geo A) (s : Em B.geo C) (f : C →+ A) :
    hear M (listen r s f) = hear M r ⊔ (hear M s).map (piHom f) := by
  ext x
  rw [AddSubgroup.mem_sup]
  refine Model.read_listen.trans ⟨fun ⟨y,h,k⟩ => ⟨_,h,_,⟨_,k,rfl⟩,sub_add_cancel x (piHom f y)⟩,?_⟩
  rintro ⟨a,h,_,⟨b,k,rfl⟩,rfl⟩
  refine ⟨b,?_,k⟩
  change a + piHom f b - piHom f b ∈ hear M r
  rwa [add_sub_cancel_right]


/-- Push readings down a surjection. -/
lemma push_down (r : Em B.geo A) (C : AL) (f : A →+ C) (hf : Function.Surjective f) :
    ∃ s : Em B.geo C, ∀ m x, Model.Read m s x ↔ ∃ y, m.Read r y ∧ x = fun a => f (y a) := by
  obtain ⟨-,b,-,-,hr⟩ := r.bounded
  choose g hg using hf
  refine ⟨listen (Em.c B.geo C b) r f,fun m x => Model.read_listen.trans ?_⟩
  constructor
  · rintro ⟨y,a,h⟩
    refine ⟨_, ((a.anchor_post A g).mono hr).add h, funext fun i => ?_⟩
    rw [map_add,hg,sub_add_cancel]
  · rintro ⟨y,h,rfl⟩
    refine ⟨_,?_,h⟩
    simp_rw [sub_self]; exact m.read_const _ _

lemma em_eq_of_rk {r s : Em B.geo A} (h : r ≤ s) (k : rk s ≤ rk r) : r = s :=
  h.eq_or_lt.resolve_right fun l => k.not_gt (rk_strictMono l)

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
