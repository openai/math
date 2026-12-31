module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip.Cold

/-!
# Actor compatibility on joined matrices

If the two base tags around exchange form a regular pair, old and new vertices
joined, then actor changes among old vertices correspond bijectively to actor
changes among new vertices (they correspond iff `Rivets`). Moreover, even
without regularity, these incidences imply square coherence.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile
open Exchange Step

variable {n : ℕ} {E : Type} {P : Profile n E}
  {A : Type} [CommRing A] {tag : P.Panel → A}
  {u : P.Actors tag} {x x' : P.VertexData A}
  (F : Gauge n E A →* Gauge n E A)

namespace Actors

/-- Outgoing change at the vertex. -/
def onset (u : P.Actors tag) : P.Vertex → Gauge n E A :=
  (outgoing u).beam

@[simp] lemma onset_last : u.onset (Fin.last _) = u.close := by
  rw [onset,VertexData.beam_last]; rfl

@[simp] lemma onset_cast (j : P.Leg) :
    u.onset j.castSucc = (u.edge (.inl j)).src := by
  rw [onset,VertexData.beam_cast]; rfl

def AtBeam (u : P.Actors tag) (x x' : P.VertexData A) (k : P.Vertex) : Prop :=
  left F k u * x.beam k = x'.beam k * u.onset k

lemma act_iff_beam :
    act F u x = x' ↔
    (∀ k, AtBeam F u x x' k) ∧
    (∀ j, x.before (.inr j) = x'.before (.inr j) * (u.edge (.inr j)).src) := by
  constructor
  · rintro rfl
    constructor
    · intro k; unfold AtBeam
      cases k using Fin.lastCases
      · simp [last_act]
      · simp [before_act, prev]
    · simp [before_act,prev]

  · rintro ⟨h,g⟩
    refine VertexData.ext ?_ ?_
    · rintro (j|j)
      · simpa [AtBeam,before_act,prev,mul_inv_eq_iff_eq_mul] using h j.castSucc
      · rw [before_act,prev,g]; simp
    · simpa [AtBeam,last_act,mul_inv_eq_iff_eq_mul] using h (Fin.last _)
end Actors

open Actors

variable {t : P.Tip} {a : TipData n E} (h : t.info = some a)
  {tag' : t.dst.Panel → A}
  {y y' : t.dst.VertexData A} {v : t.dst.Actors tag'}

namespace Tip

lemma Rivets.left_eq (r : t.Rivets u v) {k : P.Vertex}
    (hk : ∀ a, t.info = some a → k.val ≠ a.pre.length+1 ∧ k.val ≠ a.pre.length+2) :
    left F k u = left F (t.vertex k) v := by
  cases k using Fin.cases with
  | zero => simp [vertex_zero,r.close]
  | succ j =>
    have c : t.Cool j := fun a h =>
      ⟨fun e => (hk a h).1 (congrArg Nat.succ e),
       fun e => (hk a h).2 (congrArg Nat.succ e)⟩
    rw [c.dst,left_succ,left_succ]
    exact congrArg Prod.snd (r.cool _ c)

lemma Rivets.onset_eq (r : t.Rivets u v) {k : P.Vertex} (c : t.Cool k) :
    u.onset k = v.onset (t.vertex k) := by
  cases k using Fin.lastCases with
  | last => rw [vertex_last,onset_last,onset_last,r.close]
  | cast j =>
    have c : t.Cool j := c
    rw [c.src,onset_cast,onset_cast]
    exact congrArg Prod.fst (r.cool _ c)

/-- Relative action on new triple: these three equations, with old action,
are the four equations of square coherence. -/
structure Syncs (h : t.info = some a) (d d' : Square n E A)
    (u : P.Actors tag) (v : t.dst.Actors tag') : Prop where
  left :
    (u.edge (.inl (t.fst h))).src * d.a =
    d'.a * (v.edge (.inl (t.symm.fst (t.symm_some h)))).src
  mid :
    (v.edge (.inl (t.symm.fst (t.symm_some h)))).dst * d.b =
    d'.b * (v.edge (.inl (t.symm.snd (t.symm_some h)))).src
  right :
    (v.edge (.inl (t.symm.snd (t.symm_some h)))).dst * d.c =
    d'.c * (u.edge (.inl (t.snd h))).dst

private lemma link_left {G : Type*} [Group G] {l x x' u v y y' : G}
    (e : l*x=x'*u) : l*y=y'*v ↔ u*(x⁻¹*y)=(x'⁻¹*y')*v := by
  conv_rhs => rw [← mul_right_inj x', ← mul_assoc, ← e]
  simp [mul_assoc]

private lemma link_right {G : Type*} [Group G] {l x x' u v y y' : G}
    (e : u*x=x'*l) : v*y=y'*l ↔ v*(y*x⁻¹)=(y'*x'⁻¹)*u := by
  conv_rhs => rw [← mul_left_inj x,mul_assoc _ u,e]
  simp [mul_assoc]

private lemma mid_iff (h : t.info = some a) :
    AtBeam F u x x' (t.snd h).castSucc ↔
      (u.edge (.inl (t.fst h))).dst * x.before (.inl (t.snd h)) =
      x'.before (.inl (t.snd h)) * (u.edge (.inl (t.snd h))).src := by
  rw [AtBeam,VertexData.beam_cast,VertexData.beam_cast,onset_cast]
  erw [left_succ F u (t.fst h)]

private lemma sync_iff (hu : act F u x = x') (r : t.Rivets u v) :
    Syncs h (t.square h x y) (t.square h x' y') u v ↔
      AtBeam F v y y' (t.vertex (t.fst h).castSucc) ∧
      AtBeam F v y y' (t.vertex (t.snd h).castSucc) ∧
      AtBeam F v y y' (t.vertex (t.snd h).succ) := by
  let i := t.symm.fst (t.symm_some h)
  let j := t.symm.snd (t.symm_some h)
  have L := ((act_iff_beam F).mp hu).1 (t.fst h).castSucc
  have R := ((act_iff_beam F).mp hu).1 (t.snd h).succ
  rw [AtBeam,r.left_eq F (by simp [h,fst]),
    VertexData.beam_cast,VertexData.beam_cast,onset_cast] at L
  rw [AtBeam,r.onset_eq (by simp [Cool,h,snd]; omega),left_succ] at R
  rw [show t.vertex (t.fst h).castSucc = i.castSucc from rfl,
      show t.vertex (t.snd h).castSucc = j.castSucc from rfl,
      show t.vertex (t.snd h).succ = j.succ from rfl] at *

  rw [mid_iff F (t.symm_some h),AtBeam,VertexData.beam_cast,VertexData.beam_cast,onset_cast,
      AtBeam,left_succ,link_left L,link_right R]
  exact ⟨fun q => ⟨q.left,q.mid,q.right⟩,fun ⟨l,m,r⟩ => ⟨l,m,r⟩⟩

lemma Rivets.act_iff (r : t.Rivets u v)
    (j : t.Joins tag x y) (j' : t.Joins tag x' y')
    (hu : act F u x = x') :
    act F v y = y' ↔
      ∀ a (h : t.info = some a), Syncs h (t.square h x y) (t.square h x' y') u v := by
  simp_rw [act_iff_beam, sync_iff F _ hu r]
  refine ⟨fun ⟨g,_⟩ _ _ => ⟨g _,g _,g _⟩, fun g => ?_⟩
  obtain ⟨hu,ha⟩ := (act_iff_beam F).mp hu
  refine ⟨(t.vertex.surjective.forall).mpr ?_, ?_⟩
  · refine t.cold_induction (fun a h => (g a h).1) (fun a h => (g a h).2.1)
      (fun a h => (g a h).2.2) ?_
    intro k c
    have e := hu k
    rwa [AtBeam,j.cold k c,j'.cold k c,r.onset_eq c.cool,
      r.left_eq F (fun a h => (c a h).2)] at e
  · intro i
    have e := ha i
    rw [j.aux,j'.aux] at e
    refine e.trans (congrArg (_ * ·) ?_)
    exact congrArg Prod.fst (r.aux _)

/-- Edge transport preserving underlying gauges. -/
def adjust {s w : Step n E} {α β : A} (e : s = w) (f : α = β)
    (p : s.Edge α) : w.Edge β :=
  ⟨p.1, by subst w β; exact p.2⟩

lemma adjust_val {s w : Step n E} {α β : A} (e : s = w) (f : α = β)
    (p : s.Edge α) : (adjust e f p).val = p.val := by subst w β; rfl

lemma adjust_src {s w : Step n E} {α β : A} (e : s = w) (f : α = β)
    (p : s.Edge α) : (adjust e f p).src = p.src := by subst w β; rfl
lemma adjust_dst {s w : Step n E} {α β : A} (e : s = w) (f : α = β)
    (p : s.Edge α) : (adjust e f p).dst = p.dst := by subst w β; rfl

def leftEdge (h : t.info = some a) (u : P.Actors tag) :
    a.x.Edge (tag (.inl (t.fst h))) :=
  adjust (t.word_fst h) rfl (u.edge (.inl (t.fst h)))

def rightEdge (h : t.info = some a) (u : P.Actors tag) :
    a.y.Edge (tag (.inl (t.snd h))) :=
  adjust (t.word_snd h) rfl (u.edge (.inl (t.snd h)))

variable (ht : ∀ k, tag k = tag' (t.panel k))

omit [CommRing A] in
include ht in
lemma lt_tag :
    tag' (.inl (t.symm.fst (t.symm_some h))) = tag (.inl (t.snd h)) := by
  rw [ht, ← t.leg_snd h]
  rfl
omit [CommRing A] in
include ht in
lemma rt_tag :
    tag' (.inl (t.symm.snd (t.symm_some h))) = tag (.inl (t.fst h)) := by
  rw [ht, ← t.leg_fst h]
  rfl

def newLeft (v : t.dst.Actors tag') : a.y.Edge (tag (.inl (t.snd h))) :=
  adjust rfl (lt_tag h ht) (leftEdge (t.symm_some h) v)
def newRight (v : t.dst.Actors tag') : a.x.Edge (tag (.inl (t.fst h))) :=
  adjust rfl (rt_tag h ht) (rightEdge (t.symm_some h) v)

set_option backward.isDefEq.respectTransparency.types false in
lemma Rivets.coheres (r : t.Rivets u v) (hu : act F u x = x') (hv : act F v y = y') :
    (t.square h x y).Coheres (t.square h x' y') (leftEdge h u) (rightEdge h u)
      (newLeft h ht v) (newRight h ht v) := by
  have P := ((act_iff_beam F).mp hv).1
  have g := (sync_iff F h hu r).mpr ⟨P _,P _,P _⟩
  unfold newLeft newRight leftEdge rightEdge
  constructor <;> simp only [adjust_src,adjust_dst]
  · exact (mid_iff F h).mp (((act_iff_beam F).mp hu).1 _)
  · exact g.left
  · exact g.mid
  · exact g.right

include ht in
lemma raw_rivets (u : P.Actors tag) : ∃ v, t.Rivets u (v : t.dst.Actors tag') := by
  have h' (i : t.dst.Leg) :
      tag (.inl (t.leg.symm i)) = tag' (.inl i) := by
    rw [ht]
    exact congrArg (fun j => tag' (.inl j)) (t.leg.apply_symm_apply _)
  let e (i : t.dst.Leg) :=
    adjust (show P.word.get (t.leg.symm i) = t.dst.word.get i from
      (t.word_leg _).symm.trans (congrArg t.dst.word.get (t.leg.apply_symm_apply i))) (h' i) (u.edge (.inl (t.leg.symm i)))
  let v : t.dst.Actors tag' := ⟨Sum.rec e
    (fun i => adjust rfl (ht (.inr i)) (u.edge (.inr i))),u.close⟩
  refine ⟨v, ?_, ?_, rfl⟩
  · intro i _
    let f : P.Leg → Gauge n E A × Gauge n E A := fun j => (u.edge (.inl j)).val
    have eq : (v.edge (.inl (t.leg i))).val = (e (t.leg i)).val := rfl
    have eq2 : (e (t.leg i)).val = f (t.leg.symm (t.leg i)) := by unfold e; erw [adjust_val]
    rw [eq,eq2]
    exact congrArg f (t.leg.symm_apply_apply _).symm
  · intro i
    have eq : v.edge (.inr i) = adjust rfl (ht (.inr i)) (u.edge (.inr i)) := rfl
    rw [eq,adjust_val]

set_option backward.isDefEq.respectTransparency.types false in
lemma patch_rivets (u : P.Actors tag)
    (L : a.y.Edge (tag (.inl (t.snd h))))
    (R : a.x.Edge (tag (.inl (t.fst h)))) :
    ∃ v, t.Rivets u v ∧ newLeft h ht v = L ∧ newRight h ht v = R := by
  classical
  obtain ⟨v,r⟩ := raw_rivets ht u
  let i := t.symm.fst (t.symm_some h)
  let j := t.symm.snd (t.symm_some h)
  have li : t.dst.word.get i = a.y := t.symm.word_fst _
  have rj : t.dst.word.get j = a.x := t.symm.word_snd _
  let v' : t.dst.Actors tag' := ⟨Function.update
    (Function.update v.edge (.inl j) (adjust rj.symm (rt_tag h ht).symm R))
      (.inl i) (adjust li.symm (lt_tag h ht).symm L),v.close⟩
  have hi : v'.edge (.inl i) = adjust li.symm (lt_tag h ht).symm L :=
    Function.update_self ..
  have nei : (Sum.inl j : t.dst.Panel) ≠ .inl i :=
    fun e => t.symm.fst_ne_snd _ (Sum.inl.inj e).symm
  have hj : v'.edge (.inl j) = adjust rj.symm (rt_tag h ht).symm R :=
    (Function.update_of_ne nei ..).trans (Function.update_self ..)
  have off (k) (n : k ≠ .inl i) (m : k ≠ .inl j) : v'.edge k = v.edge k :=
    (Function.update_of_ne n ..).trans (Function.update_of_ne m ..)
  refine ⟨v', ⟨?_,?_,r.close⟩, ?_, ?_⟩
  · intro k c
    have ⟨e,f⟩ := c a h
    rw [off]
    · exact r.cool k c
    · exact fun eq => e (c.val.symm.trans (congrArg Fin.val (Sum.inl.inj eq)))
    · exact fun eq => f (c.val.symm.trans (congrArg Fin.val (Sum.inl.inj eq)))
  · intro k
    rw [off _ (by simp) (by simp)]
    exact r.aux k
  · exact Subtype.ext (by rw [newLeft,leftEdge,hi,adjust_val,adjust_val,adjust_val])
  · exact Subtype.ext (by rw [newRight,rightEdge,hj,adjust_val,adjust_val,adjust_val])

set_option backward.isDefEq.respectTransparency.types false in
private lemma of_coheres
    (hs : (t.square h x y).Coheres (t.square h x' y') (leftEdge h u) (rightEdge h u)
      (newLeft h ht v) (newRight h ht v)) :
    Syncs h (t.square h x y) (t.square h x' y') u v := by
  unfold newLeft newRight leftEdge rightEdge at hs
  rcases hs with ⟨-,l,m,r⟩
  simp only [adjust_src,adjust_dst] at l m r
  exact ⟨l,m,r⟩

include ht

omit ht in
lemma governs (hu : act F u x = x') (y y' : t.dst.VertexData A) :
    (leftEdge h u).dst * (t.square h x y).g =
      (t.square h x' y').g * (rightEdge h u).src := by
  erw [leftEdge,rightEdge,adjust_src,adjust_dst]
  exact (mid_iff F h).mp (((act_iff_beam F).mp hu).1 _)

lemma exists_rivets_of (j : t.Joins tag x y) (j' : t.Joins tag x' y')
    (hu : act F u x = x')
    (hot : ∀ a (h : t.info = some a), ∃ L R,
      (t.square h x y).Coheres (t.square h x' y') (leftEdge h u) (rightEdge h u) L R) :
    ∃ v : t.dst.Actors tag', t.Rivets u v ∧ act F v y = y' := by
  cases h : t.info with
  | none =>
    obtain ⟨v,r⟩ := raw_rivets ht u
    exact ⟨v, r, (r.act_iff F j j' hu).mpr (by simp [h])⟩
  | some a =>
    obtain ⟨L,R,e⟩ := hot a h
    obtain ⟨v,r,rfl,rfl⟩ := patch_rivets h ht u L R
    refine ⟨v,r,(r.act_iff F j j' hu).mpr ?_⟩
    intro b f
    obtain rfl : a = b := Option.some.inj (h.symm.trans f)
    exact of_coheres h ht e

set_option backward.isDefEq.respectTransparency.types false in
lemma Rivets.rigid {w : t.dst.Actors tag'}
    (hv : t.Rivets u v) (hw : t.Rivets u w)
    (same : ∀ a (h : t.info = some a),
      newLeft h ht v = newLeft h ht w ∧ newRight h ht v = newRight h ht w) :
    v = w := by
  suffices ∀ k, v.edge (.inl k) = w.edge (.inl k) from
    Actors.ext (Sum.rec this
      (fun i => Subtype.ext ((hv.aux i).symm.trans (hw.aux i))))
      (hv.close.symm.trans hw.close)
  have hot (a) (h : t.info = some a) :
      v.edge (.inl (t.leg (t.fst h))) = w.edge (.inl (t.leg (t.fst h))) ∧
      v.edge (.inl (t.leg (t.snd h))) = w.edge (.inl (t.leg (t.snd h))) := by
    obtain ⟨l,r⟩ := same a h
    have l' := congrArg Subtype.val l
    have r' := congrArg Subtype.val r
    simp only [newLeft,leftEdge,adjust_val] at l'
    simp only [newRight,rightEdge,adjust_val] at r'
    rw [leg_fst,leg_snd]
    exact ⟨Subtype.ext r',Subtype.ext l'⟩
  exact t.leg.surjective.forall.mpr (t.cool_induction (fun a h => (hot a h).1)
    (fun a h => (hot a h).2)
    (fun i c => Subtype.ext ((hv.cool i c).symm.trans (hw.cool i c))))


variable
  (reg : ∀ a (h : t.info = some a), PairReg (tag (.inl (t.fst h))) (tag (.inl (t.snd h))))
include reg

lemma exists_rivets (j : t.Joins tag x y) (j' : t.Joins tag x' y')
    (hu : act F u x = x') :
    ∃ v : t.dst.Actors tag', t.Rivets u v ∧ act F v y = y' :=
  exists_rivets_of F ht j j' hu fun a h =>
    exists_coheres (reg a h) (j.valid h) (j'.valid h) (governs F h hu y y')

lemma unique_rivets (hu : act F u x = x')
    {w : t.dst.Actors tag'}
    (hv : t.Rivets u v) (hw : t.Rivets u w)
    (gv : act F v y = y') (gw : act F w y = y') : v = w :=
  hv.rigid ht hw fun a h => unique_coheres (reg a h)
    (hv.coheres F h ht hu gv) (hw.coheres F h ht hu gw)

end Tip

end OAI.NumberTheory.Langlands.LatticeModifications.Profile
