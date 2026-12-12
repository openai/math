module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformHSpec
import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformHExtract
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Extension.Well
import Mathlib.Order.Zorn

/-!
# Henselian coordinates: reduction to spherical case
-/

noncomputable section

/-!
# A maximal field inside a saturated field

Given an algebraically closed valued field and an algebraically
closed extension satisfying a saturation condition for balls indexed
by elements of the base field and of radii their values, take a maximal
intermediate field subject to having the value group of the base.
It is algebraically closed and spherically complete.
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H

open Polynomial

variable {Ω Γ : Type} [Field Ω] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation Ω Γ} {K L : Subfield Ω}

def BallSat (v : Valuation Ω Γ) (K B : Subfield Ω) : Prop :=
  ∀ (valid : K → Prop) (c : K → Ω), (∀ a, c a ∈ B) →
    (∀ a b, valid a → valid b → v (c a - c b) < max (v a) (v b)) →
    ∃ x ∈ B, ∀ a, valid a → v (x - c a) < v a

lemma BallSat.exists_spherical [IsAlgClosed Ω] [IsAlgClosed K]
    {B : Subfield Ω} [IsAlgClosed B] (sat : BallSat v K B) (h : K ≤ B) :
    ∃ L : Subfield Ω, K ≤ L ∧ L ≤ B ∧ IsAlgClosed L ∧ Spherical v L := by
  classical
  let s := {L : Subfield Ω | L ≤ B ∧ ∀ x ∈ L, Value v K (v x)}
  have hk : K ∈ s := ⟨h, fun _ hx => Value.of_mem hx⟩
  have zorn : ∃ L, K ≤ L ∧ Maximal (· ∈ s) L := by
    refine zorn_le_nonempty₀ s ?_ K hk
    intro c hc chain y hy
    have : Nonempty c := ⟨⟨y,hy⟩⟩
    refine ⟨⨆ z : c, z.val, ⟨iSup_le fun z => (hc z.property).1, fun x hx => ?_⟩,
      fun z hz => le_iSup (α := Subfield Ω) Subtype.val ⟨z,hz⟩⟩
    obtain ⟨z,hz⟩ :=
      (Subfield.mem_iSup_of_directed chain.directedOn.directed_val).mp hx
    exact (hc z.property).2 x hz
  obtain ⟨L,hK,⟨hL,val⟩,mx⟩ := zorn
  have : IsAlgClosed L := by
    have e : acl L = L := by
      refine le_antisymm (mx ⟨(acl_mono hL).trans (acl_eq _).le,fun x hx => ?_⟩ le_acl) le_acl
      obtain ⟨n,hn,y,hy,he⟩ := Value.of_acl (v := v) hx
      exact Value.root (he ▸ val y hy) hn
    rw [← e]
    infer_instance
  refine ⟨L,hK,hL,this, ?_⟩
  intro ι c r hc he
  by_contra! none
  obtain ⟨i₀,_⟩ := none 0 (zero_mem L)
  let valid (a : K) := ∃ i, r i < v a
  let j (a : K) := if h : valid a then h.choose else i₀
  have hj (a : K) (ha : valid a) : r (j a) < v a := by
    rw [show j a = ha.choose from dite_eq_left ha]
    exact ha.choose_spec
  obtain ⟨x,hx,hx'⟩ := sat valid (fun a => c (j a)) (fun _ => hL (hc _))
    (fun a b ha hb => lt_of_le_of_lt (he ..)
      (max_lt ((hj a ha).trans_le (le_max_left ..)) ((hj b hb).trans_le (le_max_right ..))))
  have dist (b : Ω) (hb : b ∈ L) : Value v K (v (x-b)) ∧ 0 < v (x-b) := by
    obtain ⟨i,hi⟩ := none b hb
    rw [v.map_sub_swap] at hi
    obtain ⟨a,ha,e⟩ := val _ (sub_mem (hc i) hb)
    let t : K := ⟨a,ha⟩
    have hi' : r i < v t := hi.trans_eq e.symm
    have hv : valid t := ⟨i,hi'⟩
    have d : v (x - c i) < v (c i - b) := by
      rw [← sub_add_sub_cancel x (c (j t)), ← e]
      exact (v.map_add ..).trans_lt (max_lt (hx' t hv)
        ((he ..).trans_lt (max_lt (hj t hv) hi')))
    rw [← sub_add_sub_cancel x (c i), v.map_add_of_distinct_val d.ne, max_eq_right d.le]
    exact ⟨⟨a,ha,e⟩,zero_le.trans_lt hi⟩
  have ok : adj L x ∈ s := by
    refine ⟨adj_le hL hx,factor_adj _ _ val (fun b hb => (dist b hb).1) ?_ ?_⟩
    · intro f g hf hg
      rw [map_mul]
      exact hf.mul hg
    · intro f hf
      rw [v.map_inv]
      exact hf.inv
  simpa using (dist x ((mx ok le_adj) (mem_adj L x))).2

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H

/-!
# Tower of ultrafilters

A saturation trick. We want to realize compatible systems of constraints
indexed by `D` in an ultrapower, with parameters allowed to vary (they
may themselves arise as previous realizations).

Use iterated ultrapowers along a well-order of cofinality larger than `D`.
For convenience keep a single index set, a product of `Finset D`
over all the slots. Construct the tower from left to right: when adding
a new slot, its sample is taken in the *outer* filter. Thus once all
parameters of a problem occur before a slot, and at each finite set we
can make the constraints hold eventually, we may diagonalize over
finite sets using the new slot to make each constraint hold eventually.
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H.Tower

open Filter

variable {D J : Type} [LinearOrder J]

abbrev Idx (D J : Type) := J → Finset D

def Before {α : Type*} (j : J) (f : Idx D J → α) : Prop :=
  ∀ i i', (∀ k < j, i k = i' k) → f i = f i'

def Through {α : Type*} (j : J) (f : Idx D J → α) : Prop :=
  ∀ i i', (∀ k ≤ j, i k = i' k) → f i = f i'


def Fresh (U : Ultrafilter (Idx D J)) (j : J) : Prop :=
  ∀ p : Finset D → Idx D J → Prop, (∀ t, Before j (p t)) →
    (∀ᶠ t in atTop, ∀ᶠ i in U, p t i) → ∀ᶠ i in U, p (i j) i

private def Agree (j : J) (U V : Ultrafilter (Idx D J)) : Prop :=
  ∀ p : Idx D J → Prop, Through j p → ((∀ᶠ i in U, p i) ↔ ∀ᶠ i in V, p i)

private lemma fresh_of_agree {j : J} {U V : Ultrafilter (Idx D J)}
    (h : Fresh U j) (e : Agree j U V) : Fresh V j := by
  intro p hp g
  refine (e (fun i => p (i j) i) ?_).mp (h p hp (g.mono fun t ht => ?_))
  · intro i i' he
    dsimp only
    rw [he j le_rfl]
    exact hp _ _ _ fun k hk => he k hk.le
  · exact (e _ (fun i i' he => hp t i i' (fun k hk => he k hk.le))).mpr ht

private structure State (D J : Type) [LinearOrder J] where
  done : Set J
  U : Ultrafilter (Idx D J)
  down : ∀ j ∈ done, ∀ k < j, k ∈ done
  fresh : ∀ j ∈ done, Fresh U j

private instance : Preorder (State D J) where
  le x y := x.done ⊆ y.done ∧ ∀ j ∈ x.done, Agree j x.U y.U
  le_refl _ := ⟨le_rfl, fun _ _ _ _ => Iff.rfl⟩
  le_trans _ _ _ a b := ⟨a.1.trans b.1, fun j h p e => (a.2 j h p e).trans (b.2 j (a.1 h) p e)⟩
private lemma limit (s : Set (State D J)) (hs : IsChain (· ≤ ·) s) :
    ∃ z, ∀ x ∈ s, x ≤ z := by
  rcases s.eq_empty_or_nonempty with rfl|hne
  · exact ⟨⟨∅,pure (fun _ => ∅),by simp,by simp⟩, by simp⟩
  have : Nonempty s := hne.to_subtype
  have : IsDirectedOrder s := by
    exact ⟨hs.directedOn.directed_val⟩
  let l : Ultrafilter s := Ultrafilter.of atTop
  let U := l.bind (fun x => x.val.U)
  have agree (x : s) (j) (hj : j ∈ x.val.done) : Agree j x.val.U U := by
    intro p hp
    have e : ∀ᶠ y : s in l, (∀ᶠ i in x.val.U, p i) ↔ ∀ᶠ i in y.val.U, p i :=
      ((eventually_ge_atTop x).filter_mono (Ultrafilter.of_le _)).mono
        fun _ h => h.2 j hj p hp
    change _ ↔ ∀ᶠ y : s in l, ∀ᶠ i in y.val.U, p i
    exact eventually_const.symm.trans (eventually_congr e)
  refine ⟨⟨{j | ∃ x : s, j ∈ x.val.done}, U, ?_, ?_⟩, fun x hx =>
    ⟨fun _ hj => ⟨⟨x,hx⟩,hj⟩, agree ⟨x,hx⟩⟩⟩
  · rintro j ⟨x,hj⟩ k hk
    exact ⟨x,x.val.down j hj k hk⟩
  · rintro j ⟨x,hj⟩
    exact fresh_of_agree (x.val.fresh j hj) (agree x j hj)
lemma exists_fresh [WellFoundedLT J] :
    ∃ U : Ultrafilter (Idx D J), ∀ j, Fresh U j := by
  obtain ⟨x,hx⟩ := exists_maximal_of_chains_bounded (limit (D := D) (J := J)) le_trans
  refine ⟨x.U, fun j => x.fresh j ?_⟩
  refine wellFounded_lt.induction (C := fun j => j ∈ x.done) j ?_
  intro j ih
  by_contra hj
  let l : Ultrafilter (Finset D) := Ultrafilter.of atTop
  let V := l.bind fun t => x.U.map (fun i => Function.update i j t)
  have agree (p : Idx D J → Prop) (hp : Before j p) :
      (∀ᶠ i in x.U, p i) ↔ ∀ᶠ i in V, p i := by
    change _ ↔ ∀ᶠ t in l, ∀ᶠ i in x.U, p (Function.update i j t)
    simp_rw [show ∀ i t, p (Function.update i j t) = p i from fun i t =>
      hp _ _ (fun k hk => Function.update_of_ne hk.ne ..), eventually_const]
  have lt k (hk : k ∈ x.done) : k < j :=
    lt_of_le_of_ne (le_of_not_gt (fun e => hj (x.down k hk j e))) (by rintro rfl; contradiction)
  have a k (hk : k ∈ x.done) : Agree k x.U V :=
    fun p hp => agree p fun i i' he => hp i i' (fun m hm => he m (hm.trans_lt (lt k hk)))
  have fr : Fresh V j := by
    intro p hp e
    change ∀ᶠ t in l, ∀ᶠ i in x.U, p (Function.update i j t j) (Function.update i j t)
    simp_rw [Function.update_self, show ∀ t i, p t (Function.update i j t) = p t i from fun t i =>
      hp t _ _ (fun k hk => Function.update_of_ne hk.ne ..)]
    exact (e.filter_mono (Ultrafilter.of_le _)).mono fun t ht => (agree _ (hp t)).mpr ht
  have fs : ∀ k ∈ Set.Iic j, Fresh V k := by
    intro k hk
    rcases lt_or_eq_of_le (show k ≤ j from hk) with h|rfl
    · exact fresh_of_agree (x.fresh k (ih k h)) (a k (ih k h))
    · exact fr
  let y : State D J :=
    ⟨Set.Iic j, V, fun _ hk _ hm => le_trans hm.le hk, fs⟩
  exact hj ((hx y ⟨fun k hk => (lt k hk).le, a⟩).1 le_rfl)

private inductive Tree (D : Type)
 | leaf
 | node : (D → Tree D) → Tree D

private def child (x y : Tree D) :=
  ∃ f : D → Tree D, y = .node f ∧ x ∈ Set.range f

private theorem child_wf (D : Type) : WellFounded (child (D := D)) := by
  constructor
  intro t
  induction t with
  | leaf =>
    constructor
    rintro _ ⟨_,e,_⟩
    cases e
  | node f ih =>
    constructor
    rintro _ ⟨g,e,i,rfl⟩
    cases e
    exact ih i

lemma exists_long (D : Type) :
    ∃ (J : Type) (_ : LinearOrder J) (U : Ultrafilter (Idx D J)), Nonempty J ∧
      (∀ f : D → J, ∃ j, ∀ i, f i < j) ∧ (∀ j, Fresh U j) := by
  let : WellFounded (child (D := D)) := child_wf D
  let : LinearOrder (Tree D) := WellFounded.wellOrderExtension child
  let : WellFoundedLT (Tree D) := WellFounded.wellOrderExtension.wellFounded_lt child
  obtain ⟨U,hU⟩ := exists_fresh (D := D) (J := Tree D)
  refine ⟨_,_,U,⟨.leaf⟩,fun f => ⟨.node f,fun i => ?_⟩,hU⟩
  exact Prod.Lex.left _ _ (WellFounded.rank_lt_of_rel (r := child) ⟨f,rfl,i,rfl⟩)

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H.Tower

/-!
# Transfer of certificates from ultrapowers
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H

open Filter Polynomial

namespace Ultra

variable {I : Type}

variable {Ω Γ : Type} [Field Ω] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation Ω Γ} {K L : Subfield Ω}
variable (U : Ultrafilter I)

abbrev G (U : Ultrafilter I) (α : Type) := Germ U.toFilter α


lemma bot_germ (a : G U Γ) : 0 ≤ a := by
  induction a using Germ.inductionOn
  exact Germ.coe_le.mpr (Eventually.of_forall fun _ => zero_le)

@[implicit_reducible] def ord : LinearOrderedCommGroupWithZero (G U Γ) :=
  { (inferInstance : GroupWithZero (G U Γ)),
    (inferInstance : CommMonoid (G U Γ)),
    (inferInstance : LinearOrder (G U Γ)) with
    bot := 0
    bot_le := bot_germ U
    isBot_zero := bot_germ U
    mul_lt_mul_of_pos_left := by
      intro a ha b c h
      induction a using Germ.inductionOn
      induction b using Germ.inductionOn
      induction c using Germ.inductionOn
      exact Germ.coe_lt.mpr (((Germ.coe_lt.mp h).and (Germ.coe_lt.mp ha)).mono fun i e =>
        mul_lt_mul_of_pos_left e.1 e.2) }

attribute [local instance] ord
def Val (v : Valuation Ω Γ) : Valuation (G U Ω) (G U Γ) where
  toFun := Germ.map v
  map_zero' := Germ.coe_eq.mpr (Eventually.of_forall (fun _ => map_zero v))
  map_one' := Germ.coe_eq.mpr (Eventually.of_forall (fun _ => map_one v))
  map_mul' a b := by
    induction a using Germ.inductionOn
    induction b using Germ.inductionOn
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => map_mul v _ _)
  map_add_le_max' a b := by
    induction a using Germ.inductionOn
    induction b using Germ.inductionOn
    exact Germ.coe_le.mpr (Eventually.of_forall fun _ => v.map_add _ _)

abbrev liftU : (I → Ω) →+* G U Ω :=
  Germ.coeRingHom _

lemma lift_surj : Function.Surjective (liftU U (Ω := Ω)) :=
  fun a => Germ.inductionOn a (fun f => ⟨f,rfl⟩)

def diag : Ω →+* G U Ω :=
  (liftU U).comp (Pi.constRingHom _ _)

variable {U} {a b : I → Ω}

lemma eq_iff : liftU U a = liftU U b ↔ ∀ᶠ i in U, a i = b i := Germ.coe_eq

lemma int_iff : Val U v (liftU U a) ≤ 1 ↔ ∀ᶠ i in U, v (a i) ≤ 1 :=
  Germ.coe_le

lemma unit_iff : Val U v (liftU U a) = 1 ↔ ∀ᶠ i in U, v (a i) = 1 :=
  Germ.coe_eq
/-- If every finite set in a field is contained in the image of some
product ring of copies of an algebraically closed field, it too
is algebraically closed. -/
lemma closed_of_cover (K : Type) [Field K] [IsAlgClosed K]
    (cover : ∀ s : Set Ω, s.Finite →
      ∃ (I : Type) (g : (I → K) →+* Ω), s ⊆ Set.range g) :
    IsAlgClosed Ω := by
  classical
  refine IsAlgClosed.of_exists_root _ fun p hm hi => ?_
  obtain ⟨I,g,h⟩ := cover _ (Finset.finite_toSet (p.support.image p.coeff))
  have hp : p ∈ lifts g := by
    rw [lifts_iff_coeff_lifts]
    intro n
    by_cases e : p.coeff n = 0
    · exact ⟨0,by simp [e]⟩
    · exact h (Finset.mem_image_of_mem _ (mem_support_iff.mpr e))
  obtain ⟨q,eq,hd,hq⟩ := lifts_and_degree_eq_and_monic hp hm
  let e (i : I) : (I → K) →+* K := Pi.evalRingHom _ i
  choose a ha using fun i => IsAlgClosed.exists_root (q.map (e i))
    (by rw [hq.degree_map,hd]; exact hi.degree_pos.ne')
  have hz : q.eval a = 0 := by
    funext i
    exact (eval_map_apply (p := q) (e i) a).symm.trans (ha i)
  exact ⟨g a, by rw [← eq,eval_map_apply,hz,map_zero]⟩

lemma closed_germ (U : Ultrafilter I) [IsAlgClosed Ω] :
    IsAlgClosed (G U Ω) :=
  closed_of_cover Ω fun _ _ => ⟨I,liftU U,fun a _ => lift_surj U a⟩

/-- Subfield given by membership almost everywhere. -/
def internal (U : Ultrafilter I) (F : I → Subfield Ω) : Subfield (G U Ω) where
  carrier := {x | ∃ f : I → Ω, liftU U f = x ∧ ∀ᶠ i in U, f i ∈ F i}
  zero_mem' := ⟨_,map_zero _, Eventually.of_forall fun i => (F i).zero_mem⟩
  one_mem' := ⟨_,map_one _, Eventually.of_forall fun i => (F i).one_mem⟩
  add_mem' := by
    rintro _ _ ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩
    exact ⟨a+b,rfl,(ha.and hb).mono fun _ h => add_mem h.1 h.2⟩
  neg_mem' := by
    rintro _ ⟨a,rfl,ha⟩
    exact ⟨-a,rfl,ha.mono fun _ => neg_mem⟩
  mul_mem' := by
    rintro _ _ ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩
    exact ⟨a*b,rfl,(ha.and hb).mono fun _ h => mul_mem h.1 h.2⟩
  inv_mem' := by
    rintro _ ⟨a,rfl,ha⟩
    exact ⟨a⁻¹,rfl,ha.mono fun _ => inv_mem⟩

variable {F : I → Subfield Ω} {B : Subfield (G U Ω)}

lemma mem_internal : liftU U a ∈ internal U F ↔ ∀ᶠ i in U, a i ∈ F i := by
  refine ⟨?_,fun h => ⟨_,rfl,h⟩⟩
  rintro ⟨_,e,h⟩
  exact ((eq_iff.mp e).and h).mono fun _ p => p.1 ▸ p.2

lemma adj_internal (h : B ≤ internal U (fun _ => K)) (a : I → Ω) :
    adj B (liftU U a) ≤ internal U (fun i => adj K (a i)) := by
  refine adj_le ?_ (mem_internal.mpr (Eventually.of_forall fun _ => mem_adj K _))
  intro x hx
  obtain ⟨f,rfl,hf⟩ := h hx
  exact mem_internal.mpr (hf.mono fun _ hi => le_adj hi)

private abbrev pr (i : I) : (I → Ω) →+* Ω := Pi.evalRingHom _ i

private lemma coeffs (h : B ≤ internal U F) (q : (I → Ω)[X])
    (hi : q.map (liftU U) ∈ ints (Val U v))
    (ho : Over B (q.map (liftU U))) :
    ∀ᶠ i in U, q.map (pr i) ∈ ints v ∧ Over (F i) (q.map (pr i)) := by
  simp only [mem_ints, Over, coeff_map, int_iff] at hi ho ⊢
  have e (n : ℕ) := (hi n).and (mem_internal.mp (h (ho n)))
  refine ((eventually_all_finset q.support).mpr fun n _ => e n).mono fun i he => ?_
  rw [← forall_and]
  intro n
  by_cases hz : q.coeff n = 0
  · simp [hz]
  exact he n (mem_support_iff.mpr hz)

private lemma eval_pr (q : (I → Ω)[X]) (t : I → Ω) (i : I) :
    (q.map (pr i)).eval (t i) = q.eval t i :=
  eval_map_apply (p := q) (pr i) t

private lemma descend_write (h : B ≤ internal U F) (t f : I → Ω)
    (hw : Written (Val U v) B (liftU U t) (liftU U f)) :
    ∀ᶠ i in U, Written v (F i) (t i) (f i) := by
  obtain ⟨A,hA,p,ip,q,iq,op,oq,hp,hq,e⟩ := hw
  obtain ⟨a,rfl⟩ := lift_surj U A
  obtain ⟨P,rfl⟩ := Polynomial.map_surjective _ (lift_surj U) p
  obtain ⟨Q,rfl⟩ := Polynomial.map_surjective _ (lift_surj U) q
  simp only [eval_map_apply] at hp hq e
  have he : ∀ᶠ i in U, f i = a i * (P.eval t i / Q.eval t i) :=
    eq_iff.mp (show liftU U f = liftU U (a * (P.eval t / Q.eval t)) from e)
  filter_upwards [mem_internal.mp (h hA), coeffs h P ip op, coeffs h Q iq oq,
    unit_iff.mp hp, unit_iff.mp hq, he] with i hai hpi hqi vp vq hei
  refine ⟨_,hai,_,hpi.1,_,hqi.1,hpi.2,hqi.2,?_⟩
  rw [eval_pr, eval_pr]
  exact ⟨vp,vq,hei⟩
lemma descend (h : B ≤ internal U (fun _ => K))
    (x t : G U Ω) (s : Set Ω) (hs : s.Finite)
    (cert : RawCert (Val U v) (adj B x) (diag U '' s) t) :
    ∃ y u, RawCert v (adj K y) s u := by
  obtain ⟨x,rfl⟩ := lift_surj U x
  obtain ⟨t,rfl⟩ := lift_surj U t
  suffices ∀ᶠ i in U, RawCert v (adj K (x i)) s (t i) by
    obtain ⟨i,hi⟩ := this.exists
    exact ⟨_,_,hi⟩
  obtain ⟨ht,⟨p,ip,op,hm,he,hd⟩,wr⟩ := cert
  have lift : p ∈ lifts (liftU U) := Polynomial.map_surjective _ (lift_surj U) p
  obtain ⟨q,rfl,_,mq⟩ := lifts_and_degree_eq_and_monic lift hm
  rw [derivative_map, eval_map_apply, unit_iff] at hd
  rw [eval_map_apply, ← map_zero (liftU U), eq_iff] at he
  have sub := adj_internal h x
  have write : ∀ᶠ i in U, ∀ f ∈ s, Written v (adj K (x i)) (t i) f :=
    (eventually_all_finite hs).mpr fun f hf =>
      descend_write sub t (fun _ => f) (wr _ ⟨f,hf,rfl⟩)
  filter_upwards [int_iff.mp ht, coeffs sub q ip op, he, hd, write] with i ti qi ei di wi
  refine ⟨ti, ⟨_,qi.1,qi.2,mq.map _,?_⟩,wi⟩
  rw [derivative_map, eval_pr, eval_pr]
  exact ⟨ei,di⟩

end Ultra
end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H

/-!
# Enlarging the base in an ultrapower

Inside an ultrapower, we have a big subfield of elements over
the base formed in boundedly many slots of the tower.
This satisfies a saturation property for balls of diagonal
radii. Thus it contains a spherically complete algebraically
closed subfield containing the base.
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H

open Polynomial

variable {Ω Γ : Type} [Field Ω] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation Ω Γ} {K L : Subfield Ω}

open Ultra Filter Tower

attribute [local instance] Ultra.ord

namespace Enlarge

def diagonal (K : Subfield Ω) {I : Type} (U : Ultrafilter I) :=
  K.map (diag U)

def diagEq {I : Type} (K : Subfield Ω) (U : Ultrafilter I) :
    K ≃+* diagonal K U :=
  let i : K →+* diagonal K U :=
    ((diag U).comp K.subtype).codRestrict _ (fun x => ⟨_,x.property,rfl⟩)
  .ofBijective i ⟨i.injective, by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩⟩

variable {J : Type} [LinearOrder J] [Nonempty J]

variable (K : Subfield Ω) (U : Ultrafilter (Idx K J))

abbrev castG (f : Idx K J → K) : G U Ω :=
  liftU U (fun i => f i)

private def Bound (f : Idx K J → K) := ∃ j, Through j f

omit [Nonempty J] in
private lemma bound₂ {f g : Idx K J → K} (hf : Bound K f) (hg : Bound K g) (op : K → K → K) :
    Bound K (fun i => op (f i) (g i)) := by
  obtain ⟨j,hj⟩ := hf
  obtain ⟨k,hk⟩ := hg
  refine ⟨max j k, fun i i' h => congrArg₂ op (hj i i' ?_) (hk i i' ?_)⟩
  · exact fun m e => h m (le_max_of_le_left e)
  · exact fun m e => h m (le_max_of_le_right e)
private lemma const (x : K) : Bound K (J := J) (fun _ => x) :=
  ⟨Classical.ofNonempty, fun _ _ _ => rfl⟩

private def big : Subfield (G U Ω) where
  carrier := {x | ∃ f, Bound K f ∧ castG K U f = x}
  zero_mem' := ⟨_, const K 0, rfl⟩
  one_mem' := ⟨_, const K 1, rfl⟩
  add_mem' := by
    rintro _ _ ⟨_,hf,rfl⟩ ⟨_,hg,rfl⟩
    exact ⟨_,bound₂ K hf hg (·+·),rfl⟩
  mul_mem' := by
    rintro _ _ ⟨_,hf,rfl⟩ ⟨_,hg,rfl⟩
    exact ⟨_,bound₂ K hf hg (·*·),rfl⟩
  neg_mem' := by
    rintro _ ⟨_,hf,rfl⟩
    exact ⟨_,bound₂ K hf hf (fun a _ => -a),rfl⟩
  inv_mem' := by
    rintro _ ⟨_,hf,rfl⟩
    exact ⟨_,bound₂ K hf hf (fun a _ => a⁻¹),rfl⟩

private def cut (j : J) (i : Idx K J) : Idx K J :=
  fun k => if k ≤ j then i k else ∅

private lemma closed_big [IsAlgClosed K] : IsAlgClosed (big K U) := by
  refine closed_of_cover K fun s hs => ?_
  choose f hf e using fun x : s => x.val.property
  choose j hj using hf
  have := hs.to_subtype
  obtain ⟨k,hk⟩ := Finite.exists_le j
  have h (f : Idx K J → K) : Bound K (f ∘ cut K k) := by
    refine ⟨k, fun i i' he => congrArg f (funext fun m => ?_)⟩
    unfold cut
    split
    · exact he _ ‹_›
    · rfl
  let g : (Idx K J → K) →+* G U Ω :=
    (liftU U).comp (.pi (fun i => K.subtype.comp (Pi.evalRingHom _ (cut K k i))))
  refine ⟨_, g.codRestrict _ (fun a => ⟨_,h a,rfl⟩), fun x hx => ?_⟩
  let t : s := ⟨x,hx⟩
  refine ⟨f t,Subtype.ext (Eq.trans ?_ (e t))⟩
  have he : f t ∘ cut K k = f t := funext fun i =>
    hj t _ _ fun m hm => ite_eq_left (hm.trans (hk t))
  exact congrArg (castG K U) he

variable (v : Valuation Ω Γ)

private lemma sat_big (fresh : ∀ j, Fresh U j)
    (long : ∀ f : K → J, ∃ j, ∀ a, f a < j) :
    BallSat (Val U v) (diagonal K U) (big K U) := by
  classical
  intro valid c hc ok
  choose f hf e using fun a => hc (diagEq K U a)
  choose j hj using hf
  obtain ⟨k,hk⟩ := long j
  have pre (a : K) : Before k (f a) :=
    fun i i' he => hj a _ _ fun m hm => he m (hm.trans_lt (hk a))
  let ρ (a : K) := Val U v (diagEq K U a)
  have pick (t : Finset K) :
      ∃ b, ∀ a ∈ t, valid (diagEq K U a) → valid (diagEq K U b) ∧ ρ b ≤ ρ a := by
    let s := t.filter (fun a => valid (diagEq K U a))
    by_cases g : s.Nonempty
    · obtain ⟨b,hb,m⟩ := s.exists_min_image ρ g
      exact ⟨b,fun _ ha hv => ⟨(Finset.mem_filter.mp hb).2, m _ (Finset.mem_filter.mpr ⟨ha,hv⟩)⟩⟩
    exact ⟨0,fun a ha hv => (g ⟨a,Finset.mem_filter.mpr ⟨ha,hv⟩⟩).elim⟩
  choose b hb using pick
  let g (i : Idx K J) := f (b (i k)) i
  have bd : Bound K g := by
    refine ⟨k, fun i i' he => ?_⟩
    unfold g
    rw [he k le_rfl]
    exact pre _ i i' fun m hm => he m hm.le
  refine ⟨_,⟨g,bd,rfl⟩,fun a => ?_⟩
  obtain ⟨a,rfl⟩ := (diagEq K U).surjective a
  intro ha
  have test (w : Idx K J → K) :
      Val U v (castG K U w - c (diagEq K U a)) < ρ a ↔
      ∀ᶠ i in U, v ((w i:Ω) - f a i) < v a := by
    rw [← e]
    exact Germ.coe_lt (f := fun i => v ((w i:Ω) - f a i)) (g := fun _ => v a)
  refine (test g).mpr (fresh k (fun t i => v ((f (b t) i:Ω) - f a i) < v a) ?_ ?_)
  · intro t i i' he
    dsimp only
    rw [pre _ i i' he, pre _ i i' he]
  filter_upwards [eventually_ge_atTop ({a} : Finset K)] with t ht
  obtain ⟨hv,hle⟩ := hb t a (ht (Finset.mem_singleton_self _)) ha
  apply (test _).mp
  rw [e]
  exact (ok _ _ hv ha).trans_eq (max_eq_right hle)
omit [LinearOrder J] [Nonempty J] in
lemma exists_base [IsAlgClosed Ω] [IsAlgClosed K] :
    ∃ (I : Type) (U : Ultrafilter I) (L : Subfield (G U Ω)),
      diagonal K U ≤ L ∧ L ≤ internal U (fun _ => K) ∧
      IsAlgClosed L ∧ Spherical (Val U v) L := by
  obtain ⟨J,_,U,_,hl,hf⟩ := exists_long K
  have := closed_germ U (Ω := Ω)
  have := closed_big K U
  have := IsAlgClosed.of_ringEquiv _ _ (diagEq K U)
  have le : diagonal K U ≤ big K U := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨_,const K ⟨a,ha⟩,rfl⟩
  obtain ⟨L,lo,hi,h⟩ := (sat_big K U v hf hl).exists_spherical le
  refine ⟨_,U,L,lo,hi.trans ?_,h⟩
  rintro _ ⟨f,_,rfl⟩
  exact ⟨fun i => f i,rfl, Eventually.of_forall fun i => (f i).property⟩

end Enlarge

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H

/-!
# Henselian coordinates

Make the base field spherical by the ultrapower construction.
Include the original transcendental among the functions to capture;
this guarantees that the new coordinate remains transcendental
upon descent.
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H

open Ultra Polynomial Enlarge

attribute [local instance] Ultra.ord

variable {Ω Γ : Type} [Field Ω] [LinearOrderedCommGroupWithZero Γ]

private lemma raw [IsAlgClosed Ω] [CharZero Ω] (v : Valuation Ω Γ) (K : Subfield Ω)
    [IsAlgClosed K] (w : Ω) (hw : w ∉ K)
    (s : Set Ω) (hs : s.Finite) (hs' : s ⊆ acl (adj K w)) :
    ∃ x t : Ω, RawCert v (adj K x) s t := by
  obtain ⟨I,U,L,lo,hi,_,hsph⟩ := exists_base K v
  have := closed_germ U (Ω := Ω)
  have hn : diag U w ∉ L := by
    intro h
    obtain ⟨i,he⟩ := (mem_internal (a := fun _ => w) |>.mp (hi h)).exists
    exact hw he
  let F := adj L (diag U w)
  have sub : adj K w ≤ F.comap (diag U) :=
    adj_le (fun a ha => le_adj (lo ⟨_,ha,rfl⟩)) (mem_adj _ _)
  let j : adj K w →+* F :=
    ((diag U).comp (adj K w).subtype).codRestrict _ fun a => sub a.property
  have lifted : diag U '' s ⊆ acl F := by
    rintro _ ⟨f,hf,rfl⟩
    exact mem_acl.mpr ((mem_acl.mp (hs' hf)).ringHom_of_comp_eq j (diag U) j.injective rfl)
  have : CharZero (G U Ω) := by
    constructor
    intro a b e
    apply Nat.cast_injective (R := Ω)
    apply (diag U).injective
    rwa [map_natCast,map_natCast]
  obtain ⟨x,t,_,_,c⟩ := hsph.solution _ hn _ (hs.image _) lifted
  exact descend hi x t s hs c

public theorem CoordTheorem.assemblyStep : CoordTheorem := by
  constructor
  intro Ω Γ _ _ _ _ v K _ w hw s hs hs'
  have sub : insert w s ⊆ acl (adj K w) :=
    Set.insert_subset (le_acl (mem_adj K w)) fun _ hf => mem_acl.mpr (hs' _ hf)
  obtain ⟨x,t,c⟩ := raw v K w hw _ (hs.insert w) sub
  let F := adj K x
  have ht : t ∈ acl F := mem_acl.mpr c.alg
  have walg : w ∈ acl F := by
    have ev (p : Ω[X]) (h : Over F p) : p.eval t ∈ acl F := by
      rw [eval_eq_sum_range]
      exact sum_mem fun i _ => mul_mem (le_acl (h i)) (pow_mem ht _)
    obtain ⟨a,ha,_,_,_,_,og,oh,_,_,e⟩ := c.2.2 w (Set.mem_insert ..)
    rw [e]
    exact mul_mem (le_acl ha) ((acl F).div_mem (ev _ og) (ev _ oh))
  have hx : x ∉ K := by
    intro h
    exact hw (((acl_mono (adj_le le_rfl h)).trans (acl_eq _).le) walg)
  have he := exchange hx hw walg
  exact ⟨x,t,hx,mem_acl.mp (he (le_acl (mem_adj K x))),mem_acl.mp (he ht),
    RawCert.certified ⟨c.1,c.2.1,fun f hf => c.2.2 f (Set.mem_insert_of_mem _ hf)⟩⟩

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H
