/- Changed for OAI.NumberTheory.EllipticRank: bounded-history small-saturated NSA model. -/
module

public import OAI.NumberTheory.RankCircuits.NSA.Hull

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter



open ShelfModel

variable {j : Stage}

abbrev base (j : Stage) : Filter Sample := ↑(uf.map (trim j))

/-- Weakening of stage contexts. As well as passing into larger stages,
this is a convenient device in place of partial sequences: when representing
an element by a sequence with already-fixed type sequence, there may be
empty types on a small set. So allow reindexing, eventually keeping the
truncation. -/
structure Reidx (j : Stage) where
  stage : Stage
  run : Sample → Sample
  le : j ≤ stage
  eqv : (run ∘ trim stage) =ᶠ[full] trim j

instance : CoeFun (Reidx j) (fun _ => Sample → Sample) := ⟨Reidx.run⟩

def Reidx.grow {k : Stage} (h : j ≤ k) : Reidx j :=
  ⟨k, (Stage.le_iff.mp h).choose, h, (Stage.le_iff.mp h).choose_spec⟩

def Reidx.comp (p : Reidx j) (q : Reidx p.stage) : Reidx j :=
  ⟨q.stage, fun i => p (q i), p.le.trans q.le,
   (p.eqv.and q.eqv).mono fun _ h => (congrArg p h.2).trans h.1⟩

theorem reindex_of_eventually {p : Sample → Prop} (h : ∀ᶠ i in base j, p i) :
    ∃ r : Reidx j, r.stage = j ∧ ∀ i, p (r i) := by
  classical
  obtain ⟨k,hk⟩ := h.exists
  change ∀ᶠ i in full, p (trim j i) at h
  refine ⟨⟨j, fun i => if p i then i else k, le_rfl,
    h.mono fun _ hi => ite_eq_left hi⟩, rfl, fun i => ?_⟩
  change p (if p i then i else k)
  split <;> assumption

namespace GermKit

/-- Germs at bounded support. -/
def G (α : Type u) :=
  {d : Germ full α // ∃ (j : Stage) (x : Sample → α), (↑(x ∘ trim j) : Germ full α) = d}

def g (j : Stage) {α : Type u} (x : Sample → α) : G α :=
  ⟨↑(x ∘ trim j), j, x, rfl⟩

theorem geq {α : Type u} {x y : Sample → α} :
    g j x = g j y ↔ x =ᶠ[base j] y :=
  Subtype.val_injective.eq_iff.symm.trans Germ.coe_eq

theorem g_surj (α : Type u) (d : G α) : ∃ j x, g j x = d :=
  let ⟨_,_,h⟩ := d.property
  ⟨_,_,Subtype.ext h⟩

theorem g_reidx {α : Type u} (r : Reidx j) (x : Sample → α) :
    g r.stage (fun i => x (r i)) = g j x :=
  Subtype.ext (Germ.coe_eq.mpr (r.eqv.mono fun _ => congrArg x))

def support {α : Type u} (d : G α) := (g_surj _ d).choose

theorem support_le {α : Type u} {d : G α} (h : support d ≤ j) :
    ∃ x, g j x = d :=
  let ⟨x,e⟩ := (g_surj _ d).choose_spec
  ⟨_,(g_reidx (.grow h) x).trans e⟩

theorem pair_surj {α : Type u} {β : Type v} (a : G α) (b : G β) :
    ∃ j x y, g j x = a ∧ g j y = b :=
  let ⟨_,h⟩ := support_le (Stage.le_joint_left (support a) (support b))
  let ⟨_,h'⟩ := support_le (Stage.le_joint_right (support a) (support b))
  ⟨_,_,_,h,h'⟩

def G.map {α : Type u} {β : Type v} (f : α → β) (a : G α) : G β :=
  ⟨Germ.map f a.1, by obtain ⟨k,x,rfl⟩ := g_surj _ a; exact ⟨k,f ∘ x,rfl⟩⟩

def G.map₂ {α : Type u} {β : Type v} {γ : Type w} (f : α → β → γ)
    (a : G α) (b : G β) : G γ :=
  ⟨Germ.map₂ f a.1 b.1, by
    obtain ⟨k,x,y,rfl,rfl⟩ := pair_surj a b
    exact ⟨k,fun i => f (x i) (y i),rfl⟩⟩

/-- Dynamic-value type. -/
structure D where
  type : Type u
  val : type

theorem dyn_inj {α : Type u} : Function.Injective (D.mk α) :=
  fun _ _ h => eq_of_heq (D.mk.inj h).2

def tok (d : G D) : G (Type u) := G.map D.type d

def pay (j : Stage) {α : Sample → Type u} (x : ∀ i, α i) : G D := g j fun i => ⟨_, x i⟩

theorem pay_eq {α : Sample → Type u} {x y : ∀ i, α i} :
    pay j x = pay j y ↔ ∀ᶠ i in base j, x i = y i :=
  geq.trans ⟨fun h => h.mono fun _ h => dyn_inj h, fun h => h.mono fun _ => congrArg _⟩

theorem tok_pay (j : Stage) {α : Sample → Type u} (x : ∀ i, α i) :
    tok (pay j x) = g j α := rfl

theorem pay_reidx {α : Sample → Type u} (r : Reidx j) (x : ∀ i, α i) :
    pay r.stage (fun i => x (r i)) = pay j x := g_reidx r (fun i => D.mk _ (x i))

theorem exists_pay_here {α : Sample → Type u} {d : G D} (h : tok d = g j α)
    (hs : support d ≤ j) :
    ∃ r : Reidx j, r.stage = j ∧ ∃ x : ∀ i, α (r i), pay r.stage x = d := by

  obtain ⟨d,rfl⟩ := support_le hs
  have h' : (fun i => (d i).type) =ᶠ[base j] α := geq.mp h
  obtain ⟨r, hj, hr⟩ := reindex_of_eventually h'
  refine ⟨r, hj, fun i => cast (hr i) (d (r i)).val, Eq.trans ?_ (g_reidx r d)⟩
  apply geq.mpr
  apply Filter.Eventually.of_forall
  intro i
  exact (D.mk.injEq ..).mpr ⟨(hr i).symm, cast_heq ..⟩

theorem exists_pay {α : Sample → Type u} {d : G D} (h : tok d = g j α) :
    ∃ r : Reidx j, ∃ x : ∀ i, α (r i), pay r.stage x = d := by
  let p := Reidx.grow (Stage.le_joint_left j (support d))
  obtain ⟨r,_,x,e⟩ := exists_pay_here (h.trans (g_reidx p α).symm) (Stage.le_joint_right ..)
  exact ⟨p.comp r,x,e⟩

/-- Payloads with given type. -/
def Fiber (A : G (Type u)) := {d : G D // tok d = A}

instance (A : G (Type u)) : Small.{u} (Fiber A) := by
  obtain ⟨j,α,rfl⟩ := g_surj _ A
  let f : (Σ r : Reidx j, ∀ i, α (r i)) → Fiber (g j α) :=
    fun p => ⟨pay p.1.stage p.2, (tok_pay p.1.stage p.2).trans (g_reidx p.1 α)⟩
  apply small_of_surjective (f := f)
  rintro ⟨d,hd⟩
  obtain ⟨r,x,hx⟩ := exists_pay hd
  exact ⟨⟨r,x⟩, Subtype.ext hx⟩


def gc (α : Type u) (x : α) := g .first fun _ => x

theorem gc_inj (α : Type u) : Function.Injective (gc α) :=
  fun _ _ h => (geq.mp h).exists.choose_spec

def payC (α : Type u) (x : G α) : G D := G.map (D.mk α) x

theorem payC_tok (α : Type u) (x : G α) : tok (payC α x) = gc _ α := by
  obtain ⟨_,_,rfl⟩ := g_surj _ x; rfl

def payCEquiv (α : Type u) : G α ≃ Fiber (gc _ α) :=
  Equiv.ofBijective (fun x => ⟨payC α x, payC_tok α x⟩) (by
    constructor
    · intro x y h
      obtain ⟨_,x,y,rfl,rfl⟩ := pair_surj x y
      exact geq.mpr (pay_eq.mp (congrArg Subtype.val h))
    · rintro ⟨d,hd⟩
      obtain ⟨r,x,hx⟩ := exists_pay hd
      exact ⟨g r.stage x, Subtype.ext hx⟩)

/-- Isomorphic to `G`. -/
inductive U (α : Type u)
  | standard (x : α)
  | exotic (d : G α) (new : ∀ x, d ≠ gc α x)

def image {α : Type u} : U α → G α
  | .standard x => gc α x
  | .exotic x _ => x


theorem image_bijective (α : Type u) : Function.Bijective (@image α) := by
  constructor
  · rintro (x|⟨x,hx⟩) (y|⟨y,hy⟩) h
    · exact congrArg U.standard (gc_inj _ h)
    · exact (hy x h.symm).elim
    · exact (hx y h).elim
    · exact (U.exotic.injEq ..).mpr h
  · intro d
    by_cases h : ∃ x, d = gc α x
    · obtain ⟨x,rfl⟩ := h; exact ⟨.standard x,rfl⟩
    · exact ⟨.exotic d (fun x he => h ⟨x,he⟩),rfl⟩

def Carrier : U (Type u) → Type u
  | .standard α => U α
  | .exotic d _ => Shrink.{u} (Fiber d)

def fiberEquiv : (I : U (Type u)) → Carrier I ≃ Fiber (image I)
  | .standard α => (Equiv.ofBijective _ (image_bijective α)).trans (payCEquiv α)
  | .exotic d _ => (equivShrink (Fiber d)).symm

end GermKit


open GermKit

/-- Internal types. -/
abbrev Obj.{i} := Carrier (.standard (Type i))

/-- Elements of an internal type. -/
abbrev Obj.El (I : Obj.{u}) : Type u := Carrier I

instance : CoeSort Obj (Type u) := ⟨Obj.El⟩

/-- The internal type on `α`. -/
abbrev fixed (α : Type u) : Obj := U.standard α

/-- `Hy α` is our ultrapower of `α`. Thus `Hy (Type u)` is `Obj`. -/
abbrev Hy (α : Type u) := (fixed α).El

/-- Standard inclusion. -/
abbrev std {α : Type u} (x : α) : Hy α := U.standard x


namespace Obj

def token (I : Obj.{u}) : G (Type u) := image I

def store (I : Obj.{u}) : I ≃ Fiber I.token := fiberEquiv I

theorem token_injective : Function.Injective token := (image_bijective _).1

theorem token_surjective : Function.Surjective token := (image_bijective _).2

end Obj

def payload {I : Obj.{u}} (x : I) : G D := (I.store x).1

theorem tok_payload {I : Obj.{u}} (x : I) : tok (payload x) = I.token :=
  (I.store x).2

theorem payload_inj {I : Obj.{u}} : Function.Injective (payload (I := I)) :=
  fun _ _ h => I.store.injective (Subtype.ext h)

def fromPayload (I : Obj.{u}) (d : G D) (h : tok d = I.token) : I :=
  I.store.symm ⟨d,h⟩

theorem payload_fromPayload (I : Obj.{u}) (d : G D) (h : tok d = I.token) :
    payload (fromPayload I d h) = d :=
  congrArg Subtype.val (I.store.apply_symm_apply ⟨d,h⟩)

def germEquiv (α : Type u) : Hy α ≃ G α :=
  Equiv.ofBijective _ (image_bijective α)

theorem payload_hy {α : Type u} (x : Hy α) :
    payload x = payC α (germEquiv α x) := rfl


/-- Map from sequences to elements, for a constant type. -/
def germ (j : Stage) {α : Type u} (x : Sample → α) : Hy α :=
  (germEquiv α).symm (g j x)

theorem germ_eq {α : Type u} {x y : Sample → α} :
    germ j x = germ j y ↔ x =ᶠ[base j] y :=
  (germEquiv α).symm.injective.eq_iff.trans geq

theorem germ_const (j : Stage) {α : Type u} (x : α) :
    germ j (fun _ => x) = std x := (germEquiv α).symm_apply_apply (std x)

/-- Basic relation of an internal value represented by a dependent sequence
of standard values. -/
def Rep (j : Stage) {I : Obj.{u}} {α : Sample → Type u} (x : I) (y : ∀ i, α i) : Prop :=
  payload x = pay j y

theorem rep_hy {α : Type u} {x : Hy α} {y : Sample → α} :
    Rep j x y ↔ germEquiv _ x = g j y :=
  ⟨fun h => (payCEquiv _).injective (Subtype.ext h),
   fun h => congrArg (payC _) h⟩

theorem rep_std (j : Stage) {α : Type u} (x : α) : Rep j (std x) (fun _ => x) :=
  rfl

theorem rep_germ (j : Stage) {α : Type u} (x : Sample → α) : Rep j (germ j x) x :=
  rep_hy.mpr ((germEquiv α).apply_symm_apply _)

theorem rep_obj {I : Obj.{u}} {α : Sample → Type u} :
    Rep j I α ↔ I.token = g j α := rep_hy


section
variable {I : Obj.{u}} {α : Sample → Type u} {x : I} {y : ∀ i, α i}

theorem Rep.type (h : Rep j x y) : Rep j I α := rep_obj.mpr (by
  rw [← tok_payload x, h, tok_pay j])

theorem Rep.reidx (h : Rep j x y) (r : Reidx j) :
    Rep r.stage x (fun i => y (r i)) := h.trans (pay_reidx r y).symm

theorem Rep.exists_rep (h : Rep j I α) (x : I) :
    ∃ r : Reidx j, ∃ y : ∀ i, α (r i), Rep r.stage x y := by
  obtain ⟨r,y,e⟩ := exists_pay ((tok_payload x).trans (rep_obj.mp h))
  exact ⟨r,y,e.symm⟩

theorem Rep.exists_represented (h : Rep j I α) (y : ∀ i, α i) :
    ∃ x : I, Rep j x y :=
  ⟨_,payload_fromPayload I (pay j y) ((tok_pay j y).trans (rep_obj.mp h).symm)⟩

theorem Rep.eq_iff {x' : I} {y' : ∀ i, α i} (h : Rep j x y) (h' : Rep j x' y') :
    x = x' ↔ ∀ᶠ i in base j, y i = y' i := by
  rw [← payload_inj.eq_iff, h, h', pay_eq]

end
end OAI.NumberTheory.RankCircuits.NSA
