module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.GroupTheory.Index
import OAI.Logic.Equiv.ApplyEq

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

/-!
Actions carried explicitly, to avoid instance clutter when working
with several actions on the same space and quotient modules.
-/

/-- Simple action. -/
structure Move (G X : Type*) [Group G] where
  act : G → X → X
  one (x) : act 1 x = x
  mul (g h x) : act (g*h) x = act g (act h x)

/-- Action on an abelian group. -/
structure Dance (G A : Type*) [Group G] [AddCommGroup A] where
  act : G → A →+ A
  one (x) : act 1 x = x
  mul (g h x) : act (g*h) x = act g (act h x)

variable {G H : Type*} [Group G] [Group H]
variable {X A B : Type*} [AddCommGroup A] [AddCommGroup B]

instance : CoeFun (Move G X) (fun _ ↦ G → X → X) := ⟨Move.act⟩
instance : CoeFun (Dance G A) (fun _ ↦ G → A →+ A) := ⟨Dance.act⟩

attribute [simp] Move.one Dance.one

namespace Move

variable (s : Move G X)

def pre (f : H →* G) : Move H X where
  act h := s (f h)
  one x := by simp
  mul _ _ _ := by rw [map_mul,s.mul]

@[simp] lemma inv_act (g : G) (x : X) : s g⁻¹ (s g x) = x := by rw [← s.mul]; simp
@[simp] lemma act_inv (g : G) (x : X) : s g (s g⁻¹ x) = x := by rw [← s.mul]; simp

def perm (g : G) : Equiv.Perm X := ⟨s g,s g⁻¹,s.inv_act g,s.act_inv g⟩

@[simp] lemma perm_apply (g : G) (x : X) : s.perm g x = s g x := rfl
lemma injective (g : G) : Function.Injective (s g) := (s.perm g).injective

lemma eq (g : G) (x y : X) : s g x = y ↔ x = s g⁻¹ y :=
  (s.perm g).apply_eq_iff_eq_symm

/-- A free orbit-point (no stabilizer in Q). -/
def Free (Q : Subgroup G) (x : X) : Prop := ∀ g ∈ Q, s g x = x → g = 1

lemma Free.injective {Q : Subgroup G} {x : X} (h : s.Free Q x) :
    Function.Injective (fun g : Q ↦ s g x) := by
  intro g k e
  exact Subtype.ext (inv_mul_eq_one.mp (h _ (Q.mul_mem (Q.inv_mem g.2) k.2)
    (by rw [s.mul, ← show s g x = s k x from e, s.inv_act])))

def row (A : Type*) [AddCommGroup A] : Dance G (X → A) where
  act g := { toFun := fun f x ↦ f (s g⁻¹ x), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  one f := funext fun x ↦ by change f (s 1⁻¹ x) = _; simp
  mul g h f := funext fun x ↦ by change f (s _ x) = _; rw [mul_inv_rev,s.mul]; rfl

@[simp] lemma row_apply (g : G) (f : X → A) (x : X) : s.row A g f x = f (s g⁻¹ x) := rfl

end Move

namespace Dance

variable (r : Dance G A) (s : Dance G B)

def move : Move G A := ⟨fun g ↦ r g,r.one,r.mul⟩

@[simp] lemma inv_act (g : G) (a : A) : r g⁻¹ (r g a) = a := r.move.inv_act ..
@[simp] lemma act_inv (g : G) (a : A) : r g (r g⁻¹ a) = a := r.move.act_inv ..
lemma injective (g : G) : Function.Injective (r g) := r.move.injective _
lemma commute {g h : G} (c : Commute g h) (a : A) : r g (r h a) = r h (r g a) := by
  rw [← r.mul,← r.mul,c.eq]

def trivial (G A : Type*) [Group G] [AddCommGroup A] : Dance G A :=
  ⟨fun _ ↦ .id _,fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

@[simp] lemma trivial_apply (g : G) (a : A) : trivial G A g a = a := rfl

def pre (f : H →* G) : Dance H A :=
  ⟨fun h ↦ r (f h), (r.move.pre f).one, (r.move.pre f).mul⟩

@[simp] lemma pre_apply (f : H →* G) (h : H) : r.pre f h = r (f h) := rfl

def prod : Dance G (A × B) where
  act g := (r g).prodMap (s g)
  one _ := Prod.ext (r.one _) (s.one _)
  mul _ _ _ := Prod.ext (r.mul ..) (s.mul ..)

lemma prod_apply (g : G) (x : A × B) : r.prod s g x = (r g x.1, s g x.2) := rfl

def Stable (U : AddSubgroup A) := ∀ g, ∀ ⦃a⦄, a ∈ U → r g a ∈ U

variable {U : AddSubgroup A}

def sub (u : r.Stable U) : Dance G U where
  act g := ((r g).comp U.subtype).codRestrict _ (fun a ↦ u g a.2)
  one _ := Subtype.ext (r.one _)
  mul _ _ _ := Subtype.ext (r.mul ..)

@[simp] lemma sub_val (u : r.Stable U) (g : G) (a : U) :
    (r.sub u g a).val = r g a := rfl

def quotient (u : r.Stable U) : Dance G (A ⧸ U) where
  act g := QuotientAddGroup.map _ _ (r g) (u g)
  one x := by
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective U x
    exact congrArg (QuotientAddGroup.mk' U) (r.one a)
  mul g h x := by
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective U x
    exact congrArg (QuotientAddGroup.mk' U) (r.mul g h a)

@[simp] lemma quotient_mk (u : r.Stable U) (g : G) (a : A) :
    r.quotient u g a = ↑(r g a) := rfl

def Sync (f : A →+ B) := ∀ g a, f (r g a) = s g (f a)

lemma sync_sub (u : r.Stable U) : (r.sub u).Sync r U.subtype := fun _ _ ↦ rfl

lemma sync_quot (u : r.Stable U) :
    r.Sync (r.quotient u) (QuotientAddGroup.mk' U) := fun _ _ ↦ rfl

def fixed (Q : Subgroup G) : AddSubgroup A where
  carrier := {a | ∀ g ∈ Q, r g a = a}
  zero_mem' := fun _ _ ↦ map_zero _
  add_mem' ha hb g h := by rw [map_add,ha g h,hb g h]
  neg_mem' ha g h := by rw [map_neg,ha g h]

lemma mem_fixed (Q : Subgroup G) (a : A) :
    a ∈ r.fixed Q ↔ ∀ g ∈ Q, r g a = a := .rfl

def delta (g : G) : A →+ A := r g - .id _
lemma delta_apply (g : G) (a : A) : r.delta g a = r g a - a := rfl

def stab (a : A) : Subgroup G where
  carrier := {g | r g a = a}
  one_mem' := r.one a
  mul_mem' {g h} (e : r g a = a) (f : r h a = a) := by
    change r (g*h) a = a; rw [r.mul,f,e]
  inv_mem' {g} (e : r g a = a) := by
    simpa [e] using r.inv_act g a

lemma fixed_powers (g : G) : r.fixed (.zpowers g) = (r.delta g).ker := by
  ext a
  rw [AddMonoidHom.mem_ker,delta_apply,sub_eq_zero]
  exact (show Subgroup.zpowers g ≤ r.stab a ↔ g ∈ r.stab a from Subgroup.zpowers_le)

variable [Finite G]
variable (Q : Subgroup G)

def sweep : A →+ A :=
  letI := Fintype.ofFinite Q
  { toFun := fun a ↦ ∑ g : Q, r g a
    map_zero' := by simp
    map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib] }

lemma sweep_apply [inst : Fintype Q] (a : A) :
    r.sweep Q a = ∑ g : Q, r g a := by
  rw [← Subsingleton.elim (Fintype.ofFinite Q) inst]
  rfl

lemma sweep_fixed (a : A) : r.sweep Q a ∈ r.fixed Q := by
  let := Fintype.ofFinite Q
  intro g h
  simp_rw [sweep_apply,map_sum,← r.mul]
  exact Equiv.sum_comp (Equiv.mulLeft (⟨g,h⟩ : Q)) (fun k ↦ r k a)

lemma sweep_act {g : G} (h : g ∈ Q) (a : A) : r.sweep Q (r g a) = r.sweep Q a := by
  let := Fintype.ofFinite Q
  simp_rw [sweep_apply,← r.mul]
  exact Equiv.sum_comp (Equiv.mulRight (⟨g,h⟩ : Q)) (fun k ↦ r k a)

lemma sweep_card {a : A} (h : a ∈ r.fixed Q) : r.sweep Q a = Nat.card Q • a := by
  let := Fintype.ofFinite Q
  rw [sweep_apply]
  simp [fun k : Q ↦ h _ k.2,Nat.card_eq_fintype_card]

lemma delta_zero {g : G} (hg : g ∈ Q) : (r.delta g).range ≤ (r.sweep Q).ker := by
  rintro _ ⟨a,rfl⟩
  rw [AddMonoidHom.mem_ker, delta_apply, map_sub, sweep_act _ _ hg, sub_self]

lemma sweep_le : (r.sweep Q).range ≤ r.fixed Q := by rintro _ ⟨a,rfl⟩; exact r.sweep_fixed Q a

lemma product_sweep (x : A × B) :
    (r.prod s).sweep Q x = (r.sweep Q x.1,s.sweep Q x.2) := by
  let := Fintype.ofFinite Q
  simp_rw [sweep_apply]
  exact Prod.ext (map_sum (AddMonoidHom.fst A B) _ _) (map_sum (AddMonoidHom.snd A B) _ _)

end Dance

namespace Dance.Sync

variable {r : Dance G A} {s : Dance G B} {f : A →+ B}

lemma stable_ker (h : r.Sync s f) : r.Stable f.ker :=
  fun g a (e : f a = 0) ↦ show f (r g a) = 0 from by rw [h, e, map_zero]

lemma stable_range (h : r.Sync s f) : s.Stable f.range := by
  rintro g _ ⟨a,rfl⟩; exact ⟨_,h g a⟩

lemma map_fixed (h : r.Sync s f) {Q : Subgroup G} {a : A}
    (hx : a ∈ r.fixed Q) : f a ∈ s.fixed Q :=
  fun g hg ↦ by rw [← h,hx g hg]

lemma map_sweep [Finite G] (h : r.Sync s f) (Q : Subgroup G) (a : A) :
    f (r.sweep Q a) = s.sweep Q (f a) := by
  let := Fintype.ofFinite Q
  simp [sweep_apply,map_sum,h _ _]

end Dance.Sync

namespace Move

variable (s : Move G X) (Q : Subgroup G)

def orbit (x : X) : Set X := {y | ∃ g ∈ Q, s g x = y}

lemma orbit_self (x : X) : x ∈ s.orbit Q x := ⟨1,Q.one_mem,s.one x⟩

lemma orbit_eq {g : G} (h : g ∈ Q) (x : X) : s.orbit Q (s g x) = s.orbit Q x := by
  apply Set.Subset.antisymm
  · rintro y ⟨k,hk,rfl⟩; exact ⟨_,Q.mul_mem hk h,s.mul ..⟩
  · rintro y ⟨k,hk,rfl⟩; exact ⟨_,Q.mul_mem hk (Q.inv_mem h),by rw [s.mul,s.inv_act]⟩

def base (x : X) : X := (show (s.orbit Q x).Nonempty from ⟨_,s.orbit_self Q x⟩).choose

lemma base_rel (x : X) : ∃ g ∈ Q, s g x = s.base Q x :=
  (show (s.orbit Q x).Nonempty from ⟨_,s.orbit_self Q x⟩).choose_spec

lemma base_eq {g : G} (h : g ∈ Q) (x : X) : s.base Q (s g x) = s.base Q x := by
  simp only [base, s.orbit_eq Q h]

lemma row_fixed (f : X → A) :
    f ∈ (s.row A).fixed Q ↔ ∀ g ∈ Q, ∀ x, f (s g x) = f x := by
  constructor
  · exact fun h g hg x ↦ by simpa using congrFun (h g⁻¹ (Q.inv_mem hg)) x
  · exact fun h g hg ↦ funext (h _ (Q.inv_mem hg))

def slice (f : X → A) (x : X) : A := if s.base Q x = x then f x else 0

lemma sweep_slice [Finite G] (f : X → A)
    (fix : ∀ g ∈ Q, ∀ x, f (s g x) = f x)
    (free : ∀ x, f x ≠ 0 → s.Free Q x) :
    (s.row A).sweep Q (s.slice Q f) = f := by
  let := Fintype.ofFinite Q
  funext x
  rw [Dance.sweep_apply,Finset.sum_apply]
  simp only [row_apply,slice,fun g : Q ↦ s.base_eq Q (Q.inv_mem g.2),
    fun g : Q ↦ fix _ (Q.inv_mem g.2)]
  by_cases n : f x = 0
  · simp [n]
  obtain ⟨g,hg,e⟩ := s.base_rel Q x
  let k : Q := ⟨g,hg⟩
  have h : s.base Q x = s k x := e.symm
  have iff (l : Q) : s.base Q x = s l.val⁻¹ x ↔ k⁻¹ = l := by
    rw [h, inv_eq_iff_eq_inv]
    change s k x = s (l⁻¹:Q) x ↔ k = l⁻¹
    exact (Free.injective s (free x n)).eq_iff
  simp [iff]
