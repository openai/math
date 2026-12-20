module

public import OAI.NumberTheory.RankCircuits.Aero.Truss
public import OAI.NumberTheory.RankCircuits.Aero.Gust

/-! # Truss election scripts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


namespace Truss

structure Script (T : Truss K α) (n : ℕ) where
  M : Mesh
  o : T.I → Pick n
  t : ℝ

variable {T : Truss K α}

abbrev Leaf (r : T.R) (n : ℕ) := Fin n → Quotient (T.rel r)
abbrev Leaves (T : Truss K α) (n : ℕ) := ∀ r : T.R, Leaf r n

def tag (T : Truss K α) (a : Fin n → α) : T.Leaves n :=
  fun r => T.label r ∘ a

lemma Separates.inject (h : T.Separates) : Function.Injective (T.tag (n:=n)) :=
  fun _ _ e => funext fun i => h _ _ (fun r => congrFun (congrFun e r) i)

namespace Script
variable (s : Script T n)

def gap (i) := s.M.span (T.band i) (T.read i)
def plus (i) := cutP (s.gap i) (s.o i)
def minus (i) := cutM (s.gap i) (s.o i)

abbrev P (i) := Batch n (s.plus i * s.t)
abbrev B (i) := Batch n (s.minus i * s.t)
abbrev Pages := ∀ i, s.P i × s.B i
abbrev X := T.Leaves n × s.Pages

def layout : Layout T.Leg s.X :=
  (Layout.pi (fun r => Layout.atom (.inl r) _)).prod
    (Layout.pi fun i => pair (.inr (.inl i)) (.inr (.inr i)))


def rent (p : T.Pos S) : ℝ := ∑ i, debit s.M s.t (unit p i) (s.o i)


lemma rent_eq (p : T.Pos S) :
    s.rent p = ∑ i, (p.plus i - p.minus i) *
      drift s.t (T.band i) (s.gap i) (s.o i) := by
  simp [rent,debit]
  rfl

lemma rent_magnify (p : T.Pos S) (r : ℝ) :
    s.rent (magnify p r) = r * s.rent p := by simp [rent_eq,magnify,← mul_sub,mul_assoc,Finset.mul_sum]


def response (a : Fin n → α) (x : s.Pages) : 𝓞 K :=
  ∏ i, brick (T.read i ∘ a) (x i).1 (x i).2

def signal (x : s.X) (a : Fin n → α) : 𝓞 K :=
  if T.tag a = x.1 then s.response a x.2 else 0

def entry (x : s.X) : 𝓞 K := ∑ᶠ a, s.signal x a

def tensor (x : s.X) : K := s.entry x


variable [Finite α]

lemma at_tag (h : T.Separates) (a : Fin n → α) (x : s.Pages) :
    s.entry (T.tag a,x) = s.response a x := by
  let := Fintype.ofFinite α
  simp [entry, finsum_eq_sum_of_fintype, signal,h.inject.eq_iff]

lemma entry_cases (h : T.Separates) (x : s.X) :
    s.entry x = 0 ∨ ∃ a, s.entry x = s.response a x.2 := by
  obtain ⟨y,x⟩ := x
  by_cases he : ∃ a, T.tag a = y
  · obtain ⟨a,rfl⟩ := he
    exact .inr ⟨a, s.at_tag h a _⟩
  push Not at he
  left; simp [entry,signal,he]


variable [Nonempty α]

lemma tensor_ne (h : T.Separates) : s.tensor ≠ 0 := by
  obtain ⟨a⟩ : Nonempty (Fin n → α) := inferInstance
  have e : s.entry (T.tag a,0) = 1 := by simp [s.at_tag h,response]
  intro g
  simpa [tensor,e] using congrFun g (T.tag a,0)

def round (h : T.Separates) : PF.Round T.Leg K where
  X := s.X
  lay := s.layout
  tensor := s.tensor
  nonzero := s.tensor_ne h
  integral x := (s.entry x).property

def act (m : Market S.Site L) (σ : K →+* L) (p : T.Pos S) : Ledger m (Fin n → α) :=
  (∑ r, repeatBy (Fin n) (stamp m (p.point r) (T.label r))) +
  ∑ i, packet m σ s.M s.t (unit p i) (s.o i)


abbrev extend (σ : K →+* L) : 𝓞 K →+* L := σ.comp (algebraMap _ _)
lemma act_post (m : Market S.Site L) (σ : K →+* L) (p : T.Pos S) :
    s.act m σ p = post m (s.layout.map (seat p)) (fun x a => extend σ (s.signal x a)) +
      coin (-s.rent p) := by
  simp only [act,repeatBy_stamp]
  simp only [stamp_eq,labels_sum]
  simp only [labels,packet,unit_plus,unit_minus,
    Finset.sum_add_distrib,← map_sum,Finset.sum_neg_distrib,wave]
  rw [post_sum,← add_assoc, post_add]
  simp only [layout, pair,Layout.map_prod,Layout.map_pi,Layout.map_atom,seat,Sum.elim_inl,
    Sum.elim_inr,Function.comp_apply]
  congr 2

  ext x a
  simp only [Pi.mul_apply,Finset.prod_apply,ite_mul,one_mul,zero_mul,signal,response,
    apply_ite (extend σ),map_zero,map_prod,map_brick]
  congr! 3


lemma cost_act (h : T.Separates) (m : Market S.Site L) (σ : K →+* L) (p : T.Pos S) :
    cost (s.act m σ p) = ↑(m.q.real (s.layout.map (seat p)) (σ ∘ s.tensor) - s.rent p) := by
  have ht : σ ∘ s.tensor ≠ 0 := fun e =>
    s.tensor_ne h (funext (fun x => σ.injective (by simpa using congrFun e x)))
  let := Fintype.ofFinite α
  have eq : (fun x => ∑ a, extend σ (s.signal x a)) = σ ∘ s.tensor := by
    funext x
    rw [← map_sum]
    simp only [tensor,Function.comp_apply,entry,finsum_eq_sum_of_fintype]
    rfl
  rw [act_post,cost_coin,cost_post, eq, m.q.val_eq_real _ ht, embedBot_coe,← EReal.coe_add,sub_eq_add_neg]



end Script
end Truss


lemma sum_range {I X Y : Type*} [Fintype I] [AddCommMonoid Y]
    (f : I → X → Y) :
    (∑ i, Set.range (f i)) = Set.range (fun x : I → X => ∑ i, f i (x i)) := by
  ext
  rw [Set.mem_finsetSum]


  constructor
  · rintro ⟨g,h,rfl⟩
    choose x hx using fun i => h (Finset.mem_univ i)
    exact ⟨x,Finset.sum_congr rfl (fun _ _ => hx _)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,fun _ => Set.mem_range_self _,rfl⟩

lemma singleton_range {X Y : Type*} [Add Y] (y : Y) (f : X → Y) :
    {y} + Set.range f = Set.range (fun x => y + f x) := by
  rw [Set.singleton_add, ← Set.range_comp]
  rfl

namespace Truss
variable [Finite α] [Nonempty α] {T : Truss K α}


lemma acts (m : Market S.Site L) (σ : K →+* L) (p : T.Pos S) (M : Mesh) (n : ℕ) (t : ℝ) :
    boxes m σ M n t (showAt p) =
      Set.range (fun o : T.I → Pick n => (Script.mk M o t).act m σ p) := by
  rw [showAt,map_add,map_sum,map_sum]
  simp only [boxes_record,boxes_sensor,Set.finsetSum_singleton,sum_range,singleton_range]
  rfl

lemma Script.act_mem (s : Script T n) (m : Market S.Site L) (σ : K →+* L) (p : T.Pos S) :
    s.act m σ p ∈ boxes m σ s.M n s.t (showAt p) := by
  rw [acts]; exact ⟨s.o,rfl⟩
