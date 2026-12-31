module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Castle
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusTake
public import OAI.NumberTheory.Langlands.LatticeModifications.ProvincePaint
import OAI.NumberTheory.Langlands.LatticeModifications.Frac

/-!
# Uniform chunk widths and a common pricing stock

The word enlargement. The full pigmentation has `n+1` chunks; reserving
the pricing stock (taking all workers on its badges) leaves `n`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Supply Terrain Filter Finset

structure Livery where
  keep : Badges
  price : Badges
  f : Face
  W : ℚ
  n : ℕ
  positive : 0 < W
  armory : Armory price f (fun _ => W)
  face : keep.face = f
  width : ∀ c ∈ f, keep.width c = n*W
  disjoint : Disjoint keep price

variable {I : Type}

namespace Livery

variable (L : Livery)

def hull := L.keep ∪ L.price

def take : Take := ⟨L.price,⊤⟩

def reserve : Reserve := fun b => if b ∈ L.price then ⊥ else ⊤

private lemma face_union (A B : Badges) : (A ∪ B).face = A.face ∪ B.face :=
  image_union ..

lemma hull_face : L.hull.face = L.f := by
  rw [hull,face_union,L.face,L.armory.face,union_idempotent]

lemma hull_slots : L.hull.slots = L.f.slots := by
  rw [← L.hull_face]
  exact (image_image ..).symm

lemma hull_width {c} (hc : c ∈ L.f) :
    L.hull.width c = (L.n+1)*L.W := by
  rw [add_mul, one_mul, ← L.width c hc, ← L.armory.width hc]
  exact sum_union L.disjoint

lemma keep_sub : L.keep ⊆ L.hull := subset_union_left

lemma price_sub : L.price ⊆ L.hull := subset_union_right

lemma splits : L.take.Splits L.hull ⊤ L.reserve where
  sub := L.price_sub
  either_iff b _ j := by
    by_cases h : b ∈ L.price <;> simp [reserve,take,h]
  exclusive b hb j _ := by simp [reserve, show b ∈ L.price from hb]

variable {Leg : Type} {c : ClockData Leg} (s : Schedule c)

lemma dab_top :
    s.dab Badge.chip ⊤ L.hull =
      ((L.n:ℝ)+1) • s.paint L.f (fun _ => L.W) := by
  rw [Schedule.dab_chip_top,← s.paint_width L.hull_face.le,← map_smul]
  congr 1
  ext b
  simp only [Pi.smul_apply,L.hull_width b.prop,smul_eq_mul]
  push_cast
  rfl

lemma dab_reserve :
    s.dab Badge.chip L.reserve L.hull =
      (L.n:ℝ) • s.paint L.f (fun _ => L.W) := by
  have : s.dab Badge.chip L.reserve L.hull = s.pigment L.keep := by
    rw [Schedule.dab,hull,sum_union L.disjoint]
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
    · refine sum_congr rfl fun b hb => ?_
      simp [reserve,disjoint_left.mp L.disjoint hb]
    · refine sum_eq_zero fun b hb => ?_
      simp [reserve,hb]
  rw [this,← s.paint_width L.face.le,← map_smul]
  congr 1
  ext b
  simp only [Pi.smul_apply,L.width _ b.prop,smul_eq_mul]
  push_cast
  rfl

structure Sky (U : UFrame I) (z : I → Badge → ℕ) (A : Badges) (a : Badge) : Prop where
  sub : A ⊆ L.keep
  anchor : a ∈ A
  rocket : Rocket U z a L.hull
  placed : ∀ i b, b ∈ L.price → z i b = z i a

variable {U : UFrame I} {z : I → Badge → ℕ} {a : Badge} {A : Badges}
  {L}

lemma build {f : Face} {n : ℕ} {W : ℚ} (r : Rocket U z a A)
    (sub : A.face ⊆ f) (p : 0 < W) (room : ∀ c ∈ f, A.width c < n*W) :
    ∃ L, Sky L U z A a ∧ L.f = f ∧ L.W = W ∧ L.n = n := by
  obtain ⟨B,b,d,r'⟩ := r.stack (q := fun c => n*W - A.width c) fun _ hc =>
    sub_pos.mpr (room _ hc)
  obtain ⟨P,k,e,r''⟩ := r'.stack (q := fun _ => W) (f := f) fun _ _ => p
  have face : (A ∪ B).face = f := by rw [face_union,b.face,union_eq_right.mpr sub]
  have width c (hc : c ∈ f) : (A ∪ B).width c = n*W := by
    calc
      _ = A.width c + B.width c := sum_union d
      _ = _ := by rw [b.width hc]; ring
  refine ⟨⟨_,_,_,_,_,p,k,face,width,e⟩,⟨subset_union_left,r.fast.1,r'',?_⟩, rfl,rfl,rfl⟩
  exact fun i b hb => r'.even i b (disjoint_right.mp e hb)

namespace Sky

variable (h : L.Sky U z A a)
include h

lemma uniform i : L.take.Uniform (lens (z i)) (zoomMicro (z i a)) :=
  fun b hb => congrArg zoomMicro (h.placed i b hb)

lemma reindex {J : Type} {V : UFrame J} (r : V.Reindex U) : L.Sky V (z ∘ r) A a where
  sub := h.sub
  anchor := h.anchor
  rocket := ⟨h.rocket.fast.reindex r,fun _ => h.rocket.even _,h.rocket.mild,h.rocket.flight.reindex r⟩
  placed i := h.placed (r i)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {j : ℕ}

lemma live (s : L.f.slots = {j}) (T : I → Terrain l y) (t : Terrain l y) :
    (land T t z).Live U L.reserve L.hull := by
  rw [← L.hull_slots] at s
  intro j hj b hb
  have : L.hull.atSlot j = L.hull := by
    ext b
    refine Badges.mem_atSlot.trans (and_iff_left_of_imp fun h => ?_)
    have g : b.slot ∈ L.hull.slots := mem_image_of_mem _ h
    simp only [s,mem_singleton] at g hj
    exact g.trans hj.symm
  rw [this] at hb
  rw [hb.unique h.rocket.fast,reserve,ite_eq_right (disjoint_left.mp L.disjoint (h.sub h.anchor))]
  exact fun n => ⟨n,le_rfl,rfl⟩

end Sky
end Livery
end OAI.NumberTheory.Langlands.LatticeModifications.Point
