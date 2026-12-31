module

public import OAI.NumberTheory.Langlands.LatticeModifications.Calla.Compare
public import OAI.NumberTheory.Langlands.LatticeModifications.Calla.Nest
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Castle

/-!
# Retain hottest badge through aux blocks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Calla

open Supply

open Finset Point

variable {I : Type} {U : UFrame I}
variable {A : Badges} {z : I → Badge → ℕ}
variable {f : Face}


structure Glow (U : UFrame I) (A : Badges) (z : I → Badge → ℕ) (a : Badge) : Prop where
  nest : Nest U A z
  core : CoreBadge a
  fast : Fast U A z a

lemma Nest.glow (n : Nest U A z) (h : Hot U A z) : ∃ a, Glow U A z a :=
  let ⟨_,_,_,_,_,ha⟩ := h
  ⟨_,n,⟨_,_,_,_,_,rfl⟩,ha⟩

namespace Glow
variable {a : Badge} (g : Glow U A z a)
include g

lemma hot : Hot U A z := by
  obtain ⟨_,_,_,_,_,rfl⟩ := g.core
  exact ⟨_,_,_,_,_,g.fast⟩

private lemma add (r : Request)
    (hl : r.badge.lane = a.lane) (he : a.exp < r.badge.exp) :
    Glow U (insert r.badge A) z a where
  nest := g.nest.adjust
    ((forall_mem_insert ..).mpr ⟨⟨_,g.fast.1,hl⟩,fun b hb => ⟨b,hb,rfl⟩⟩)
    ((forall_mem_insert ..).mpr ⟨⟨_,rfl⟩,g.nest.requests⟩)
  core := g.core
  fast := ⟨mem_insert_of_mem g.fast.1,
    (forall_mem_insert ..).mpr ⟨fun _ => faster_of_exponent (g.nest.lane hl.symm) he, g.fast.2⟩⟩

variable {q : Col → ℚ}

/-- Like `Rocket.stack`, adding only aux request badges. -/
lemma stack (pos : ∀ c ∈ f, 0 < q c) :
    ∃ P : Badges, Armory P f q ∧ Disjoint A P ∧ Glow U (A ∪ P) z a ∧
      ∀ b ∈ P, b.lane = a.lane := by
  induction f using Finset.induction with
  | empty =>
    refine ⟨∅, ⟨by rfl, by simp, by simp⟩, by simp, ?_, by simp⟩
    simpa using g
  | @insert c f fresh ih =>
    obtain ⟨P,w,d,g',l⟩ := ih (fun _ h => pos _ (mem_insert_of_mem h))
    obtain ⟨r,n,hl,he,rfl,hq⟩ := Calla.fresh g'.core (A ∪ P) c (pos c (mem_insert_self ..))
    refine ⟨_, w.expand fresh hq, disjoint_insert_right.mpr ⟨?_,d⟩, ?_,
      (forall_mem_insert ..).mpr ⟨hl,l⟩⟩
    · exact fun h => n (mem_union_left _ h)
    · rw [union_insert]
      exact g'.add _ hl he

end Glow

variable {q : Col → ℚ} {P : Badges}

lemma arm_face (w : Armory P f q) (sub : A.face ⊆ f) : (A ∪ P).face = f := by
  have eq : (A ∪ P).face = A.face ∪ P.face := image_union ..
  rw [eq, w.face, union_eq_right.mpr sub]

lemma arm_width (w : Armory P f q) (d : Disjoint A P) {c} (hc : c ∈ f) :
    (A ∪ P).width c = A.width c + q c := by
  rw [←w.width hc]
  exact sum_union d

/-- Free landing at larger positive widths (unit widths rational). -/
lemma Glow.land {a} (g : Glow U A z a) (sub : A.face ⊆ f) (y : Col → ℚ)
    (gt : ∀ c ∈ f, A.width c < y c) :
    ∃ W : Badges, A ⊆ W ∧ W.face = f ∧ (∀ c ∈ f, W.width c = y c) ∧ Glow U W z a := by
  obtain ⟨P,w,d,g',-⟩ := g.stack (q := fun c => y c - A.width c)
    (f := f) (fun c hc => sub_pos.mpr (gt c hc))
  refine ⟨_, subset_union_left, arm_face w sub, ?_, g'⟩
  intro c hc
  rw [arm_width w d hc]
  exact add_sub_cancel ..

end OAI.NumberTheory.Langlands.LatticeModifications.Calla
