module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Express

/-!
# Express billing with arbitrary shifts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology


open scoped Ac
universe u
variable {I : Type u} {U : UFrame I}
variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [Serre.Available.{u}]
variable {P : Depot I} {v : Viewport U} {X Y Z : Aerial C}

structure Stamp (P : Depot I) where
  d : I → ℝ
  d_nonneg : ∀ i, 0 ≤ d i
  rate : ∀ i, P.racks i → ℝ
  rate_nonneg : ∀ i j, 0 ≤ rate i j

def Stamp.ofTable (v : Viewport U) (t : P.Table) : Stamp P where
  d i := v.width i * t.cash
  d_nonneg _ := mul_nonneg (v.width_pos _).le t.nonneg
  rate := t.rate v
  rate_nonneg := t.rate_nonneg v

section
variable (S : Sound U) (d : I → ℝ) {A B : ∀ i, C i}

abbrev delay (A : ∀ i, C i) : Mor (S.base A) (S.base A) :=
  S.map (fun i => tau (d i) _)

lemma delays (x : Sb (S.base A)) : (delay S d A).push x ≤ x := by
  obtain ⟨x, rfl⟩ := S.sub_surjective x
  rw [delay, ← S.sub_push]
  exact S.sub_mono (.of_forall fun _ => push_tau_le ..)

lemma commutes (f : ∀ i, Mor (A i) (B i)) (x : Sb (S.base A)) :
    (delay S d B).push ((S.map f).push x) = (S.map f).push ((delay S d A).push x) := by
  obtain ⟨x, rfl⟩ := S.sub_surjective x
  simp only [delay, ← Sound.sub_push]
  congr 1
  funext i
  rw [← Mor.seq_push, ← Mor.seq_push, tau_nat]
end

namespace Stamp
variable (v X) (x y z : Stamp P)

def Adds :=
  (∀ i, z.d i = x.d i + y.d i) ∧
    ∀ i r, z.rate i r = x.rate i r + y.rate i r

omit [Serre.Available] in
lemma adds {t u w : P.Table} (h : Depot.Table.Adds t u w) :
    (ofTable v t).Adds (ofTable v u) (ofTable v w) := by
  unfold Adds ofTable Depot.Table.rate
  dsimp only
  exact ⟨fun _ => by rw [h.1, mul_add],
    fun _ _ => by rw [h.1, h.2, add_sub_add_comm, mul_add]⟩

def check (i) : Mor (P.bus v X i) (X.bus v i) :=
  Diagonal.bill _ (x.rate i)

def cash : Mor (P.base v X) (P.base v X) := delay (X.sound v) x.d _
def bill : Mor (P.base v X) (X.base v) := (X.sound v).map (x.check v X)

end Stamp

structure Envelope (P : Depot I) (v : Viewport U) (X : Aerial C) where
  stamp : Stamp P
  thin : Sb (P.base v X)
  floor : Sb (X.base v)
  full : (stamp.bill v X).pull floor ⊓ thin = (stamp.cash v X).pull ⊥ ⊓ thin

namespace Envelope

open CategoryTheory.Langlands

variable (x : Envelope P v X) (y : Envelope P v Y) (z : Envelope P v Z)

def post : Post (P.base v X) (X.base v) :=
  ⟨x.stamp.cash v X, x.stamp.bill v X, x.floor, x.thin, x.full⟩

lemma slide (d : I → ℝ) {u} (hu : u ≤ x.post.range) :
    (delay (X.sound v) d _).push (x.post.send u) ≤
    x.post.send ((delay (X.sound v) d _).push u) :=
  x.post.slide _ _ (delays ..) (delays ..) (commutes _ d _) (commutes _ d _) hu

variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]

def Writes (s : Aerial.Sends X Y Z) :=
  x.stamp.Adds y.stamp z.stamp ∧
  (s.split v).Test x.floor y.floor z.floor ∧
  ∃ u w, x.post.Shield u ∧ y.post.Shield w ∧
    (P.split v s).Test u (y.post.zero w) z.thin ∧
    (P.split v s).Test (x.post.zero u) w z.thin

variable {x y z} {s : Aerial.Sends X Y Z}

lemma Writes.express (h : x.Writes y z s) :
    ∃ u w, x.post.Express y.post z.post (P.split v s).ram (s.split v).ram u w := by
  obtain ⟨ha,hf,u,w,hx,hy,hl,hr⟩ := h
  let R := fun i => (P.arrow v s i).staram
  refine ⟨u,w,?_,?_,hf,hx,hy,hl,hr⟩
  · refine RAM.ultraDual_compat (P.base v X) (P.base v Y) (P.base v Z) R
      (P.base v X) (P.base v Y) (P.base v Z) R
      (fun i => tau (x.stamp.d i) _) (fun i => tau (y.stamp.d i) _) (fun i => tau (z.stamp.d i) _)
      ?_
    intro i a b c
    dsimp [R]
    erw [Mor.staram_tau_left, Mor.staram_tau_right, ha.1,
      tau_add (x.stamp.d_nonneg _) (y.stamp.d_nonneg _), Mor.seq_push]
    rfl
  · refine RAM.ultraDual_compat (X.base v) (Y.base v) (Z.base v) (s.raw v)
      (P.base v X) (P.base v Y) (P.base v Z) R
      (x.stamp.check v X) (y.stamp.check v Y) (z.stamp.check v Z) ?_
    intro i
    exact (P.arrow v s i).staram_compat (prefArrow _ _) (Diagonal.square_bill _ _ _ _
      (x.stamp.rate_nonneg i) (y.stamp.rate_nonneg i) (ha.2 i))

end Envelope

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
