module

public import OAI.NumberTheory.Langlands.LatticeModifications.Outskirt.Relay
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Point
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pocket

/-!
# Across an individual Lens: criterion for Works
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Outskirt.Through

open PIT Supply
open scoped Ac
set_option autoImplicit false

variable [Serre.Available.{0}] {I : Type} {M N : Machine I} {p : Lamps M} {q : Lamps N}
variable {i : I} {U : UFrame I} {L : Lens (p i).eye U (fun j => (q j).eye)}
variable (C : L.Grade (M.R i) N.R) (A : Tokens)

def Tint (a : (p i).Cut (M.V i A)) (b : (q i).Cut (N.V i A)) : Prop :=
  ∃ t, (L.clasp (C.v (deg A))).Tints a t ∧ t i = b

theorem exists_tint (a) : ∃ b, Tint C A a b := by
  obtain ⟨t,ht⟩ := (L.clasp (C.v (deg A))).exists_tints a
  exact ⟨_,t,ht,rfl⟩

structure Payment (u : EntryCoin M i A) (v : EntryCoin N i A) : Prop where
  mint : Mint M i A u ∧ Mint N i A v
  matched : ∃ w, L.Rel L.unit (C.v (deg A)) u w ∧ w i = v

def Honest {B : Bench} (r : Lamp B) :=
  ∀ {X : r.C} (a b : Sb X), r.ν (a.defect b) = gap a b

variable {C A}

private theorem put_rel {B D : Tokens} (e : deg A + deg D = deg B)
    {u : EntryCoin M i D} {v : ∀ j, EntryCoin N j D} (m : L.Rel L.unit (C.v (deg D)) u v) :
    L.Rel (C.v (deg A)) (C.v (deg B)) (put M i A D B u)
      (fun j => put N j A D B (v j)) := by
  simp only [put, M.mul_grade _ e, N.mul_grade _ e]
  exact (L.runit_inv _).rel.seq ((m.wl _).seq (C.mul e).rel)

private theorem Tint.unique {a b b'} (h : Tint C A a b) (h' : Tint C A a b')
    (pt : U.f = pure i) : b = b' := by
  obtain ⟨t,ht,rfl⟩ := h
  obtain ⟨t',ht',rfl⟩ := h'
  exact ht.unique ht' pt

variable (C)

theorem works (pt : U.f = pure i) (one : L.r = 1) (hp : Honest (p i)) (hq : Honest (q i))
    {u : Cash M} {v : Cash N} {g : Maps p q} {P : Plate p} {Q : Plate q} {K : Kit}
    (hg : ∀ A a, Tint C A a (g i A a))
    (plates : ∀ A, A ⊆ K.tokens → A.Plain → Tint C A (P.cut i A) (Q.cut i A))
    (pay : ∀ A, A ⊆ K.tokens → A.Steps → Payment C A (u i A) (v i A)) :
    Works u v g P Q i K where
  cost {A} _ _ a b := by
    obtain ⟨s,hs,es⟩ := hg A a
    obtain ⟨t,ht,et⟩ := hg A b
    rw [hq, hp, ← es, ← et]
    exact hs.gap ht (one ▸ L.scales) pt
  plate h p := (hg _ _).unique (plates _ h p) pt
  mint h p := (pay _ h p).mint
  push {A D B} d e h _ st a := by
    subst B
    refine (hg _ _).unique ?_ pt
    obtain ⟨t,ht,et⟩ := hg A a
    obtain ⟨w,hw,ew⟩ := (pay D ((Finset.subset_union_right (s₁ := A)).trans h) st).matched
    rw [← ew, ← et]
    exact ⟨_, ht.push (put_rel (deg_union d).symm hw).clasp L.scales.exact, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Outskirt.Through
