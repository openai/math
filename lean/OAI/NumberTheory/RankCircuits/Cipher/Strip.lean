module
public import OAI.NumberTheory.RankCircuits.Cipher.Cover
public import OAI.NumberTheory.RankCircuits.Veil.Layer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Igneous.Rack
open Cipher EC Leaf
variable {E : Env} {r : Rack} {u : Job E} {A : Type}


structure Strip (r : Rack) (u : Job E) (A : Type) where
  hide : r.Bit → Prop
  sheet : r.Packet u → r.Mask → A
  shift : r.Mask → r.Registry u
  step : ℕ

namespace Strip
variable (S : r.Strip u A)

open Classical in
def clear (p : r.Packet u) : r.Marks u × r.Bits E :=
  (p.1, fun j => if S.hide j then 0 else p.2.1 j)

def Ready [Finite A] [Nonempty A] : Prop :=
  (S.step ∣ u.d) ∧ Uniform S.sheet ∧ Indep S.clear S.sheet

def Reads (x : r.Packet u → A) (d : Equiv.Perm (r.Packet u)) : Prop :=
  (∀ p, S.clear (d p) = S.clear p) ∧
  ∀ i η, VeilShift S.step (S.shift i) η →
    ∀ p, S.sheet (d (advance η p)) i = x p

end Strip

structure Pattern (r : Rack) (u : Job E) (A D : Type) where
  bit : r.Mask × D ↪ r.Bit
  code : (D → ZMod E.ℓ) → A
  mark : D → r.Row → Grid u.d

namespace Pattern
variable {D : Type} (P : r.Pattern u A D)

def payload (b : r.Bits E) : r.Mask → D → ZMod E.ℓ :=
  fun i j => b (P.bit (i,j))

def col (i : r.Mask) : D ↪ r.Col where
  toFun j := .inr (P.bit (i,j))
  inj' := fun _ _ h => congrArg Prod.snd (P.bit.injective (Sum.inr.inj h))

def shift (i : r.Mask) : r.Registry u := fun a =>
  Function.extend (P.col i) (fun j => P.mark j a.1) 0 a.2

theorem locate {i p} (h : P.shift i p ≠ 0) :
    ∃ j, p.2 = Sum.inr (P.bit (i,j)) ∧ P.mark j p.1 ≠ 0 := by
  unfold shift at h
  by_cases e : p.2 ∈ Set.range (P.col i)
  · obtain ⟨j,e⟩ := e
    rw [← e,(P.col i).injective.extend_apply] at h
    exact ⟨j,e.symm,h⟩
  rw [Function.extend_apply' _ _ _ e] at h
  exact (h rfl).elim

def strip (c : ℕ) : r.Strip u A where
  hide j := j ∈ Set.range P.bit
  sheet p i := P.code (P.payload p.2.1 i)
  shift := P.shift
  step := c


abbrev Residual := ({j // j ∉ Set.range P.bit} → ZMod E.ℓ)

open Classical in
def separate : r.Bits E ≃ (r.Mask → D → ZMod E.ℓ) × P.Residual :=
  (Equiv.piEquivPiSubtypeProd (· ∈ Set.range P.bit) _).trans
    ((((Equiv.ofInjective _ P.bit.injective).symm.arrowCongr (Equiv.refl _)).trans
      (Equiv.curry _ _ _)).prodCongr (Equiv.refl _))

theorem clear_same {p q : r.Packet u} (h : p.1 = q.1)
    (t : (P.separate p.2.1).2 = (P.separate q.2.1).2) (c) :
    (P.strip c).clear p = (P.strip c).clear q := by
  unfold Strip.clear
  refine Prod.ext h ?_
  dsimp only
  funext j
  split
  · rfl
  · exact congrFun t ⟨j,by assumption⟩

variable [Finite D]
omit [Finite D] in
theorem card_hide (c) :
    Nat.card {j // (P.strip c).hide j} = Nat.card r.Mask * Nat.card D := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofInjective _ P.bit.injective).symm

theorem ready [Finite A] [Nonempty A]
    (h : Cover P.code) {c} (d : c ∣ u.d) : (P.strip c).Ready := by
  have w : Uniform (fun p : r.Packet u => (p.1,P.separate p.2.1)) :=
    ((Uniform.equiv (Equiv.prodAssoc ..).symm).comp Uniform.fst).comp
      (Uniform.equiv ((Equiv.refl _).prodCongr P.separate))
  refine ⟨d, ((w.comp Uniform.snd).comp Uniform.fst).comp h.pi.uniform, ?_⟩
  have e : Uniform (fun p : r.Packet u =>
      ((p.1,(P.separate p.2.1).2), P.payload p.2.1)) :=
    (w.comp (Uniform.equiv ((Equiv.refl _).prodCongr (Equiv.prodComm ..)))).comp
      (Uniform.equiv (Equiv.prodAssoc ..).symm)
  refine (Indep.of_uniform e).of
    (fun _ _ z => P.clear_same (Prod.mk.inj z).1 (Prod.mk.inj z).2 _) ?_
  exact fun _ _ z => funext fun i => congrArg P.code (congrFun z i)

end Pattern
end Igneous.Rack
end OAI.NumberTheory.RankCircuits
