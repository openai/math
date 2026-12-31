module

public import OAI.NumberTheory.Langlands.LawObservations
import OAI.NumberTheory.Langlands.Law.Schur
import OAI.NumberTheory.Langlands.Length.LengthBasic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! # Recovering an `End`-representation by tests -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac
open bip

variable {B C D E : Ac.{0}} {X : C}

namespace RespectsSplit

@[instance_reducible] def gates (u : B) : Fmt B (Fin 4) :=
  ⟨bip u u, bip u u, ![fst ≫ₐ inl, fst ≫ₐ inr, snd ≫ₐ inl, snd ≫ₐ inr]⟩

variable {r : ∀ {x y : D}, Mor x y → ℝ} (hr : RespectsSplit r)

private theorem gates_aux {s t : D} (a b c d : Mor s t) :
    r (desc (lift a b) (lift c d)) =
    r (show Mor (bip s s) (bip t t) from
       fst ≫ₐ a ≫ₐ inl + (fst ≫ₐ b ≫ₐ inr) + (snd ≫ₐ c ≫ₐ inl) + (snd ≫ₐ d ≫ₐ inr)) := by
  congr 1
  apply ext_out <;> apply ext_in <;> simp [Mor.seq_add, Mor.add_seq]

include hr
theorem gates_eq (H : BiAF C B D) (u : B) (a b c d : Mor X X) :
    r (Fmt.pair H ⟨X,X,![a,b,c,d]⟩ (gates u)) =
    r (desc (lift (H.map a (aid u)) (H.map b (aid u)))
            (lift (H.map c (aid u)) (H.map d (aid u)))) := by
  change _ = r (desc (lift (show Mor ((H.left X) u) ((H.left X) u) from H.map a (aid u)) _) _)
  rw [gates_aux (r:=r)]
  let e := (H.left X).bipIso u u
  rw [← hr.post_iso e.symm (_+_), ← hr.pre_iso e (_ ≫ₐ _)]
  congr 1
  simp [gates, Fmt.pair, Fin.sum_univ_succ, Mor.add_seq, Mor.seq_add, e]
  simp [BiAF.left, ← H.map_seq, add_assoc]


theorem schur {W : D} (g f : Mor W W) :
    r (desc (lift (aid _) g) (lift f (f ≫ₐ g))) = r (aid W) := by
  let i := lift (aid _) g
  let p := desc (aid _) f
  calc
    _ = r (p ≫ₐ i) := by rw [show p = _ from rfl, desc_seq, Mor.aid_seq, seq_lift, Mor.seq_aid]
    _ = r i := hr.pre (i := inl) (by simp [p]) _
    _ = _ := by simpa using hr.post (i := i) (p := fst) (by simp [i]) (aid W)

end RespectsSplit

/-- Data of desired restricted-coefficient extension. -/
structure PortTarget (C B D : Ac.{0}) where
  H : BiAF C B D
  r : ∀ {x y : D}, Mor x y → ℝ
  hr : RespectsSplit r
  u : B

namespace PortTarget

variable [Abel E] [Measured E] (P : PortTarget C B D)
  (K : BiAF E B E) {S T : E} (v : Mor X X → Mor S T)

def cost (X : C) := P.r (aid (P.H X P.u))

def Matches : Prop :=
  ∀ (n : ℕ) (a : Fin n → Mor X X) (b : Fmt B (Fin n)),
    (len E).rk (Fmt.pair K ⟨S,T,fun i => v (a i)⟩ b) =
    P.r (Fmt.pair P.H ⟨X,X,a⟩ b)

def SeesUnit : Prop :=
  ∀ {S T : E} (f : Mor S T), (len E).rk (K.map f (aid P.u)) = (len E).rk f

variable {P K v}
namespace SeesUnit
variable (hu : P.SeesUnit K)
include hu

theorem inj {f g : Mor S T} (h : K.map f (aid P.u) = K.map g (aid P.u)) : f = g := by
  rw [← sub_eq_zero, ← (len_faithful E).rk_eq_zero, ← hu, (len_faithful E).rk_eq_zero]
  exact show (K.right P.u).map _ = 0 from by rw [AF.map_sub]; exact sub_eq_zero.mpr h

theorem len_eq (S : E) : len E (K S P.u) = len E S := by
  simpa using hu (aid S)

end SeesUnit

namespace Matches
variable (hu : P.SeesUnit K)

include hu

theorem rk_aid (h : P.Matches K v) :
    (len E).rk (v (aid X)) = P.cost X := by
  rw [← hu]
  have g := h 1 (fun _ => aid X) (.one (aid P.u))
  unfold Fmt.one at g
  simpa [Fmt.pair, cost] using g

theorem normalize (h : P.Matches K v)
    (hs : len E S = P.cost X) (ht : len E T = P.cost X) :
    ∃ w : Mor X X → Mor S S, P.Matches K w ∧ w (aid X) = aid S := by
  have hi : (v (aid X)).IsIso := by rw [(len_faithful E).isIso_iff, h.rk_aid hu, hs, ht]; simp
  let e := hi.iso
  refine ⟨fun f => v f ≫ₐ e.inv, ?_, e.hom_inv⟩
  intro n a b
  rw [← h]
  let d : Fmt.Iso (⟨S,T,fun i => v (a i)⟩ : Fmt E (Fin n)) ⟨S,S,fun i => v (a i) ≫ₐ e.inv⟩ :=
    ⟨.refl _, e.symm, fun _ => (Mor.aid_seq _).symm⟩
  exact ((len E).respectsSplit.sq _ _ (Fmt.pair_iso K d (.refl b))).symm

omit hu in
theorem zero_val (h : P.Matches K v) :
    P.r (0 : Mor (P.H X P.u) (P.H X P.u)) = 0 := by
  have g := h 0 Fin.elim0 ⟨P.u,P.u,Fin.elim0⟩
  simpa [Fmt.pair] using g.symm

omit hu in
private theorem bimap_neg (H : BiAF C B D) {Y : C} {a b : B} (f : Mor X Y) (g : Mor a b) :
    H.map f (-g) = -(H.map f g) :=
  let F : Mor a b →+ Mor (H X a) (H Y b) := AddMonoidHom.mk' (H.map f) (H.map_add f)
  F.map_neg _

theorem add (h : P.Matches K v) (f g : Mor X X) :
    v (f+g) = v f + v g := by
  have e := h 3 ![f+g,f,g] ⟨P.u,P.u,![aid _, -(aid _), -(aid _)]⟩
  simp [Fmt.pair, Fin.sum_univ_succ, bimap_neg, BiAF.add_map] at e
  apply hu.inj
  rw [K.add_map, ← sub_eq_zero, ← (len_faithful E).rk_eq_zero]
  rw [sub_eq_add_neg, neg_add, e]
  rw [← neg_add, add_neg_cancel, h.zero_val]


theorem seq {v : Mor X X → Mor S S} (h : P.Matches K v) (ha : v (aid X) = aid S)
    (f g : Mor X X) :
    v (f ≫ₐ g) = v f ≫ₐ v g := by
  apply Eq.symm
  apply hu.inj
  have e := h 4 ![aid X, g, f, f ≫ₐ g] (RespectsSplit.gates P.u)
  rw [show (fun i => v (![aid X, g, f, f ≫ₐ g] i)) =
      ![v (aid X), v g, v f, v (f ≫ₐ g)] from by funext i; fin_cases i <;> rfl,
    (len E).respectsSplit.gates_eq, P.hr.gates_eq, ha,
    K.map_aid, P.H.map_aid] at e
  have b : P.H.map (f ≫ₐ g) (aid P.u) =
      P.H.map f (aid P.u) ≫ₐ P.H.map g (aid P.u) := (P.H.right P.u).map_seq ..
  rw [b, P.hr.schur] at e
  rw [show K.map (v f ≫ₐ v g) (aid P.u) = _ from (K.right P.u).map_seq (v f) (v g)]
  rw [← schur_id_iff]
  refine e.trans (?_ : P.cost X = len E (K S P.u))
  rw [← h.rk_aid hu, ha, Length.rk_aid, hu.len_eq]

end Matches
end PortTarget
end OAI.NumberTheory.Langlands.Law

