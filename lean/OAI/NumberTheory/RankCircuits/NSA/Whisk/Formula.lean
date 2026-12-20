module
public import OAI.NumberTheory.RankCircuits.NSA.Whisk.Test

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

open Filter Growth

namespace Whisk

structure Flake where
  amount : ℝˢ

def fspace : Space where
  Carrier := Flake
  plot f := ∃ e, Plot e ∧ ∀ᶠ q in check, ∀ i, (f i).amount =ₐ[q] e i
  empty h _ := ⟨fun _ => 0, by legal, Eventually.of_forall fun _ i => (h ⟨i⟩).elim⟩
  reindex := by
    rintro I J x ⟨e,he,h⟩ r
    exact ⟨_,he.reindex r,h.mono fun _ u j => u (r j)⟩
  patch := by
    classical
    rintro I p x y z ⟨e,le,he⟩ ⟨d,ld,hd⟩ h k
    refine ⟨fun i => if i ∈ p then e i else d i, by legal, (he.and hd).mono ?_⟩
    rintro q ⟨xe,yd⟩ i
    beta_reduce
    split
    · rename_i hi; rw [h _ hi]; exact xe _
    · rename_i hi; rw [k _ hi]; exact yd _

instance : Law Flake fspace where code := id

@[legal] theorem legal_flake : Legal Flake.mk := by
  legal_intro I x lx
  exact ⟨x,lx,Eventually.of_forall fun q i => by change x i =ₐ[q] x i; trop⟩

variable {G : Scale}

theorem through (h : ⊥ < G) : ∀ᶠ q in check, G.Mod q :=
  eventually_sup.mpr ⟨eventually_pure.mpr (by trop), (swell_lt G h).mono fun _ e => by trop⟩

@[legal high] theorem legal_res (h : ⊥ < G) :
    Legal (fun x : G.R => Flake.mk x.val) := by
  legal_intro I x lx
  obtain ⟨e,he⟩ := lx.asLegal.approxRes
  exact ⟨_,by legal,(through h).mono fun q w i => show (x i).val =ₐ[q] e i from by
    rtrop only [he i,w]⟩

namespace Test

def le (x y : Flake) : Test := ⟨fun q => x.amount ≤ₐ[q] y.amount⟩

def much (x y : ℝˢ) : Test := ⟨fun q => x ≺ₐ[q] y⟩

def big (x : Flake) : Test := ⟨fun q => 1 ≺ₐ[q] x.amount⟩

@[legal] theorem legal_le : Legal le := by
  legal_intro I x lx y ly
  obtain ⟨e,le',he⟩ := lx
  obtain ⟨d,ld,hd⟩ := ly
  refine ⟨fun i => max (e i - d i) 0, by legal,(he.and hd).mono ?_⟩
  rintro q ⟨a,b⟩ i
  change (x i).amount ≤ₐ[q] (y i).amount ↔ max (e i - d i) 0 ≺ₐ[q] 1
  trop only [show (x i).amount =ₐ[q] e i from a i,show (y i).amount =ₐ[q] d i from b i]


@[legal] theorem legal_big : Legal big := by
  legal_intro I x lx
  obtain ⟨e,le,he⟩ := lx
  refine ⟨fun i => (max 1 |e i|)⁻¹,by legal,he.mono ?_⟩
  intro q a i
  change 1 ≺ₐ[q] (x i).amount ↔ (max 1 |e i|)⁻¹ ≺ₐ[q] 1
  trop only [show (x i).amount =ₐ[q] e i from a i]

@[legal] theorem legal_much : Legal much := by
  legal_intro I x lx y ly
  refine ⟨fun i => if y i = 0 then 1 else x i / y i, by legal,Eventually.of_forall ?_⟩
  intro q i
  change x i ≺ₐ[q] y i ↔ (if y i = 0 then 1 else x i / y i) ≺ₐ[q] 1
  split <;> trop


universe u

def neg (p : ℝˢ → Prop) : Test := mk fun q => ¬p q

variable {p r : ℝˢ → Prop} {ι : Sort u} {s : ℝˢ → ι → Prop}

@[whisk_ops low] theorem mk_const (a : Prop) : mk (fun _ => a) = const a := rfl

@[whisk_ops low] theorem neg_const (a : Prop) : neg (fun _ => a) = const (¬a) := rfl

@[whisk_ops] theorem mk_and : mk (fun q => p q ∧ r q) = both (mk p) (mk r) := rfl

@[whisk_ops] theorem mk_or : mk (fun q => p q ∨ r q) = either (mk p) (mk r) := rfl

@[whisk_ops] theorem mk_all :
    mk (fun q => ∀ i, s q i) = all (fun i => mk fun q => s q i) := rfl

@[whisk_ops] theorem mk_some :
    mk (fun q => ∃ i, s q i) = some (fun i => mk fun q => s q i) := rfl

@[whisk_ops high] theorem mk_imp :
    mk (fun q => p q → r q) = either (neg p) (mk r) := by
  ext; exact imp_iff_not_or

@[whisk_ops] theorem mk_nn : neg (fun q => ¬p q) = mk p := by ext; exact not_not

@[whisk_ops] theorem mk_nand :
    neg (fun q => (p q ∧ r q)) = either (neg p) (neg r) := by
  ext; exact not_and_or

@[whisk_ops] theorem mk_nor :
    neg (fun q => (p q ∨ r q)) = both (neg p) (neg r) := by
  ext; exact not_or


@[whisk_ops] theorem mk_nall :
    neg (fun q => ∀ i, s q i) = some (fun i => neg fun q => s q i) := by
  ext; exact not_forall

@[whisk_ops] theorem mk_nsome :
    neg (fun q => ∃ i, s q i) = all (fun i => neg fun q => s q i) := by
  ext; exact not_exists

@[whisk_ops high] theorem mk_nimp :
    neg (fun q => (p q → r q)) = both (mk p) (neg r) := by
  ext; exact Classical.not_imp

variable {x y : ℝˢ}

@[whisk_ops] theorem mk_le : mk (fun q => x ≤ₐ[q] y) = le ⟨x⟩ ⟨y⟩ := rfl

@[whisk_ops] theorem mk_eq :
    mk (fun q => x =ₐ[q] y) = both (le ⟨x⟩ ⟨y⟩) (le ⟨y⟩ ⟨x⟩) := by
  ext q; change x =ₐ[q] y ↔ x ≤ₐ[q] y ∧ y ≤ₐ[q] x
  trop

@[whisk_ops] theorem mk_much : mk (fun q => x ≺ₐ[q] y) = much x y := rfl

@[whisk_ops high] theorem mk_small : mk (fun q => x ≺ₐ[q] 1) = mk (fun q => x =ₐ[q] 0) := by
  ext q; change x ≺ₐ[q] 1 ↔ x =ₐ[q] 0
  trop

@[whisk_ops high] theorem mk_big : mk (fun q => 1 ≺ₐ[q] x) = big ⟨x⟩ := rfl

@[whisk_ops] theorem mk_ngrow : neg (fun q => x ≼ₐ[q] y) = mk (fun q => y ≺ₐ[q] x) := rfl

end Test

scoped macro "whisk_solve" : tactic =>
  `(tactic| (simp only [whisk_ops]; legal))

/-- For a goal `∀ᶠ q in Swell, P q`, try reducing to `P 2` by overspill. -/
scoped macro "whisk" : tactic =>
  `(tactic| refine Whisk.overspill (by whisk_solve) ?_)

end Whisk

open Whisk
