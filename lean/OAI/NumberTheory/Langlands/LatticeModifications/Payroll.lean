module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Cash
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous

/-!
# Worker payroll

Splitting off one radial worker and a cold bank, possibly leaving
a third (free) factor. Also one-chip cashing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open Seed Lab

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg} {ch : Chassis c}
  {m : Micro} {K : LabelKit} {R : RateAtlas K} [GenericKit.{0}]
  {p : Nat.Primes} {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C}

namespace Vox

def bank (D : Vox R p C) (x : Chip) (B : Finset m.Leaf) (s : ∀ j, ch.Songs p m j) :=
  D.weave.tuck (fun j => D.leaf x (s j) 0) B

lemma RankLaw.rk_bank (h : D.RankLaw) (x : Chip) (B : Finset m.Leaf) (s : ∀ j, ch.Songs p m j)
    (hv : ∀ j ∈ B, (D.vibe (s j)).Taut x) :
    rk (D.bank x B s) = m.leafTail 0 ^ B.card := by
  rw [bank, Weaver.tuck, h.weave.weave]
  have g (j : B) := h.rk_leaf x (s j) 0 (hv j j.property)
  simp only [g, Finset.prod_const, Finset.card_univ, Fintype.card_coe]

lemma RankLaw.rk_hands (h : D.RankLaw) (x : Chip) (b : TrimBits)
    (s : ∀ j, ch.Songs p m j)
    (hv : ∀ j ∈ b.hands m, (D.vibe (s j)).Taut x) :
    rk (D.hands x b s) = b.wages m :=
  h.rk_bank _ _ _ hv

end Vox

variable [LocalCore C] [SemTensor C] [TailTensor C]
  [VelocityKit.{0}] {v : Vocalist R p C}

namespace Seed

section

variable [Subsingleton (Eval C)] {I : Type*} [Fintype I]
  {H u u' e e' : ℝ} {ℓ ℓ' : I → ℝ} {i : I}
  (x : Chip) (s : I → ∀ j, ch.Songs p m j)

lemma payroll_merge {A B Z : Finset m.Leaf} (h : CatWords A B Z)
    (hA : Billed H (v.vox.bank x A ∘ s) (m.leafTail 0 ^ A.card) i ℓ u e)
    (hB : Billed H (v.vox.bank x B ∘ s) (m.leafTail 0 ^ B.card) i ℓ' u' e') :
    Billed H (v.vox.bank x Z ∘ s) (m.leafTail 0 ^ Z.card) i (ℓ+ℓ') (u+u') (e+e') := by
  let g := stack.merge (ch.leafLab R x m) h
  have eq : v.vox.bank x Z ∘ s = fun a =>
      v.rep.fiber.sub.act g (v.rep.fiber.sub.mul
        ((v.vox.bank x A ∘ s) a) ((v.vox.bank x B ∘ s) a)) :=
    funext fun a => (v.vox.weave.tuck_merge (fun j => v.vox.leaf x (s a j) 0) h).symm
  have size : Z.card = A.card + B.card := by rw [← h.eq, Finset.card_union_of_disjoint h.disj]
  rw [eq, size, pow_add]
  exact (hA.mul v.rep hB).act v.rep g

lemma payroll (b : TrimBits) (hr : v.vox.RankLaw)
    (j : m.Leaf) (hj : j ∈ b.hands m)
    (B : Finset m.Leaf) (hb : B ⊆ b.hands m) (hne : j ∉ B)
    (hv : ∀ a k, k ∈ b.hands m → (v.vox.vibe (s a k)).Taut x)
    (hH : 0 < H)
    (radial : Charge H (fun a => genRed H (v.vox.leaf x (s a j) 0)) (m.leafTail 0) i ℓ u e)
    (cold : Charge H (fun a => genRed H (v.vox.bank x B (s a))) (m.leafTail 0 ^ B.card)
      i ℓ' u' e') :
    Billed H (v.vox.hands x b ∘ s) (b.wages m) i (ℓ+ℓ') (u+u') (e+e') := by
  let both := {j} ∪ B
  have h₁ : CatWords {j} B both := ⟨by simpa, rfl⟩
  let rest := b.hands m \ both
  have h₂ : CatWords both rest (b.hands m) := by
    refine ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset ?_⟩
    exact Finset.union_subset (Finset.singleton_subset_iff.mpr hj) hb
  have hj' : Billed H (v.vox.bank x {j} ∘ s) (m.leafTail 0 ^ ({j} : Finset _).card)
      i ℓ u e := by
    let g := (stack.single (ch.leafLab R x m) j).symm
    have eq : v.vox.bank x {j} ∘ s = fun a =>
        v.rep.fiber.sub.act g (v.vox.leaf x (s a j) 0) :=
      funext fun a => v.vox.weave.tuck_single (fun k => v.vox.leaf x (s a k) 0) j
    rw [eq, Finset.card_singleton, pow_one]
    apply Billed.act v.rep _ g
    exact billed hH radial (fun a => (hr.rk_leaf _ _ _ (hv a j hj)).le)
  have hb' := billed hH cold (fun a => (hr.rk_bank _ _ _ (fun k hk => hv a k (hb hk))).le)
  have br := payroll_merge x s h₂ (payroll_merge x s h₁ hj' hb')
    (.free hH fun a => hr.rk_bank _ _ _ (fun k hk => hv a k (Finset.mem_sdiff.mp hk).1))
  simp only [add_zero] at br
  exact br

end

lemma cash_chip
    {G I : Type*} [Fintype G] [Fintype I] {q : Coupon G}
    {H h k err slip toll δ : ℝ}
    (x : Chip) (s : G × I → ∀ j, ch.Songs p m j)
    (b : TrimBits) (hb : b.scan) (a : ℝ)
    (tr : q.Trial (fun i => genRed H (v.vox.leaf x (s i none) a))
      (m.leafTail a) k err)
    (wage : q.Stakes H (fun i => genRed H (v.vox.hands x b (s i))) (b.wages m) slip toll)
    (bal : q.Balanced I k err slip toll δ)
    (hd : h ≤ H) (reach : ∀ g, H - h ≤ q.down g) :
    let pack (c : ℝ) := Finset.univ.sup fun i => genTail H c (v.vox.chip x b (s i) a)
    (1-δ) * (H-h) * (Fintype.card G * k) * b.lot m a ≤ gap (pack H) (pack h) := by
  refine le_trans ?_ (cash v.rep (fun i => v.vox.hands x b (s i))
    (fun i => v.vox.leaf x (s i none) a) (fun i => v.vox.chip x b (s i) a)
    (ch.fasten R x m b hb) (fun _ => v.vox.fasten _ _ _ hb _) tr bal hd reach wage)
  rw [TrimBits.lot_split _ _ hb]
  exact le_of_eq (by ring)

end Seed
end OAI.NumberTheory.Langlands.LatticeModifications
