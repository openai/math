module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Market
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WeightBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Face
public import OAI.NumberTheory.Langlands.LatticeModifications.Hecke
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portrait
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Box
public import OAI.NumberTheory.Langlands.Plaques.StoneFlood

/-!
# The label plaques picked out by a sector test at an exceptional component
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open Set Plaques MulOpposite

namespace Roster

abbrev Seal (R : Roster) (a : ℕ) := Postmark R.p R.k R.n R.σ a

variable (R : Roster)

lemma wtDiag_unit {j : R.J} (h : j ∈ J.unit ..) :
    R.wtDiag j ∈ R.JBox :=
  R.mem_JBox.mpr (fun _ => h)

lemma wtDiag_surjective [Subsingleton R.I] (i : R.I) :
    Function.Surjective R.wtDiag :=
  fun j => ⟨j i, funext (fun _ => congrArg j (Subsingleton.elim ..))⟩

/-- All colliding translates lie in the patrol; the test level is small
enough to lie in every translate of the integral subgroup. -/
structure Framed (a : ℕ) (U : Subgroup R.JAll) (O : Set R.JAll) : Prop where
  patrol {j k : R.J} : (J.gauge j).Bounded a → (J.gauge k).Bounded a →
    R.pitch j = R.pitch k → R.wtDiag (j * k⁻¹) ∈ O
  small {j : R.J} : (J.gauge j).Bounded a →
    ∀ k ∈ U, (R.wtDiag j)⁻¹ * k * R.wtDiag j ∈ R.JBox

end Roster

namespace Setting

variable {R : Roster} (D : Setting R) {a : ℕ}

/-- Stone-label event corresponding to a postmark. -/
def win (δ : ℤ) (b : Set D.D) (z : R.Seal a) : Set D.Stone :=
  {d | ∃ j : R.J, R.pitch j = δ ∧ z.Seal j ∧ op (R.wtDiag j)⁻¹ • d ∈ D.plaques.extend b}

variable {D}
    (i : R.I)
    [PostmarkAPI R.p R.k R.n R.E]

include i in
lemma win_disjoint {U : Subgroup R.JAll} {O}
    (F : R.Framed a U O)
    (δ) {b} (coin : D.plaques.Coin U O b) :
    Pairwise (fun z w : R.Seal a => Disjoint (D.win δ b z) (D.win δ b w)) := by
  intro z w ne
  apply disjoint_left.2
  rintro d ⟨j,rfl,s,h⟩ ⟨k,e,t,g⟩
  have hU : R.wtDiag (j * k⁻¹) ∈ U := by
    by_contra hu
    have clash := D.plaques.extend_independent (D.plaques.sub coin.small) coin.indep _
      ⟨F.patrol s.bounded t.bounded e.symm,hu⟩
    apply disjoint_left.1 clash h
    rwa [mem_preimage, ← mul_smul, ← op_mul, map_mul, inv_mul_cancel_left, map_inv]
  have hbox := F.small t.bounded _ hU
  rw [map_mul,map_inv,mul_assoc,mul_assoc,inv_mul_cancel,mul_one] at hbox
  exact ne (s.unique (t.iff.mpr (R.mem_JBox.mp hbox i)))

private lemma pitch_eq {z : R.Seal a} {j k : R.J} (h : z.Seal j) (g : z.Seal k) :
    R.pitch j = R.pitch k := by
  have he := R.pitch_unit _ (h.iff.mp g)
  rw [Ground.pitch_mul,Ground.pitch_inv] at he
  omega

lemma win_empty {δ} (b) {z : R.Seal a} {j} (h : z.Seal j)
    (ne : R.pitch j ≠ δ) :
    D.win δ b z = ∅ :=
  eq_empty_iff_forall_notMem.mpr (by rintro _ ⟨_,rfl,g,_⟩; exact ne (pitch_eq h g))

variable [Subsingleton R.I]

include i in
lemma win_at (b) {z : R.Seal a} {j} (h : z.Seal j) :
    D.win (R.pitch j) b z = flood R.JBox ((op (R.wtDiag j)⁻¹ • ·) ⁻¹' D.plaques.extend b) := by
  ext d
  constructor
  · rintro ⟨k,-,g,t⟩
    refine ⟨_, R.wtDiag_unit (g.iff.mp h), ?_⟩
    rwa [mem_preimage, ← mul_smul, ← op_mul, map_mul, mul_inv_cancel_right, map_inv]
  · rintro ⟨l,hl,t⟩
    obtain ⟨k,rfl⟩ := R.wtDiag_surjective i l
    have g : z.Seal (j * k⁻¹) := h.iff.mpr <| by
      rw [inv_mul_cancel_left]
      exact Subgroup.inv_mem _ (R.mem_JBox.mp hl i)
    refine ⟨_, pitch_eq g h, g, ?_⟩
    rwa [map_mul, map_inv, mul_inv_rev, inv_inv, op_mul, mul_smul]

include i
lemma win_fixed (δ) (b) (z : R.Seal a) :
    Fixed R.JBox (D.win δ b z) := by
  obtain ⟨j,h⟩ := PostmarkAPI.exists_seal z
  by_cases e : R.pitch j = δ
  · rw [← e, win_at i _ h]
    exact fixed_flood _ _
  rw [win_empty _ h e]
  exact fun _ _ => rfl

variable [R.Valid]

lemma win_at_extend (b) {z : R.Seal a} {j} (h : z.Seal j) :
    D.win (R.pitch j) b z =
      D.plaques.extend (flood R.JBox ((op (R.wtDiag j)⁻¹ • ·) ⁻¹' b)) := by
  rw [win_at i _ h, D.plaques.extend_flood R.JBox_co.isCompact, extend_smul]

lemma win_clopen (δ) {b} (hb : b ∈ D.plaques.small) (z : R.Seal a) :
    IsClopen (D.win δ b z) := by
  obtain ⟨j,h⟩ := PostmarkAPI.exists_seal z
  by_cases e : R.pitch j = δ
  · rw [← e, win_at_extend i _ h]
    exact D.plaques.clopen_extend (D.plaques.sub
      (flood_small R.JBox_co.isCompact (D.plaques.trans_small hb _)))
  rw [win_empty _ h e]
  exact isClopen_empty

lemma win_zero (b) (z : R.Seal 0) :
    D.win 0 b z = D.plaques.extend (flood R.JBox b) := by
  obtain ⟨j,h⟩ := PostmarkAPI.exists_seal z
  have g : z.Seal 1 := h.iff.mpr <| by
    rw [mul_one]
    exact Subgroup.inv_mem _ (J.mem_unit.mpr h.bounded)
  simpa [Ground.pitch_one] using (win_at_extend (D := D) i b g)

omit [R.Valid] in
lemma win_flood {U : Subgroup R.JAll} {O}
    (F : R.Framed a U O) (hc : IsCompact (U : Set R.JAll))
    (δ) (b) (z : R.Seal a) :
    D.win δ (flood U b) z = D.win δ b z := by
  ext d
  simp only [win, mem_ofPred, extend_flood _ hc]
  constructor
  · rintro ⟨j,rfl,h,k,hk,t⟩
    have hbox := F.small h.bounded k hk
    apply ((win_fixed (D:=D) i (R.pitch j) b z).memFD hbox d).mp
    refine ⟨_,rfl,h,?_⟩
    rwa [← mul_smul, ← op_mul,mul_inv_cancel_right,op_mul,mul_smul]
  · rintro ⟨_,rfl,h,t⟩
    exact ⟨_,rfl,h,subset_flood _ _ t⟩

omit [R.Valid] in
lemma win_coin {U : Subgroup R.JAll} {O}
    (F : R.Framed a U O)
    {V} (hV : V ≤ U) {b} (hb : D.plaques.Coin V O b)
    {z : R.Seal a} {j} (h : z.Seal j) :
    WT.oldLevel (R.wtDiag j) V ≤ R.JBox ∧
    D.plaques.Coin (WT.oldLevel (R.wtDiag j) V) R.JBox ((op (R.wtDiag j)⁻¹ • ·) ⁻¹' b) := by
  let g := R.wtDiag j
  have e (k : R.JAll) (d : D.D) :
      op g⁻¹ • op k • d = op (g*k*g⁻¹) • op g⁻¹ • d := by
    rw [← mul_smul, ← op_mul, ← mul_smul, ← op_mul, ← mul_assoc, inv_mul_cancel_left]
  refine ⟨?_, D.plaques.trans_small hb.small _, ?_, ?_⟩
  · intro k hk
    have := F.small h.bounded (g*k*g⁻¹) (hV hk)
    simpa [g,mul_assoc] using this
  · intro k hk
    ext d
    rw [mem_preimage, mem_preimage, mem_preimage, e k]
    exact hb.fixed.memFD hk _
  · intro k hk
    have ho : g*k*g⁻¹ ∈ O := by
      obtain ⟨l,rfl⟩ := R.wtDiag_surjective i k
      have t : z.Seal (j * l⁻¹) := h.iff.mpr (by
        rw [inv_mul_cancel_left]
        exact Subgroup.inv_mem _ (R.mem_JBox.mp hk.1 i))
      simpa [g,mul_assoc] using F.patrol h.bounded t.bounded (pitch_eq h t)
    exact disjoint_left.mpr fun d hd he =>
      disjoint_left.mp (hb.indep _ ⟨ho,hk.2⟩) hd (by rwa [mem_preimage, ← e])

end Setting

namespace Setting

variable {R : Roster} {D : Setting R} {a : ℕ}

/-- Partition stone-label space into winning regions and a remainder. -/
def territory (D : Setting R) (δ : ℤ) (b : Set D.D) : Option (R.Seal a) → Set D.Stone
  | some z => D.win δ b z
  | none => (⋃ z : R.Seal a, D.win δ b z)ᶜ

lemma territory_cover (D : Setting R) (a : ℕ) (δ : ℤ) (b : Set D.D) (x) :
    ∃ z : Option (R.Seal a), x ∈ D.territory δ b z := by
  by_cases h : ∃ z : R.Seal a, x ∈ D.win δ b z
  · obtain ⟨z,hz⟩ := h
    exact ⟨some z,hz⟩
  · exact ⟨none,fun hx => h (mem_iUnion.mp hx)⟩

variable (i : R.I) [PostmarkAPI R.p R.k R.n R.E]
    {U : Subgroup R.JAll} {O} (F : R.Framed a U O)
include i F

lemma territory_disjoint (δ) {b} (coin : D.plaques.Coin U O b) :
    Pairwise (fun z w : Option (R.Seal a) =>
      Disjoint (D.territory δ b z) (D.territory δ b w)) := by
  rintro (_ | z) (_ | w) ne
  · contradiction
  · exact disjoint_left.mpr fun _ hx hy => hx (mem_iUnion.mpr ⟨w,hy⟩)
  · exact disjoint_left.mpr fun _ hx hy => hy (mem_iUnion.mpr ⟨z,hx⟩)
  · exact win_disjoint i F δ coin (mt (congrArg some) ne)

variable [Subsingleton R.I]

lemma territory_flood (hc : IsCompact (U : Set R.JAll))
    (δ) (b) (z : Option (R.Seal a)) :
    D.territory δ (flood U b) z = D.territory δ b z := by
  cases z <;> simp only [territory,win_flood i F hc]

omit F in
lemma territory_coin [R.Valid]
    (δ) {b} (hb : b ∈ D.plaques.small) (z : Option (R.Seal a)) :
    D.Coin (D.territory δ b z) := by
  cases z with
  | some z => exact ⟨win_clopen i _ hb z, win_fixed i _ _ z⟩
  | none =>
    have : Finite (R.Seal a) := PostmarkAPI.finite _ _
    refine ⟨(isClopen_iUnion_of_finite fun z : R.Seal a => win_clopen i _ hb z).compl,fun j hj => ?_⟩
    simp only [territory,preimage_compl,preimage_iUnion,win_fixed i _ _ _ j hj]

end Setting
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
