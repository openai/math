module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.StableExtension
public import OAI.NumberTheory.Transcendence.Geo.Cx.Kunneth

/-!
# Block additivity via power operations

We prove the key calculation in the stable telescope:
in positive homological degree `m`, if `p` denotes any of the stage maps
from group homology into telescope homology, then on the homology of two copies,
`p ∘ block_* = p ∘ fst_* + p ∘ snd_*`.

The proof uses a notion of weight by length of products (external product,
block sum, and permutation averaging). The symmetrized doubling and stabilization
maps `D` and `S` both preserve products, because interchanging blocks is a permutation.
By Künneth, `D = 2 S` modulo weight two: the excess is the mixed part of a diagonal.
Therefore on weight `k`, `D = 2^k S` modulo weight `k+1`. This also tells us that
on weight `k`, each telescope transition scheduled to kill weight `k` raises weight.
Since weights vanish above `m`, it follows that weight ≥ 2 dies in the telescope.
Thus mixed parts play no role there, giving the result.

In particular we need neither finite-dimensionality nor a homological stable range.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable
open Cx

/-- Künneth input (assembly). -/
def BarGen : Prop :=
  ∀ (C D : Type) [SmallCategory C] [SmallCategory D], (SC.barCross C D).Kunneth ℚ

/-! ### External product of group homology classes -/

variable {i j k : ℤ}

namespace GH

variable {G J G' J' : Type} [Group G] [Group J] [Group G'] [Group J']

variable (G J) in
def pack : SingleObj G × SingleObj J ⥤ SingleObj (G × J) where
  obj _ := .star _
  map f := (f.1, f.2)
  map_id _ := rfl
  map_comp _ _ := rfl

lemma qiso_pack : (SC.barMap (pack G J)).Qiso := by
  let unpack : SingleObj (G × J) ⥤ SingleObj G × SingleObj J := {
    obj _ := (.star _, .star _)
    map f := ⟨f.1, f.2⟩
    map_id _ := rfl
    map_comp _ _ := rfl }
  exact SC.barMap_qiso_of_unit (R := unpack) (𝟙 _) (𝟙 _)

lemma kun_pack (gen : BarGen) :
    (SC.barPair (pack G J)).Kunneth ℚ := by
  rw [← Functor.id_comp (pack G J), SC.barPair_post]
  exact ((gen _ _).post_iff_qiso (Hom.linear_rat _)).mpr qiso_pack

def cross (h : i+j=k) : GH G i →+ GH J j →+ GH (G × J) k :=
  (SC.barPair (pack G J)).H h

lemma push_cross (f : G →* G') (g : J →* J') (h : i+j=k) (x : GH G i) (y : GH J j) :
    push (f.prodMap g) (cross h x y) = cross h (push f x) (push g y) :=
  (SC.barPair_maps (pack G J) (pack G' J') f.toFunctor g.toFunctor
    (f.prodMap g).toFunctor rfl).H h x y

@[elab_as_elim] lemma cross_induction (gen : BarGen) {P : GH (G × J) k → Prop}
    (z : GH (G × J) k)
    (zero : P 0)
    (cross : ∀ i j (h : i+j=k) (x : GH G i) (y : GH J j), P (cross h x y))
    (add : ∀ z w, P z → P w → P (z+w)) :
    P z :=
  (kun_pack gen).induction_on z zero cross add

lemma push_trivial_nonneg (hi : 0 ≤ i) (x : GH G i) : push (1 : G →* G) x = x := by
  rcases hi.eq_or_lt with rfl|hi
  · obtain ⟨r, rfl⟩ := point_spans x
    rw [map_rat_smul, push, chainsMap_point]
  · exact (subsingleton hi).allEq _ _

/-- Projection onto mixed part (in positive homological degrees). -/
def mixed : GH (G × J) k →+ GH (G × J) k :=
  .id _ - push (.prodMap (.id _) 1) - push (.prodMap 1 (.id _))

lemma mixed_cross (hk : k < 0) (h : i+j=k) (x : GH G i) (y : GH J j) :
    mixed (cross h x y) =
      cross h (x - push 1 x) (y - push 1 y) := by
  have : cross h (push (1 : G →* G) x) (push (1 : J →* J) y) = 0 := by
    rw [← push_cross]
    exact push_trivial hk _
  simp only [mixed, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, push_cross, push_id,
    map_sub, this]
  abel

lemma mixed_span (gen : BarGen) (hk : k < 0) (P : GH (G × J) k → Prop)
    (zero : P 0)
    (add : ∀ z w, P z → P w → P (z+w))
    (pos : ∀ i j (h : i+j=k), i < 0 → j < 0 → ∀ x y, P (cross h x y))
    (z : GH (G × J) k) :
    P (mixed z) := by
  induction z using cross_induction gen with
  | zero => rwa [map_zero]
  | add _ _ ih jh => rw [map_add]; exact add _ _ ih jh
  | cross i j h x y =>
    rw [mixed_cross hk]
    rcases le_or_gt 0 i with hi|hi
    · rwa [push_trivial_nonneg hi, sub_self, map_zero, AddMonoidHom.zero_apply]
    rcases le_or_gt 0 j with hj|hj
    · rwa [push_trivial_nonneg hj, sub_self, map_zero]
    exact pos _ _ _ hi hj _ _

end GH

/-! ### Product from block sum -/

namespace Blocks

open GH Equiv
variable (B : Blocks.{0}) {r : ℕ}

/-- Averaged block sum on homology. -/
def assemble : GH (B.G r × B.G r) k →+ GH (B.G (r+1)) k :=
  B.av.comp (push (B.block r))

lemma assemble_apply (z : GH (B.G r × B.G r) k) :
    B.assemble z = B.av (push (B.block r) z) := rfl

lemma av_push_congr {G : Type} [Group G] {f g : G →* B.G r}
    (σ : Perm (Rows r)) (h : ∀ a, B.perm σ (f a) = g a) (x : GH G k) :
    B.av (push f x) = B.av (push g x) := by
  rw [← av_perm B σ, push_comp_eq x h]

lemma assemble_mixed {G : Type} [Group G] (f g : G →* B.G r) (x : GH G k) :
    B.assemble (mixed (push (f.prod g) x)) =
      B.av (push ((B.block r).comp (f.prod g)) x) -
      B.stabilize (push f x) - B.stabilize (push g x) := by
  simp only [mixed, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, map_sub, assemble_apply,
    stabilize_apply, push_push]
  congr 1
  apply B.av_push_congr (swapHalves r)
  exact fun a => B.swap_block 1 (g a)

lemma diagonal_excess (x : GH (B.G r) k) :
    B.double x - (2 : ℚ) • B.stabilize x =
      B.assemble (mixed (push (.prod (.id _) (.id _)) x)) := by
  rw [assemble_mixed, push_id, sub_sub, two_smul, double_apply, dbl]

/-- Product on adjacent stages. -/
def pair (h : i+j=k) : GH (B.G r) i →+ GH (B.G r) j →+ GH (B.G (r+1)) k :=
  (cross h).compr₂ B.assemble

section
variable (h : i+j=k) (x : GH (B.G r) i) (y : GH (B.G r) j)

lemma pair_apply :
    B.pair h x y = B.av (push (B.block r) (cross h x y)) := rfl

lemma pair_perm (σ τ : Perm (Rows r)) :
    B.pair h (push (B.perm σ) x) (push (B.perm τ) y) = B.pair h x y := by
  rw [pair_apply, pair_apply, ← push_cross, push_push]
  symm
  apply B.av_push_congr (permHalves σ τ)
  exact fun a => B.perm_block σ τ a.1 a.2

lemma push_perm_one : push (B.perm 1) x = x := by
  rw [show B.perm (1 : Perm (Rows r)) = .id _ from MonoidHom.ext B.perm_one, push_id]

lemma pair_av_left : B.pair h (B.av x) y = B.pair h x y := by
  refine B.post_av ((B.pair h).flip y) x (fun σ ↦ ?_)
  have w := B.pair_perm h x y σ 1
  rw [push_perm_one] at w
  exact w

lemma pair_av_right : B.pair h x (B.av y) = B.pair h x y := by
  refine B.post_av _ _ (fun σ ↦ ?_)
  have w := B.pair_perm h x y 1 σ
  rw [push_perm_one] at w
  exact w

lemma double_pair :
    B.double (B.pair h x y) = B.pair h (B.double x) (B.double y) := by
  rw [pair_apply, double_av, double_apply, double_apply, double_apply, pair_av_left,
    pair_av_right, pair_apply, ← push_cross, push_push, push_push]
  apply B.av_push_congr (interchange r)
  exact fun a ↦ B.interchange_block a.1 a.2 a.1 a.2

lemma stabilize_pair :
    B.stabilize (B.pair h x y) = B.pair h (B.stabilize x) (B.stabilize y) := by
  rw [pair_apply, stabilize_av, stabilize_apply, stabilize_apply, stabilize_apply, pair_av_left,
    pair_av_right, pair_apply, ← push_cross, push_push, push_push]
  apply B.av_push_congr (interchange r)
  intro a
  have w := B.interchange_block a.1 a.2 1 1
  rw [show B.block r (1, 1) = 1 from map_one _] at w
  exact w

end

/-! ### Weight -/

/-- Span of products of `n` classes of positive homological degree (any association
and stages, so long as the product lands in stage `r`). -/
inductive Weight : ℕ → {r : ℕ} → {i : ℤ} → GH (B.G r) i → Prop
  | one {i : ℤ} {r : ℕ} (hi : i < 0) (x : GH (B.G r) i) : Weight 1 x
  | zero {n r : ℕ} {i : ℤ} : Weight n (0 : GH (B.G r) i)
  | add {n r : ℕ} {i : ℤ} {x y : GH (B.G r) i} :
      Weight n x → Weight n y → Weight n (x+y)
  | smul {n r : ℕ} {i : ℤ} {x : GH (B.G r) i} (c : ℚ) :
      Weight n x → Weight n (c • x)
  | mul {n m r : ℕ} {i j k : ℤ} (h : i+j=k) {x : GH (B.G r) i} {y : GH (B.G r) j} :
      Weight n x → Weight m y → Weight (n+m) (B.pair h x y)

namespace Weight

variable {B} {n : ℕ} {x : GH (B.G r) i}

lemma vanish (hx : B.Weight n x) (hi : -i < n) : x = 0 := by
  induction hx with
  | one => omega
  | zero => rfl
  | add _ _ ih jh => rw [ih hi, jh hi, add_zero]
  | smul _ _ ih => rw [ih hi, smul_zero]
  | @mul n m _ i _ _ _ _ _ _ _ ih jh =>
    by_cases h : -i < n
    · rw [ih h, map_zero, AddMonoidHom.zero_apply]
    · rw [jh (by omega), map_zero]

lemma double (hx : B.Weight n x) : B.Weight n (B.double x) := by
  induction hx with
  | one hi => exact one hi _
  | zero => rw [map_zero]; exact zero
  | add _ _ ih jh => rw [map_add]; exact ih.add jh
  | smul _ _ ih => rw [map_rat_smul]; exact ih.smul _
  | mul _ _ _ ih jh => rw [double_pair]; exact ih.mul _ jh

lemma stabilize (hx : B.Weight n x) : B.Weight n (B.stabilize x) := by
  induction hx with
  | one hi => exact one hi _
  | zero => rw [map_zero]; exact zero
  | add _ _ ih jh => rw [map_add]; exact ih.add jh
  | smul _ _ ih => rw [map_rat_smul]; exact ih.smul _
  | mul _ _ _ ih jh => rw [stabilize_pair]; exact ih.mul _ jh

lemma step (hx : B.Weight n x) (hi : i < 0) : B.Weight n ((B.step r).H i x) := by
  rw [step_H B hi]
  exact (hx.double.smul _).add (hx.stabilize.smul _)

variable (gen : BarGen)
include gen

lemma mixed_two (hk : k < 0) (z : GH (B.G r × B.G r) k) :
    B.Weight 2 (B.assemble (mixed z)) := by
  refine mixed_span gen hk (fun w => B.Weight 2 (B.assemble w)) ?_ ?_ ?_ z
  · rw [map_zero]
    exact zero
  · intro x y hx hy
    rw [map_add]
    exact hx.add hy
  · intro i j h hi hj x y
    exact (one hi x).mul h (one hj y)

/-- The deviation of doubling from scaled stabilization raises weight by one. -/
lemma excess (hx : B.Weight n x) :
    B.Weight (n+1) (B.double x - (2 : ℚ)^n • B.stabilize x) := by
  induction hx with
  | one hi =>
    rw [pow_one, diagonal_excess]
    exact mixed_two gen hi _
  | zero =>
    rw [map_zero, map_zero, smul_zero, sub_self]
    exact zero
  | add _ _ ih jh =>
    rw [map_add, map_add, smul_add, add_sub_add_comm]
    exact ih.add jh
  | smul c _ ih =>
    rw [map_rat_smul, map_rat_smul, smul_comm _ c, ← smul_sub]
    exact ih.smul c
  | @mul n m _ _ _ _ h x y hx hy ih jh =>
    -- (a*b) - (a'*b') = (a-a')*b + a'*(b-b').
    rw [double_pair, stabilize_pair, pow_add, mul_smul, ← map_rat_smul,
      ← AddMonoidHom.smul_apply, ← map_rat_smul]
    rw [← sub_add_sub_cancel _ (B.pair h ((2 : ℚ)^n • B.stabilize x) (B.double y))]
    refine add ?_ ?_
    · rw [← AddMonoidHom.sub_apply, ← map_sub, add_right_comm n]
      exact ih.mul h hy.double
    · rw [← map_sub, add_assoc]
      exact (hx.stabilize.smul _).mul h jh

lemma step_raise (hx : B.Weight n x) (hi : i < 0) (hs : schedule r = n) :
    B.Weight (n+1) ((B.step r).H i x) := by
  rw [step_H B hi, cb, hs, neg_smul, mul_smul, ← sub_eq_add_neg, ← smul_sub]
  exact (hx.excess gen).smul _

lemma killed_aux (hx : B.Weight n x) (hi : i < 0) (hn : 2 ≤ n)
    (d : ℕ) (hd : -i < (n : ℤ) + d) :
    B.stage i r x = 0 := by
  induction d generalizing r n with
  | zero =>
    rw [hx.vanish (by omega), map_zero]
  | succ d ih =>
    obtain ⟨s, hrs, hs⟩ := schedule_cofinal hn r
    induction hrs using Nat.decreasingInduction with
    | self =>
      rw [← stage_step]
      exact ih (hx.step_raise gen hi hs) (by omega) (by omega)
    | of_succ r _ jh =>
      rw [← stage_step]
      exact jh (hx.step hi)

/-- No higher weight survives in the telescope. -/
lemma killed (hx : B.Weight n x) (hi : i < 0) (hn : 2 ≤ n) :
    B.stage i r x = 0 :=
  hx.killed_aux gen hi hn (-i).toNat (by omega)

end Weight

/-! ### Additivity -/

variable (gen : BarGen)
include gen

lemma stage_stabilize (hi : i < 0) (x : GH (B.G r) i) :
    B.stage i (r+1) (B.stabilize x) = B.stage i r x := by
  symm
  rw [← stage_step]
  refine B.post_step hi _ _ _ ?_ rfl
  rw [← map_rat_smul, ← sub_eq_zero, ← map_sub, diagonal_excess]
  exact (Weight.mixed_two gen hi _).killed gen hi (by decide)

lemma stage_blockAdditive (hi : i < 0) : B.BlockAdditive (B.stage i) := by
  intro r G _ f g x
  have h := (Weight.mixed_two gen hi (push (f.prod g) x)).killed gen hi (by decide)
  rw [assemble_mixed, map_sub, map_sub, stage_av, stage_stabilize B gen hi,
    stage_stabilize B gen hi, sub_sub, sub_eq_zero] at h
  exact h

end Blocks

theorem StageAdditivity.assemblyStep (gen : BarGen) : StageAdditivity :=
  fun B _ hi ↦ B.stage_blockAdditive gen hi


end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable
