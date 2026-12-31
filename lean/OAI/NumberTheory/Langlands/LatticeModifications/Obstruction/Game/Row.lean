module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Game

/-!
# Each row pays via the one-corner comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Game

open CategoryTheory.Langlands

open Recording Block

section Split

variable {I : Type} (K : Type) (i : I)

abbrev Away := {x : I × K // x.1 ≠ i}

variable [DecidableEq I]

def split : Away K i ⊕ K ≃ I × K where
  toFun := Sum.elim Subtype.val (Prod.mk i)
  invFun x := if h : x.1 ≠ i then .inl ⟨x,h⟩ else .inr x.2
  left_inv
    | .inl x => dite_eq_left x.property
    | .inr _ => dite_eq_right (not_not_intro rfl)
  right_inv := by
    intro x
    dsimp only
    split
    · rfl
    · rename_i h
      obtain rfl := not_not.mp h
      rfl

def splitTo (j : I) : Away K i ⊕ K ≃ I × K :=
  (split K i).trans ((Equiv.swap i j).prodCongr (.refl K))

lemma splitTo_inr (j) (k : K) : splitTo K i j (.inr k) = (j,k) :=
  congrArg (fun a => (a,k)) (Equiv.swap_apply_left ..)

end Split

section Charge

variable {I K S L : Type}

def signed (f : I → ℝ) : Bool → I → ℝ
  | false => f
  | true => -f

variable (π : S → Equiv.Perm I) (m : I → I → ℝ) (i : I)

def fee (s : S) : ℝ := m i (π s i)

def key (b : Bool) : Reveal S I :=
  ⟨fun s => π s i, (Score.exists_antitone_order (signed (m i) b)).choose⟩

def row (l : I × K → L) (k : K) := l (i,k)

end Charge

private theorem fixed {C M : Ac.{0}} [Tensor C] {W : Backstage C M}
    {I K J L : Type} [DecidableEq I] (P : Reader W J L) (i : I)
    (ξ : I → J → Bool) (u v : J → Bool) :
    narrow (P.script K (Function.update ξ i u)) (fun j => split K i (.inl j)) =
    narrow (P.script K (Function.update ξ i v)) (fun j => split K i (.inl j)) := by
  exact congrArg (fun f : Away K i → J → Bool => narrow P f) (show
      (fun j : Away K i => Function.update ξ i u j.val.1) =
        fun j => Function.update ξ i v j.val.1 from
      funext fun j => by rw [Function.update_of_ne j.property, Function.update_of_ne j.property])

open scoped Ac
variable {C D M : Ac.{0}} [Tensor C] [Tensor D] [Abel C] [Abel D] [Abel M] [Measured D]
    {W : Backstage C M} {f : TFun C D}
    {J L : Type} [Fintype J] [Fintype L] [LinearOrder L]
    {B : Book M J L} {q : Params} {P : Reader W J L} {t : Tally L}

variable {S I K : Type} [Finite S] [Fintype I] [Fintype K]
    [LengthComplete D]
    {X : S → C} {π : S → Equiv.Perm I}
    {F : Score (Sb (bipro fun s => f (X s)))}
    {m : I → I → ℝ}

variable (g : Game B q P t π F m K)

local notation "N" => I × K
local notation "T" => P.script K
local notation "p" => twists K π
local notation:max "Z" ξ:max => trays f (P.script K ξ) X (twists K π)

include g

lemma sign (i : I) (b : Bool) (j : I) : |signed (m i) b j| = 1 := by
  cases b <;> simp [signed, g.hm]

def dial (g : Game B q P t π F m K) (i : I) (l : N → L) (b : Bool) (x : N) : Dial L :=
  ⟨l (i,x.2), signed (m i) b x.1, g.sign i b x.1⟩

lemma opposite (i : I) (l : N → L) (x : J → ℝ) :
    B.rates q (g.dial i l true) x = B.rates q (g.dial i l false) (-x) := by
  funext j Y
  change B.deg (l (i,j.2)) ((-m i j.1) • x) Y / q.c =
    B.deg (l (i,j.2)) (m i j.1 • -x) Y / q.c
  rw [neg_smul, smul_neg]

lemma key_loss (i : I) (b : Bool) : (key π m i b).Loss F 1 := g.loss i

lemma card : (Fintype.card N : ℝ) ≤ q.R ^ 2 := by
  rw [Fintype.card_prod, Nat.cast_mul, ← g.hI, ← g.hK, sq]
  exact mul_le_mul_of_nonneg_left g.valid.k_le g.valid.R_pos.le

variable [TensorMeasured D] [TensorExact C]

lemma shard_move (i : I) (ξ : I → J → Bool) {l : N → L} (hl : l ∈ (g.stat.iid N).support)
    (b : Bool) (j : I) :
    let Y := shard (T ξ) l f (fun k => (i, k))
    0 < len D Y.out ∧
    Y.Steady (B.resting q) q.R (g.stat.σ (row i l)) (g.stat.V (row i l)) ∧
    Y.Steady (B.rates q (fun k => g.dial i l b (j,k)) (corner (ξ i))) q.R
      (g.stat.σ (row i l) + g.stat.A (row i l) * signed (m i) b j) (g.stat.V (row i l)) := by
  refine ⟨?_, ?_, ?_⟩
  · change 0 < wt f (tAll (fun k => (T ξ).desk.cell l (i,k)))
    rw [wt_all]
    exact Finset.prod_pos fun k _ => g.slot_pos ξ hl _
  · unfold Stats.σ Stats.V
    exact pack_steady g.toStudio g.valid.R_pos.le (fun k => g.rests (ξ i) (l (i,k)))
  · rw [Stats.σ, Stats.A, Stats.V, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact pack_steady g.toStudio g.valid.R_pos.le
      (fun k => (g.moves (ξ i) (l (i,k)) (g.dial i l b (j,k)) rfl).1)

variable [LinearOrder (I × K)] [DecidableEq I] [DecidableEq J] [HasReveals]
open Function

lemma route (w : List (Reveal S I)) (i : I) (ξ : I → J → Bool) (l : N → L)
    (hl : l ∈ (g.stat.iid N).support) (b : Bool) :
    Route B q (fun u => Z (update ξ i u) l)
      (fun u => showAt (T (update ξ i u)) X p F l w)
      (key π m i b) (g.dial i l b) (signed (fee π m i) b)
      (g.stat.A (row i l)) (8 + 4 * (g.stat.V (row i l) + g.stat.σ (row i l)^2)) := by
  refine ⟨signed (m i) b, (Score.exists_antitone_order _).choose_spec, by cases b <;> rfl, ?_⟩
  intro j
  have hr : √q.R ≤ q.R := Real.sqrt_le_left g.valid.R_pos.le |>.mpr
    (le_self_pow₀ g.valid.R_one (by decide))
  let : LinearOrder K := LinearOrder.lift' (fun k => (i,k)) <|
    fun _ _ h => congrArg Prod.snd h
  refine Scene.discount (fun u => T (update ξ i u)) (fun u => g.scene _ l)
    g.card (key π m i b) j (split K i) (splitTo K i j)
    (fun _ _ h => h) (fun _ _ h => h)
    (g.range.mono (neg_le_neg hr) hr) g.lift (g.key_loss i b) w ?_
    (fixed P i ξ) (g.dial i l b) ?_
  · intro s k
    rw [splitTo_inr]
    exact congrArg (fun a => (a,k)) s.property
  · intro u
    simp only [splitTo_inr]
    have h := g.shard_move i (update ξ i u) hl b j
    rw [update_self] at h
    exact h

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Game
