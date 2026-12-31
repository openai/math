module

public import OAI.NumberTheory.Langlands.Search.Tile.Fiber

/-!
# Pricing on one axis

A market after each block. The score of a bid is the target-weighted
expected ask over trunk paths. We require offering the next block at a
score near or above that of every menu bid.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open scoped BigOperators

abbrev Bid (g n : ℕ) := Address g n → Shape
abbrev Orders (g n k : ℕ) := Fin (k+1) → Bid g n

variable {g n k : ℕ}

def Orders.list (R : Orders g n k) (A : Address g n) : Roster k :=
  ⟨fun i => R i A⟩

def Orders.Runs {a : Ax g} (R : Orders g n k) (K : Kit g n k a) : Prop :=
  ∀ A, (R.list A).Runs K.zoom (K.panel A)

def Bid.Listed {a : Ax g} (v : Bid g n) (z : Zoom g n a) : Prop :=
  ∀ A, ∃ d : Menu n, z.shape (d.stamp a) = v A

namespace Kits
variable {L : Type} [CompleteLattice L] [Ranked L]

omit [Ranked L] in
lemma trunk_congr (w : World g n L) (c : Paints g n k)
    {K K' : Kits g n k} {a : Ax g} {b b'} {x x'} {π π' : Tint g n} {u u'}
    (hk : Agree a.val K K') (hh : Here a b b' x x')
    (hπ : Agree a.val π π') (hu : Agree a.val u u') :
    K.trunk w c a b x π u = K'.trunk w c a b' x' π' u' := by
  refine main_congr w a.isLt.le hk ?_ hh
  intro i hi
  simp only [Paints.ideal,Paints.tint,hπ _ hi,hu _ hi]

lemma OK.trunk [CutOK L] {w : World g n L} {K : Kits g n k} {c : Paints g n k}
    (hk : K.OK w) (hc : c.OK) (a : Ax g) (b x π u) :
    (K.trunk w c a b x π u).OK w a :=
  hk.path ((hc.tint π).valid u) (K.has_win _ _ _) a.isLt.le

variable (K : Kits g n k) (w : World g n L) (J : Meter L)
  (c : Paints g n k) (a : Ax g) (R : Orders g n k)
  (b : Bin n) (x : Cell g n)

local notation "A" => address a b x
local notation "p" => K.trunk w c a b x

def offer (j : ℕ) (s : Shape) (π : Tint g n) (u : Picks g n k) (l : Lab g n a) : ℝ :=
  (p π u).ask w J ((R.list A).front (p π u) w (c.tint π a) j) l s

def price (j : ℕ) (s : Shape) : ℝ :=
  𝔼 π, 𝔼 u, 𝔼 θ, K.offer w J c a R b x j s π u ((c.tint π a).star θ)

def score (j : ℕ) (v : Bid g n) : ℝ :=
  fuel fun b x => K.price w J c a R b x j (v (address a b x))

/-- Greedy test. Every block's bid competes with menu shapes at the actual zoom. -/
def Greedy (z : Zoom g n a) : Prop :=
  ∀ (i : Fin (k+1)) (v : Bid g n), v.Listed z →
    K.score w J c a R i v ≤ K.score w J c a R i (R i) + 1/k

lemma price_nonneg (j s) : 0 ≤ K.price w J c a R b x j s :=
  avg_nonneg fun _ => avg_nonneg fun _ => avg_nonneg fun _ => Tube.ask_nonneg ..

lemma price_le [NeZero k] (j s) : K.price w J c a R b x j s ≤ 1 :=
  avg_le fun _ => avg_le fun _ => avg_le fun _ => Tube.ask_le ..

lemma score_nonneg (j v) : 0 ≤ K.score w J c a R j v :=
  avg_nonneg fun _ => avg_nonneg fun _ =>
    mul_nonneg (reward_nonneg ..) (K.price_nonneg ..)

lemma score_le [NeZero k] [Nonempty (Bin n)] (j v) : K.score w J c a R j v ≤ 1 :=
  avg_le fun _ => avg_le fun _ =>
    (mul_le_of_le_one_left (K.price_nonneg ..) (reward_le ..)).trans (K.price_le ..)

variable {K a R b x} {K' : Kits g n k} {R' : Orders g n k}

lemma price_congr {b' x' j} (hk : Agree a.val K K') (hh : Here a b b' x x')
    (hr : ∀ i, i.val < j → R i = R' i) :
    K.price w J c a R b x j = K'.price w J c a R' b' x' j := by
  funext s
  refine avg_congr fun π => avg_congr fun u => avg_congr fun θ => ?_
  rw [offer, offer, trunk_congr w c hk hh .refl .refl, hh.address_eq]
  rw [Roster.front_congr (S := R'.list _) _ _ _
    (fun i hi => congrFun (hr i hi) _) (fun _ _ => rfl)]

lemma score_congr {j} (hk : Agree a.val K K')
    (hr : ∀ i, i.val < j → R i = R' i) (v) :
    K.score w J c a R j v = K'.score w J c a R' j v := by
  unfold score
  simp_rw [price_congr w J c hk Here.refl hr]

variable {w J c}

lemma Greedy.congr {z} (h : K.Greedy w J c a R z) (hk : Agree a.val K K') :
    K'.Greedy w J c a R z := by
  intro i v hv
  rw [score_congr w J c hk.symm (fun _ _ => rfl),
      score_congr w J c hk.symm (fun _ _ => rfl)]
  exact h i v hv

variable (K w J c a R)

/-- A menu bid achieving the maximum price at each address. -/
lemma best_bid [Nonempty (Bin n)] (j) (z : Zoom g n a) :
    ∃ v : Bid g n, v.Listed z ∧ ∀ b x (d : Menu n),
      K.price w J c a R b x j (z.shape (d.stamp a)) ≤
        K.price w J c a R b x j (v (address a b x)) := by
  have aux (q : Address g n) :
      ∃ d : Menu n, ∀ b x, address a b x = q → ∀ d' : Menu n,
        K.price w J c a R b x j (z.shape (d'.stamp a)) ≤
          K.price w J c a R b x j (z.shape (d.stamp a)) := by
    by_cases h : ∃ b x, address a b x = q
    · obtain ⟨b,x,rfl⟩ := h
      obtain ⟨d,hd⟩ := Finite.exists_max
        fun d : Menu n => K.price w J c a R b x j (z.shape (d.stamp a))
      refine ⟨d,fun _ _ he d' => ?_⟩
      rw [price_congr w J c .refl (here_of_address_eq he) (fun _ _ => rfl)]
      exact hd d'
    · exact ⟨Classical.ofNonempty,fun _ _ he => (h ⟨_,_,he⟩).elim⟩
  choose d hd using aux
  exact ⟨fun q => z.shape ((d q).stamp a), fun q => ⟨d q,rfl⟩,
    fun b x => hd _ b x rfl⟩

end Kits
end OAI.NumberTheory.Langlands.Search.Tile
