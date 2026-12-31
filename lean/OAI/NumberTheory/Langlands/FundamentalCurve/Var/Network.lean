module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Hold
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Meter.Interval

/-!
Networks: independent rank-preserving desk placements
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {X E F G H I J K : N}

open Wings
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m n : Machine D.P}

def Desk.Posting (d : Desk V n) (z : Plug D.P n.A) (l : ℝ) :=
  ∃ x w, d.Sells 1 w x ∧ d.plug x = z ∧ l ≤ w

def Separate {P : Palette N} {A} (c : Loom P A) :=
  ∀ i j s t, (c.lab i).hook s = (c.lab j).hook t → i = j

structure Network (c : Loom D.P n.A) (l : ℝ) (d : c.pos → Desk V n) : Prop where
  long : 1 ≤ l
  posted : ∀ i, (d i).Posting (c.lab i) l
  sep : Separate c
  rank (c' : Loom D.P n.A) (_ : c'.Emb c) :
    rk (D.S.link n c') = rk (D.S.rel n)

namespace Arc

abbrev Leading (D : Arc M N) (n : Machine D.P) (c : Loom D.P n.A) :=
  Head (D.S.rel n) (D.S.link n c) (D.L.initial c 1).map

def first (D : Arc M N) (n : Machine D.P) (c : Loom D.P n.A) (l : ℝ) :=
  (n.amb ◁ₐ (D.L.initial c l).map).push (D.S.link n c)

end Arc

namespace Network
variable {l : ℝ}
variable {c : Loom D.P n.A} {d : c.pos → Desk V n}

lemma restrict (h : Network c l d) {c' : Loom D.P n.A} (e : c'.Emb c) :
    Network c' l (d ∘ e) := by
  refine ⟨h.long, fun i => e.lab i ▸ h.posted _, ?_,fun b f => h.rank b (f.trans e)⟩
  intro i j
  rw [← e.lab, ← e.lab]
  exact fun s t p => e.injective (h.sep _ _ _ _ p)

lemma covers (h : Network c l d) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ l) :
    D.L.Covers c r := by
  intro i
  obtain ⟨x,w,p,e,t⟩ := h.posted i
  rw [← e]
  exact ⟨p.individual, le_rfl, hr, hr'.trans (t.trans p.payout.ge)⟩

lemma length (h : Network c l d) :
    len N (D.L.initial c l).code = l ^ Fintype.card c.pos :=
  Meter.initial_len D.meter (h.covers (zero_le_one.trans h.long) le_rfl)

lemma narrow (h : Network c l d) :
    ∃ f, (D.L.initial c l).map ≫ₐ f = (D.L.initial c 1).map :=
  Meter.initial_nested D.meter (h.covers (zero_le_one.trans h.long) le_rfl) (fun _ => 1)
    (fun _ => ⟨zero_le_one,h.long⟩)

/-- Sum of fees of all positions. -/
def fees {ι : Type} [Fintype ι] (d : ι → Desk V n) (t s : ℝ) (U : Sb (n.amb ⊗ₒ E)) :=
  ∑ i, (d i).fee t s U

def Bound (c : Loom D.P n.A) (l : ℝ) (d : c.pos → Desk V n) :=
  ∀ {h L : ℝ}, 0 ≤ h → h ≤ 1 → h ≤ l-1 → l ^ Fintype.card c.pos ≤ L →
    ∀ {E} (U : Sb (n.amb ⊗ₒ E)), D.Scope n U →
      Acc L h (Fintype.card c.pos) (loss (D.first n c l) U)
        (fees d h h U) (fees d 1 (l-1) U)

section leaf

variable {x : Plug D.P n.A} {ds : Unit → Desk V n}
variable (h : Network (.leaf x) l ds)
include h

private lemma leaf_fee {s b} (bs : b = 1+s) (pb : 0 ≤ b) (bl : b ≤ l)
    (U : Sb (n.amb ⊗ₒ E)) (hu : D.Scope n U) :
    (ds ()).fee 1 s U = rk U -
      rk (pledge (D.S.link n (.leaf x)) (D.L.initial (.leaf x) b).map U) := by
  obtain ⟨y,w,p,e,t⟩ := h.posted ()
  change (ds ()).plug y = x at e
  subst x
  rw [(ds ()).receipt hu (by linarith) p bs (bl.trans t), one_mul]; rfl

lemma leaf_head : D.Leading n (.leaf x) := by
  refine ⟨D.scene.le .., h.rank _ (.refl _),
    (Meter.initial_len D.meter (h.covers zero_le_one h.long)).trans (one_pow _), ?_⟩
  have e := h.leaf_fee (add_zero _).symm zero_le_one h.long (E := tUnit N) ⊥ bot_le
  rw [(ds ()).bot _ zero_le_one le_rfl, Sb.rk_bot, pledge.rank,len_tUnit,
    matchin,Wings.wing_bot,inf_bot_eq,Sb.rk_bot,mul_one] at e
  rw [Mor.monicOn_iff_rk]
  exact (by
    have z := rk_drop (n.amb ◁ₐ (D.L.initial (.leaf x) 1).map) (D.S.link n (.leaf x))
    linarith)

lemma leaf_applied : (ds ()).Applied (l-1) (D.first n (.leaf x) l) := by
  intro E U hu
  rw [h.leaf_fee (b := l) (by ring) (zero_le_one.trans h.long) le_rfl U hu]
  obtain ⟨f,hf⟩ := h.narrow
  rw [h.leaf_head.pledge_rk hf]
  rfl

end leaf

end Network
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
