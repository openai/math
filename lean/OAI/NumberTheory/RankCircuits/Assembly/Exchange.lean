/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Duo
public import OAI.NumberTheory.RankCircuits.Assembly.Nudge
public import OAI.NumberTheory.RankCircuits.Assembly.ExchangeGate

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open NSA Growth
open scoped Topology


open HX HX.Obj

set_option synthInstance.maxSize 4096

namespace Exchange

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V W : C.Obj}

section

variable (X : V.Flag) (Y : W.Flag) (Z : (V ×ₕ W).Flag)

/-- Radius is passed as hyperreal. -/
def base (k : ℝˢ) (mk : G.Mod k := by score_mod) :=
  (X.shift (- (2*k))).prod (Y.shift (-k))

def pair (k : ℝˢ) (mk : G.Mod k := by score_mod) :=
  base X Y k mk + Z.scale (2*k)

def fst (k : ℝˢ) (mk : G.Mod k := by score_mod) :=
  (pair X Y Z k mk).left.shift k mk

def snd (k : ℝˢ) (mk : G.Mod k := by score_mod) :=
  (pair X Y Z k mk).right

end

@[legal] theorem legal_base : Legal (@base G _ C) := by unfold base; legal
@[legal] theorem legal_pair : Legal (@pair G _ C) := by unfold pair; legal
@[legal] theorem legal_fst : Legal (@fst G _ C) := by unfold fst; legal
@[legal] theorem legal_snd : Legal (@snd G _ C) := by unfold snd; legal

variable {X X' : V.Flag} {Y Y' : W.Flag} {Z Z' : (V ×ₕ W).Flag}
variable {k : ℝˢ} {mk : G.Mod k}

theorem monotone (x : X ≤ X') (y : Y ≤ Y') (z : Z ≤ Z') :
    fst X Y Z k mk ≤ fst X' Y' Z' k mk ∧ snd X Y Z k mk ≤ snd X' Y' Z' k mk :=
  have p : pair X Y Z k mk ≤ pair X' Y' Z' k mk :=
    Flag.add_mono (Flag.prod_mono (Flag.shift_mono x le_rfl) (Flag.shift_mono y le_rfl))
      (Flag.scale_mono z)
  ⟨Flag.shift_mono (Flag.left_mono p) le_rfl,Flag.right_mono p⟩


variable (X Y)

theorem fst_eq (u : V ≃ₕ W) (hk : 0 < k) :
    fst X Y u.graph.flag k mk =
      X.shift (-k) ⊔ u.symm.move Y ⊓ X.shift k := by
  ext1 t
  rw [fst,pair,base,Flag.cut_shift,Flag.cut_left,gate _ _ _ (by trop)]
  simp only [Flag.cut_prod,Flag.cut_sup,Flag.cut_inf,Flag.cut_shift,Iso.cut_move]
  rw [kernel _ _ _ (Y.antitone (by trop))]
  ring_nf

theorem snd_eq (u : V ≃ₕ W) (hk : 0 < k) :
    snd X Y u.graph.flag k mk =
      Y.shift (-k) ⊔ u.move X ⊓ Y.shift k := by
  ext1 t
  rw [snd,pair,base,Flag.cut_right,gate _ _ _ (by trop)]
  simp only [Flag.cut_prod,Flag.cut_sup,Flag.cut_inf,Flag.cut_shift,Iso.cut_move]
  rw [projection]
  ring_nf


theorem radius (hk : 0 ≤ k) (h : Z.Within 0 1) :
    (fst X Y Z k mk).Nudged X k ∧ (snd X Y Z k mk).Nudged Y k := by
  have p : (Z.scale (2*k)).Within 0 (2*k) := by
    have t := h.scale (2*k)
    rwa [max_eq_left (by trop),mul_one,mul_zero] at t
  obtain ⟨l,r⟩ := (Flag.within_iff _ _ _).mp p
  have lo : base X Y k mk ≤ pair X Y Z k mk := by
    simpa only [pair,Flag.plus_const,Flag.shift_zero] using
      (Flag.add_mono (le_refl (base X Y k mk)) l)
  have hi : pair X Y Z k mk ≤ (base X Y k mk).shift (2*k) := by
    rw [← Flag.plus_const]
    exact Flag.add_mono le_rfl r
  have e : -(2*k)+k = -k := by ring
  have w : -k+2*k = k := by ring
  unfold fst snd
  constructor
  · refine Flag.Nudged.of_bracket (mk:=mk) ?_ ?_
    · have t := Flag.shift_mono (ma:=mk) (mb:=mk) (Flag.left_mono lo) le_rfl
      simpa [base,e] using t
    · have t := Flag.shift_mono (ma:=mk) (mb:=mk) (Flag.left_mono hi) le_rfl
      simpa only [Flag.left_shift,base,Flag.left_prod,Flag.shift_shift,neg_add_cancel,
        zero_add] using t
  · refine Flag.Nudged.of_bracket (mk:=mk) ?_ ?_
    · simpa [base] using Flag.right_mono lo
    · simpa [base,w] using Flag.right_mono hi


theorem distance (hk : 0 ≤ k) :
    (fst X Y Z k mk).d₁ (fst X' Y' Z' k mk) +
    (snd X Y Z k mk).d₁ (snd X' Y' Z' k mk) ≤
    X.d₁ X' + Y.d₁ Y' + 2*G.res k*Z.d₁ Z' := by
  unfold fst snd
  rw [Flag.d₁_shift]
  apply (Flag.d₁_left_right ..).trans
  apply (Flag.d₁_add_add ..).trans
  rw [base,base,Flag.d₁_prod,Flag.d₁_shift,Flag.d₁_shift,Flag.d₁_scale,
    show max (G.res (2*k)) 0 = 2*G.res k from by rtrop]

theorem approx (u : V ≃ₕ W) (hk : 0 < k) :
    (fst X Y Z k mk).d₁ (X.shift (-k) ⊔ u.symm.move Y ⊓ X.shift k) +
    (snd X Y Z k mk).d₁ (Y.shift (-k) ⊔ u.move X ⊓ Y.shift k) ≤
      2*G.res k*Z.d₁ u.graph.flag := by
  rw [← fst_eq (mk:=mk) X Y u hk,← snd_eq (mk:=mk) X Y u hk]
  exact (distance X Y hk.le).trans (by simp)
