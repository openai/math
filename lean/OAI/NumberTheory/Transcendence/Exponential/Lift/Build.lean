module

public import OAI.NumberTheory.Transcendence.Exponential.Lift.Raw

/-!
# Putting together column gates

This file assembles the contradiction step conditional on bounds.
We pay rank errors additively and keep a coarser common precision
for tiny errors. At a given jet length we require the decoder
condition numbers and state dimensions negligible (in logarithm)
compared with that length.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker

set_option synthInstance.maxSize 1024

variable (P : Config)


open Fintype Instructions

/-- Height scale. -/
def price (m : ℕ) : ℝ := (P.B.b : ℝ)^1200 * m

def allowance (m : ℕ) : ℝ := P.price m / (P.B.b : ℝ)^600

/-- Small log-size grade. -/
def token (m : ℕ) : ℝ := m / 1000

/-- Bounds attained once structural parameters and jet length are large. -/
structure Timed (m : ℕ) : Prop where
  tight : P.Tight
  aux : logCard P.Aux ≤ P.B.r * (P.B.b : ℝ)^200
  ports : 8 * logCard P.H ≤ (P.B.b : ℝ)^2000
  rate : 16 * P.rate ≤ ((P.B.b : ℝ)^600)⁻¹
  length : 1000 ≤ (m : ℝ)
  dim : Real.log (card (P.State m)) ≤ token m
  size : logCard (P.State m) ≤ P.price m ^ (0.00001 : ℝ)
  spend : (m : ℝ) ≤ P.allowance m

  refCost : P.price m ^ (0.99 : ℝ) ≤ m / 2
  saveCost : (P.B.b : ℝ)^1000 * P.price m ≤ P.A * (m : ℝ) / 2
  grad (d) : (P.grad d m).Small (token m)
  std (b) : MatSmall (token m) (P.std m b)
  y (d b) :
    MatSmall (token m) (P.L.rawY (P.incrY m d b) (castZ[ℂ] (P.dirY d b)))

/-- Bounds tuned to sequence representatives at this jet length. -/
structure Tuned (m : ℕ) (u : P.T → qbar) (E : P.B.W → ℂ) : Prop where
  sep : P.Sep E
  ref : (P.refDecoder m sep).Small (token m)
  save (M) : (P.saveDecoder m M sep).Small (token m)
  x (M : P.Mode) (d a b) :
    MatSmall (token m) ((P.mechX m u d a b).map (P.emb M.σ))
  error (M : P.Mode) (d a b) :
    MatSmall (-(P.A * (m : ℝ)))
      ((P.grad d m).change (P.grad d m) ((P.mechX m u d a b).map (P.emb M.σ)) -
        (P.sys E M.σ).X (P.F m M.σ) (P.dirX d a b))

variable {m : ℕ}

def Affordable (u : P.T → qbar) (g : P.Instrument m) : Prop :=
  ∀ d, affineHeight (fun x : d.Arg × P.State m × P.State m => P.raw u g d x.1 x.2.1 x.2.2)
    ≤ P.allowance m

variable {P} {u : P.T → qbar} {E : P.B.W → ℂ}
  (T : P.Timed m) (U : P.Tuned m u E)

include T in
lemma Timed.token_one : 1 ≤ token m := by unfold token; linarith [T.length]

include T in
lemma Timed.token_le : token m ≤ P.allowance m := by
  refine le_trans ?_ T.spend
  unfold token; linarith [T.length]

variable (g : P.Instrument m) (M : P.Mode) (d : P.Addr) (a : d.Arg)

include T U

lemma small_letter (l) :
    MatSmall (2 * token m) ((P.letter u g d a l).map (P.emb M.σ)) := by
  have le : token m ≤ 2 * token m := by linarith [T.token_one]
  cases l
  case X => rw [letter]; exact (U.x M _ _ _).mono le
  case Y =>
    rw [letter, P.map_mechY m E, exact_Y]
    exact (T.y _ _).mono le
  case H b =>
    rw [letter]
    refine (P.mech_small g b M.σ (T.std b)).mono ?_
    rw [max_eq_right (by linarith [T.token_one, T.length])]
    linarith [T.token_one]

lemma small_raw :
    MatSmall (P.allowance m) ((P.raw u g d a).map (P.emb M.σ)) := by
  rw [play_map, play]
  refine (MatSmall.list_prod (fun l _ => small_letter T U g M d a l)).mono ?_
  rw [word_length]
  have := T.dim
  unfold token at *
  linarith only [this, T.length, T.spend]

lemma simulate
    (motion : Bool → P.GateMat m ℂ) (v : ℝ)
    (vlo : (m : ℝ) ≤ v) (vhi : v ≤ P.A * (m : ℝ))
    (comm : ∀ b, (P.grad d m).change (P.grad d m) (motion b) = motion b)
    (hH : ∀ b, Near (P.rel m) (-v) ((P.mech g b).map (P.emb M.σ)) (motion b))
    (G : P.Decoder m) (hG : G.Small (token m))
    (w : P.ModelMat m)
    (hw : RankErr (8 * P.rate) (G.change G (play (P.cmd m E M.σ d a motion))) w) :
    Near (card (P.State m) / (P.B.b : ℝ)^600) (-(v / 2))
      ((G.comp (P.grad d m)).change (G.comp (P.grad d m))
        ((P.raw u g d a).map (P.emb M.σ))) w := by
  let f l := (P.grad d m).change (P.grad d m) ((P.letter u g d a l).map (P.emb M.σ))
  have hf (l) : MatSmall (6 * token m) (f l) :=
    ((small_letter T U g M d a l).change (T.grad d) (T.grad d)).mono (by linarith only [T.dim])
  have hn (l) : Near (P.rel m) (6 * token m - v) (f l) (P.cmd m E M.σ d a motion l) := by
    unfold f
    cases l
    case X b =>
      rw [letter, cmd]
      exact (U.error M d a b).near.mono P.rel_nonneg (by linarith only [vhi, T.token_one])
    case Y b =>
      rw [letter, cmd, P.map_mechY m E, grad_Y]
      exact (Near.refl _ _).mono P.rel_nonneg le_rfl
    case H b =>
      rw [letter, cmd, ← comm]
      exact ((hH b).change (T.grad d) (T.grad d)).mono le_rfl (by linarith only [T.dim, T.token_one])
  have hv : 0 ≤ v := (Nat.cast_nonneg _).trans vlo
  rw [Coord.comp_change, play_map, play, Coord.change_list_prod]
  refine (((Near.list_prod hv (fun l _ => hn l) (fun l _ => hf l)).change hG hG).trans_lowRank
    hw.low).mono ?_ ?_
  · rw [G.card, rel, word_length]
    push_cast
    calc
      _ = card (P.State m) * (16 * P.rate) := by ring
      _ ≤ _ := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left T.rate (by positivity)
  · rw [word_length]
    have := T.dim
    unfold token at *
    linarith only [this, T.length, vlo]

omit T U

lemma A_mul_ge (P : Config) (m : ℕ) : (m : ℝ) ≤ P.A * (m : ℝ) :=
  le_mul_of_one_le_left (by positivity) (by exact_mod_cast P.Apos)

variable [NeZero m]

def columns (u : P.T → qbar) (g : P.Instrument m) : Columns P.B where
  S := P.State m
  wt := P.wt
  raw i k c := P.raw u g ⟨i,k,c⟩
  Aux := P.Aux
  Spine := P.Spine m

include T U

lemma reference :
    (columns u g).Reference P.s.β (P.price m) := by
  refine ⟨P.pad, P.κ, P.refDecoder m U.sep, P.refPad, U.ref.mono T.token_le, ?_⟩
  intro i k c x
  let d : P.Addr := ⟨i,k,c⟩
  have hs := simulate T U g P.home d x (P.refMotion m E) m le_rfl (P.A_mul_ge m)
    (fun b => by rw [ref_wire, grad_wire])
    (fun b => P.near_ref g E b)
    _ U.ref _ ((P.ref_decodes m d x U.sep (T.tight.hits d x)).mono
      (T.tight.fee.trans (by linarith only [P.rate_pos])))
  exact hs.mono le_rfl (neg_le_neg T.refCost)

lemma saving (hm : P.B.Masked M.pad) :
    (columns u g).Saving P.s.β (P.price m) M.σ.val := by
  refine ⟨(mem_GK _).mp M.fixed _ P.s.β_mem, fun i k c x => small_raw T U g M ⟨i,k,c⟩ x,
    M.pad, P.saveDecoder m M U.sep, hm, (U.save M).mono T.token_le, ?_⟩
  obtain ⟨w, hw, hH⟩ := P.near_save g E M
  intro i k c
  let d : P.Addr := ⟨i,k,c⟩
  refine ⟨fun x => play (P.plan m E M w d x),
    Braid.Ported.mono (P.port_play m E M w d) T.ports, fun x => ?_⟩
  have hs := simulate T U g M d x (P.saveMotion m E M w) (P.A * (m : ℝ)) (P.A_mul_ge m) le_rfl
    (fun b => by rw [saveMotion, grad_wire]) hH
    _ (U.save M) _ (P.save_decodes m M w d x U.sep hw T.tight)
  exact hs.mono le_rfl (neg_le_neg T.saveCost)

lemma valid_columns (hu : P.Affordable u g) :
    (columns u g).Valid P.s.β P.wtMax (P.price m) where
  wt_le := P.wt_le
  size := T.size
  aux_size := T.aux
  height i k c := hu ⟨i,k,c⟩
  reference := reference T U g
  saving := by
    rw [one_div]
    apply Often.mono P.saves le_rfl
    rintro σ ⟨h,h',pad,τ,hm,hr⟩
    exact saving T U g ⟨⟨σ,h'⟩,h,pad,τ,hr⟩ hm

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
