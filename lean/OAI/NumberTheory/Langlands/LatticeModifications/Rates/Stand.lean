module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Stake
public import OAI.NumberTheory.Langlands.JoinKernel
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayBasic

/-!
# Two-lattice pricing stand

Use a denominator lattice containing both points, with a rebate
against one of them. Prices can be witnessed in the denominator,
via containment and shifted survival.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open scoped Ac

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C]
  [Measured C] [LengthComplete C]

section
variable {P : FG C} {L : LForm P} {B D : FB C} {x y : L.Cell}

/-- Common denominator for sales. -/
structure Stand (_a : Portrait x B) (_b : Portrait y D) (c : ℝ) where
  N : FB C
  plate : Portrait (x ⊔ shift y (-c)) N

instance (a : Portrait x B) (b : Portrait y D) (c : ℝ) : Nonempty (Stand a b c) :=
  let ⟨_,⟨e⟩⟩ := a.joinable (b.shift (-c))
  ⟨_, e⟩

namespace Stand

variable {c : ℝ} {a : Portrait x B} {b : Portrait y D} (w : Stand a b c)

def left : Mor B w.N := a.inc w.plate le_sup_left

def right : Mor D w.N := (b.shift (-c)).inc w.plate le_sup_right

def offer (H : ℝ) (s : Sb P) : Sb (win H w.N) :=
  ((win H).map w.left).push (a.patch H s)

def showpiece (H : ℝ) (s : Sb P) : Sb (win H w.N) :=
  ((win H).map w.right).push (b.patch H s)

lemma right_inc (h : y ≤ shift (x ⊔ shift y (-c)) c) :
    w.right = b.inc (w.plate.shift c) h := by
  rw [eq_comm, Portrait.inc_eq, Portrait.shift_hom, ← Mor.seq_assoc,
    right, Portrait.gen_inc, Portrait.shift_hom, Mor.seq_assoc,
    tauIso_neg]
  simp

lemma showpiece_eq (H : ℝ) (s : Sb P) :
    w.showpiece H s = (b.shift (-c)).carried w.plate le_sup_right H s := by
  rw [Portrait.carried, Portrait.patch_move]
  rfl

variable [ResidueKit.{0}] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]

lemma left_ker : ((res C).map w.left).ker ≤ (a.resid.log y).ge c := by
  have h := a.ker_inc_le_log (b.shift (-c)) w.plate rfl le_sup_left
  rw [Resid.ge_log_shift, zero_sub, neg_neg] at h
  exact h

lemma right_ker : ((res C).map w.right).ker ≤ (b.resid.log x).ge (-c) := by
  have k : shift (x ⊔ shift y (-c)) c = y ⊔ shift x c := by
    rw [shift_sup, shift_shift, neg_add_cancel, shift_zero, sup_comm]
  have h := b.ker_inc_le_log (a.shift c) (w.plate.shift c) k
    (k.symm ▸ le_sup_left)
  rw [Resid.ge_log_shift, zero_sub, ← w.right_inc] at h
  exact h

end Stand
end

namespace Stand

open EN
variable [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  [BT.AptAPI.{0}] [VelocityKit.{0}] [ResidueKit.{0}] [TangentAPI.{0,0}]
  {K : LabelKit} {R : KitRep K (FB C)} {G : Geo K} {V : Vocal R G} {A : Lab K}
  {B D : FB C} {c : ℝ} {x y : State G A}
  {a : Portrait (V.draw x) B} {b : Portrait (V.draw y) D} (w : Stand a b c)
  {u : Stake G A} {s : Sb (R.fiber.wire A)}
  {H d m k : ℝ}

theorem pitch_low (hq : Studio V) (hs : s ≤ u.cut V) (hH : 0 ≤ H) (hd : 0 ≤ d)
    (hk : 0 < k) (hf : d + m ≤ u.fee x y - c) :
    gap (w.offer H s) (spend d (w.showpiece H s)) ≤ toll u.tax m (dist x y) k / k := by
  have z : m ≤ 0 - d + -c - 0 - u.fee y x := by
    unfold Stake.fee at *
    linarith [beta_comm u.dir y x]
  have h := u.compare hq hs (shift_zero _) rfl a (b.shift _) w.plate le_sup_left
    (show shift (V.draw y) (-c) ≤ _ from le_sup_right) hH le_rfl hd hk z
  rw [tau_nonpos le_rfl, Mor.aid_push, ← w.showpiece_eq] at h
  exact h

theorem pitch_high (hq : Studio V) (hs : s ≤ u.cut V) (hH : 0 ≤ H) (hd : 0 ≤ d)
    (hk : 0 < k) (hf : u.fee x y - c + m ≤ d) :
    gap (spend d (w.showpiece H s)) (w.offer H s) ≤ toll u.tax m (dist x y) k / k := by
  have z : m ≤ d - 0 + 0 - -c - u.fee x y := by linarith
  have h := u.compare hq hs rfl (shift_zero _) (b.shift _) a w.plate le_sup_right
    le_sup_left hH hd le_rfl hk z
  rw [tau_nonpos (le_refl (0 : ℝ)), Mor.aid_push, ← w.showpiece_eq, dist_comm] at h
  exact h

end Stand
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
