/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Boiler.Hold

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth ScaleSeq Square Igneous VF
set_option synthInstance.maxSize 4096

@[trop_unfold] abbrev lampWidth := wickRatio ^ 2

inductive Shore where
  | inside
  | outside

namespace Shore

def factor : Shore → ℝˢ
  | .inside => 1 - wickRatio
  | .outside => 1 + wickRatio

def count : Shore → ℕˢ
  | .inside => QN 10000000 - 1
  | .outside => QN 10000000 + 1

def deep (i : Shore) := pencilWidthN / (QN 10000000)^3 * i.count

variable (i : Shore)

@[trop_trigger factor] lemma nearly : i.factor =ₐ[gS.v] 1 :=
  by cases i <;> rw [factor] <;> trop

lemma cast_count : (i.count : ℝˢ) = Q 10000000 * i.factor := by
  have p : Q 10000000 * wickRatio = 1 := mul_inv_cancel₀ (by trop)
  cases i <;> rw [count,factor]
  · rw [mul_sub,p,mul_one]
    have n : (1:ℝˢ) ≤ Q 10000000 := by trop
    rw [← QN_cast] at n ⊢
    standardize with n; exact_mod_cast Nat.cast_sub (R:=ℝ) (by exact_mod_cast n)
  · push_cast
    rw [mul_add,p,mul_one,QN_cast]

@[trop_trigger hnatCast]
lemma cast_deep : (i.deep : ℝˢ) = pencilWidth * (lampWidth * i.factor) := by
  have d : (QN 10000000)^3 ∣ pencilWidthN :=
    ((TwoSize.qn _).pow _).dvd (TwoSize.qn _) (by push_cast; trop)
  have c : ((pencilWidthN / (QN 10000000)^3 : ℕˢ) : ℝˢ) * ((QN 10000000 : ℕˢ) : ℝˢ)^3 =
      pencilWidthN := by
    standardize with d; exact_mod_cast Nat.div_mul_cancel d
  rw [QN_cast,pencilWidthN_cast] at c
  rw [deep]
  push_cast
  rw [i.cast_count]
  conv_rhs => rw [← c]
  unfold lampWidth wickRatio
  field_simp [(Q_pos 10000000).ne']

attribute [local trop_trigger hintCast] hintCast_hnatCast

lemma hold (z : Archive) {H : Slot} {p} (hs : H.Good gS) (hp : InPacket p) :
    Hold z H p i.deep :=
  ⟨hs,hp,by trop only,by trop only⟩

lemma fare (z : Archive) (p : HPrime) :
    z.main.fare p i.deep = (lampWidth * i.factor) * p.log := by
  rw [Params.fare,z.main_n,pencilWidthN_cast]
  push_cast
  rw [i.cast_deep,mul_assoc,mul_div_cancel_left₀ _ (by trop)]


/-- Nominal volume. -/
def spaceDeep (H : Slot) (p : HPrime) :=
  lampWidth * H.nu * p.log

lemma sized {H : Slot} {p} (hs : H.Good pin) (hp : InPacket p) :
    Sized (spaceDeep H p) := by unfold spaceDeep; trop

lemma space_props (z : Archive) {H : Slot} {p} (hs : H.Good pin) (hp : InPacket p) :
    0 < z.main.G.res (spaceDeep H p) ∧
    1 ≼ₐ[z.main.G.res pin.v] z.main.G.res (spaceDeep H p) ∧
    z.main.G.Mod (spaceDeep H p) := by rtrop only [sized hs hp]


lemma volume (z : Archive) {H : Slot} {p} (hs : H.Good gS) (hp : InPacket p) :
    (z.main.vault H p i.deep).volumeUnit / z.main.G.res (spaceDeep H p) =ₐ[z.main.G.res gS.v] 1 := by
  have e := (i.hold z hs hp).vaulted.volume
  have c : z.main.fare p i.deep * H.nu = i.factor * spaceDeep H p := by
    rw [i.fare,spaceDeep]; ring
  have r := (i.hold z hs hp).vaulted
  have w := space_props z r.good hp
  rw [← Scale.res_mul (r.room.mf.mono (by trop only)) (by trop only [hs]),
    c,Scale.res_mul (by trop only) w.2.2] at e
  apply AlmostEq.trans (y := z.main.G.res i.factor)
  · rw [AlmostEq,div_sub' w.1.ne',mul_comm]
    trop -triggers only [e,w.1,w.2.1,show z.main.G.res gS.v ≼ₐ[z.main.G.res pin.v] 1 by rtrop only]
  · rtrop only
