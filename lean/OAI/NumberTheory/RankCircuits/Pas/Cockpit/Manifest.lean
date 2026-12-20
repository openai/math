module
public import OAI.NumberTheory.RankCircuits.Pas.Cabin
public import OAI.NumberTheory.RankCircuits.Pas.Numbers

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth ScaleSeq
open Igneous (pencilWidthN pencilWidth gS)

variable {S T : Obj.{0}} {n : ℕˢ}

instance [f : HFinite T] : HFinite (Cabin n T) := by
  standardize with f
  infer_instance

lemma cabin_nonempty (hn : 0 < n) [t : Nonempty T] : Nonempty (Cabin n T) := by
  standardize with hn t
  let : NeZero n := ⟨hn.ne'⟩
  infer_instance

lemma cabin_even (n : ℕˢ) (T : Obj.{0}) : Even (hcard (Cabin n T)) := by
  rw [hcard_Cabin]
  exact ((even_two).mul_left _).mul_right _

lemma log_cabin {n : ℕˢ} (hn : 0 < n) (T : Obj.{0}) [t : Nonempty T] [f : HFinite T] :
    hlog (hcard (Cabin n T)) = 25 * hlog n + 2 * hlog 2 + hlog (hcard T) := by
  rw [hcard_Cabin]
  standardize with hn t f
  have hp := (Nat.card_pos (α:=T))
  push_cast
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity)]
  ring


lemma cabin_mod {T : Obj.{0}} [Nonempty T] [HFinite T]
    (h : gS.Mod (hlog (hcard T))) :
    gS.Mod (hlog (hcard (Cabin pencilWidthN T))) := by
  rw [log_cabin (QN_pos _), QN_cast]
  trop [hlog_two]

namespace Air
variable (a : Air S pencilWidthN T)

@[internal] abbrev long (i : fixed (Fin 12)) : HP S (HFin volLong) :=
  a.wing i volLong_dvd

@[internal] abbrev home : HP S (HFin volLong) := a.long (std 2)

@[internal] abbrev extra : HP S (HFin volExtra) := a.wing (std 8) volExtra_dvd

example : hpOrth a.home a.extra :=
  a.orth_wing (by standardize; decide)

end Air
end OAI.NumberTheory.RankCircuits.Pas
