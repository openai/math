module

public import OAI.NumberTheory.ShaFiniteness.ActData
public import OAI.NumberTheory.ShaAV.SF.Jets.Arena

/-!
# Activation parameters

We keep the arithmetic data and the machine parameters fixed throughout the
construction for all switches. Adapted from `ShaFiniteness.ActData`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC NSA Growth

structure ActDataV (u : ParamV) extends Spectator where
  K : Amb
  [nf : NumberField K]
  [gal : IsGalois ℚ K]
  arena : ArenaV u K

attribute [instance] ActDataV.nf ActDataV.gal

abbrev ActDataV.script {u : ParamV} (a : ActDataV u) : Script where
  K := a.K
  S := a.S
  n := a.n

namespace ParamV
variable {n : ℕˢ}

@[internal] def k (u : ParamV) (n : ℕˢ) (s : ℝ) := dyLen n (s * u.L ^ 2)

def jScale (u : ParamV) (s : ℝ) : u.Index → ℝ
  | none => s * u.L ^ 5
  | some _ => s * u.P ^ C / (u.D : ℝ) ^ 2

@[internal] def j (u : ParamV) (n : ℕˢ) (s : ℝ) (i : u.Index) := dyLen n (u.jScale s i)

variable (u : ParamV) {s : ℝ}

lemma k_sized (hn : 1 ≺ (n : ℝˢ)) (hs : 0 < s) : Sized n (u.k n s) (s * u.L ^ 2) :=
  dyLen_spec hn (mul_pos hs (pow_pos u.L_pos _))

lemma j_sized (hn : 1 ≺ (n : ℝˢ)) (hs : 0 < s) (i : u.Index) :
    Sized n (u.j n s i) (u.jScale s i) := by
  apply dyLen_spec hn
  have hL := u.L_pos
  have hP := u.P_pos
  have hD := u.D_pos
  cases i <;> unfold jScale <;> positivity

instance : Nonempty (HFin (u.k n s)) := (dyLen_powTwo ..).hfin_ne

instance (i : u.Index) : Nonempty (HFin (u.j n s i)) := (dyLen_powTwo ..).hfin_ne

end ParamV
end OAI.NumberTheory.ShaFiniteness
