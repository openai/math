module
public import OAI.NumberTheory.Langlands.Cutter
public import OAI.NumberTheory.Langlands.Reservoir.Astern
import OAI.NumberTheory.Langlands.Cloud.Refloat

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac
open LatticeModifications PIT Bench Thread Filter DG _root_.CategoryTheory

variable {I D : Type} [AddCommGroup D] (A : Cloud) [QLinear A.C]
  {b : (A.river I).Boat} {H : Hedge b.M} {eff : D → Prop}
  {v : Skiff I D} (x : v.Trim H) (k : H.Oar)
local notation "U" => H.st.U
local notation "G" => H.grove.seeds eff
local notation "[" X "]ₘ" => A.moored H.st.U X

variable {C : TriCat.{0}} (y : (H.grove.seeds eff).Rep C)


variable [Serre.Available.{0}] [Brew] {t : ℝ} {Q : Price C} {K : ℝ}
  (s : Astern x k y t Q K)

def cutter : Cutter A x k y t Q K where
  L := (A.refloat U t).seq s.L
  short h := s.short ((A.refloat_exact U t) h)
  narrow X := s.narrow _
  mass X := by
    have h := s.mass (A.refloat U t X)
    rw [A.refloat_len] at h
    exact h
  seat X := s.seat [X]ₘ
  line X Y f := by
    have h := s.line [X]ₘ [Y]ₘ (A.fleet U X Y (fun _ => f))
    rw [← A.refloat_coeff U t X Y f] at h
    exact h

end OAI.NumberTheory.Langlands.Reservoir
