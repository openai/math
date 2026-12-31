module

public import OAI.Optimization.Langlands.Fee
public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-! A family of fees respecting change of wire. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open Optimization.Langlands
open scoped Ac

variable {C : Ac} [Tensor C]

structure Fees (S : WireSys C) where
  fee : {X : C} → Fee (S.pred X)
  map_le : ∀ {X Y} (f : Mor X Y) (x), fee (S.map f x) ≤ fee x
  pre_le : ∀ {X Y} (f : Mor X Y) (x), fee (S.pre f x) ≤ fee x
  cyl : ∀ (Y : C) {X} (x), fee (S.ten.cyl Y (X := X) x) = fee x * S.mass Y

namespace Fees

variable {S T : WireSys C} {X Y : C} (D : S.Fees)

lemma le_mass (x : S.pred X) : D.fee x ≤ S.mass X :=
  (D.fee.le_rk S.len.bot x).trans (S.rk_le_mass _)

lemma map_iso (e : IsoA X Y) (x) : D.fee (S.map e.hom x) = D.fee x := by
  apply le_antisymm (D.map_le ..)
  have h := D.map_le e.inv (S.map e.hom x)
  rw [← PP.map_seq] at h
  simpa using h

lemma lcyl (Y : C) (x : S.pred X) :
    D.fee (S.ten.lcyl Y x) = D.fee x * S.mass Y := by
  rw [TensorPP.lcyl, map_iso, cyl]

/-- Pull back by embedding. -/
def pull (f : T.Emb S) : T.Fees where
  fee := {
    toFun := fun x ↦ D.fee (f x)
    nonneg := fun _ ↦ D.fee.nonneg _
    submod := fun x y ↦ by rw [f.app_sup, f.app_inf]; exact D.fee.submod ..
    lip := fun x y ↦ by simpa only [rdist, Emb.gap_app] using D.fee.lip (f x) (f y)
    bot := by rw [f.app_bot, D.fee.bot]
    top := by rw [f.app_top, D.fee.top]
  }
  map_le g x := by change D.fee (f _) ≤ _; rw [f.app_map]; exact D.map_le ..
  pre_le g x := by change D.fee (f _) ≤ _; rw [f.app_pre]; exact D.pre_le ..
  cyl Y _ p := by
    change D.fee (f _) = _
    rw [f.app_cyl, D.cyl, f.mass_eq]

lemma pull_fee (f : T.Emb S) (x : T.pred X) : (D.pull f).fee x = D.fee (f x) := rfl

end Fees
end OAI.NumberTheory.Langlands.WireSys
