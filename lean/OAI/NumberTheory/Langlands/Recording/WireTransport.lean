module

public import OAI.NumberTheory.Langlands.Recording.WireChange
import OAI.NumberTheory.Langlands.IsoA.MapNorm

/-!
# Preservation of wire costs under sector transport
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace Recording

open Equiv bipro

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C]
  {S : Type*} [Finite S] {X : S → C} (F : Score (Sb (bipro X)))
  {I : Type*} [Finite I]

theorem wireCost_iso {Y : S → C} (e : ∀ s, IsoA (X s) (Y s)) (g : S → Perm I) :
    wireCost ((bipro.iso e).score F) g = wireCost F g := by
  have w : (bipro.iso fun _ => bipro.iso e).trans (wire Y g) =
      (wire X g).trans (bipro.iso fun _ => bipro.iso e) :=
    IsoA.ext (wire_natural _ g).symm
  rw [wireCost, diag_score, ← IsoA.trans_score, w, IsoA.trans_score, IsoA.nd2_score]
  rfl

theorem bitCost_iso {Y : S → C} (e : ∀ s, IsoA (X s) (Y s)) (p : S → Perm I) :
    bitCost ((bipro.iso e).score F) p = bitCost F p :=
  wireCost_iso ..

variable {D : Ac} [Abel D] [Measured D] [LengthComplete D]
  {f : AF C D} {r : ℝ} (h : f.Scales r) (hr : 0 < r)

include hr

theorem wireCost_biproScore (g : S → Perm I) :
    wireCost (h.biproScore F) g = wireCost F g := by
  rw [wireCost, diag_biproScore, ← IsoA.trans_score, ← map_wire, IsoA.trans_score,
    IsoA.nd2_score, ← h.score_iso]
  exact (h.rankHom _).nd2_mapScore hr _ _

theorem bitCost_biproScore (p : S → Perm I) :
    bitCost (h.biproScore F) p = bitCost F p :=
  wireCost_biproScore F h hr _

end OAI.NumberTheory.Langlands.Recording
