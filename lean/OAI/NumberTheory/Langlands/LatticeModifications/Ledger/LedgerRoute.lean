module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ledger

/-!
# Ledger routes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ledger

open Lab Supply

variable {F G H : Face}
  {C D E ι κ ν : Type}
  [AddCommGroup C] [AddCommGroup D] [AddCommGroup E]
  [Module ℚ C] [Module ℚ D] [Module ℚ E]
  (L : Ledger F C ι) (M : Ledger G D κ) (N : Ledger H E ν)

/-- Change of label under a ledger map. -/
def forward (f : C →ₗ[ℚ] D) : (ι → ℚ) →ₗ[ℚ] (κ → ℚ) :=
  M.chart.toLinearMap.comp ((G.pack.comp L.width).prod (f.comp L.yaw))

theorem forward_apply (f : C →ₗ[ℚ] D) (z) :
    L.forward M f z = M.label (L.width z) (f (L.yaw z)) := rfl

@[simp] theorem forward_id : L.forward L LinearMap.id = LinearMap.id :=
  LinearMap.ext L.label_self

/-- The second ledger extends the first via a given map. -/
structure Allows (f : C →ₗ[ℚ] D) : Prop where
  face : F ⊆ G
  eff {c} : L.eff c → M.eff (f c)
  live {x c} : L.live x c → M.live x (f c)

theorem allows_id : L.Allows L LinearMap.id :=
  ⟨fun _ h => h, fun h => h, fun h => h⟩

theorem forward_label (f : C →ₗ[ℚ] D) {x} (hx : F.supports x) (c) :
    L.forward M f (L.label x c) = M.label x (f c) := by
  rw [forward_apply, width_label _ hx, yaw_label]

@[simp] theorem yaw_forward (f : C →ₗ[ℚ] D) (z) :
    M.yaw (L.forward M f z) = f (L.yaw z) :=
  M.yaw_label (L.width z) (f (L.yaw z))

theorem width_forward (h : F ⊆ G) (f : C →ₗ[ℚ] D) (z) :
    M.width (L.forward M f z) = L.width z :=
  M.width_label (fun c hc => L.supports_width _ c fun hc' => hc (h hc')) _

theorem forward_comp (h : F ⊆ G) (f : C →ₗ[ℚ] D) (g : D →ₗ[ℚ] E) :
    (M.forward N g).comp (L.forward M f) = L.forward N (g.comp f) :=
  LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, forward_apply, width_forward _ _ h, yaw_forward]; rfl

namespace Allows

variable {L M N} {f : C →ₗ[ℚ] D} {g : D →ₗ[ℚ] E} (h : L.Allows M f)
include h

theorem trans (k : M.Allows N g) : L.Allows N (g.comp f) :=
  ⟨h.face.trans k.face, fun p => k.eff (h.eff p), fun p => k.live (h.live p)⟩

theorem forward {z} (a : L.openAt z) : M.openAt (L.forward M f z) := by
  rw [openAt, yaw_forward, width_forward _ _ h.face]
  exact h.live a

theorem safe [Finite ι] (hL : L.Valid) (hM : M.Valid) :
    (Route.ofRat (L.forward M f)).Safe L.cone M.cone :=
  Route.safe_ofRat _ (fun _ hz => hM.nn_of_openAt (h.forward (hL.openAt_of_pos hz)))

end Allows

end OAI.NumberTheory.Langlands.LatticeModifications.Ledger
