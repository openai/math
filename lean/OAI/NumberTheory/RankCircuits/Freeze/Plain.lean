/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Vertical

public import OAI.NumberTheory.RankCircuits.Freeze.Wind
public import OAI.NumberTheory.RankCircuits.Freeze.Thin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Square

variable {z : Archive}


@[internal] def steady (z : Archive) (u : Wave z.E) : Vibe z := iconst _ u
@[internal] def plain (z : Archive) (u : Wave z.E) : Swarm z := uniform (steady z u)

variable {u v : Wave z.E}

theorem steady_apply (i) : steady z u i = u := iconst_apply ..

theorem plain_one : plain z 1 = 1 := by standardize; rfl
theorem plain_mul : plain z (u*v) = plain z u * plain z v := by standardize; rfl

theorem plain_signal {r} (h : Watch r u) : Signal r (plain z u) :=
  signal_uniform fun i => by rw [steady_apply]; exact h

theorem plain_safe {r} (h : Watch r u) (m : r ≤ Q 100000000) : Safe (plain z u) :=
  (plain_signal h).safe m

namespace Torch

variable (T : Torch z)

@[internal] def emit (u : Wave z.E) : z.main.mat := T.vertical (steady z u)

theorem branch_plain : T.branch (plain z u) = z.main.vert (T.emit u) := T.branch_uniform _

theorem emit_mul : T.emit (u*v) = T.emit u * T.emit v := by
  have p : steady z (u*v) = steady z u * steady z v := by standardize; rfl
  rw [emit,p]
  exact T.keys.cast_mul ..

open Keys in
private theorem keys_add {E : EC.Env} {j : EC.Job E} {L : Type}
    (a : Action j L) (u v : Board j → j.K) :
    mat a (u+v) = mat a u + mat a v := by
  classical
  exact Spectral.Shift.mat_add ..

open Keys in
private theorem pass {E : EC.Env} {j : EC.Job E} {I L : Type}
    [DecidableEq (I × L)] (a : Action j L) (x : j.K) :
    Pas.bundle (fun _ : I => mat a (fun _ => x)) = x • (1 : Matrix _ _ j.K) := by
  classical
  have h : mat a (fun _ => x) = Matrix.diagonal (fun _ => x) :=
    a.color_mat (tone_perfect j) (fun _ => x)
  ext ⟨i,p⟩ ⟨k,q⟩
  simp [Pas.bundle_apply, h, Matrix.diagonal_apply, Matrix.one_apply, ite_and]

theorem emit_add : T.emit (u+v) = T.emit u + T.emit v := by
  standardize
  classical
  rw [← Pas.bundle_add]
  congr 1
  funext i
  exact keys_add ..

theorem emit_foam (x : z.k.K) : T.emit (foam x) = z.main.scalar x := by
  standardize
  exact @pass ..

theorem emit_zero : T.emit 0 = 0 := by
  rw [← foam_zero,T.emit_foam]
  standardize; exact zero_smul ..

theorem emit_full (h : Lit u) : z.main.Full (T.emit u) :=
  T.keys.cast_full (fun _ => by rw [steady_apply]; exact h)

theorem price_emit {r} (h : Watch r u) : z.main.price (T.emit u) ≤ₐ[z.main.G.v] r := by
  have f := (plain_signal h).price_st T
  rwa [T.branch_plain,z.main.priceB_vert] at f

variable [PlaceAPI]

theorem thin_price (h : Thin u) : z.main.price (T.emit u) ≼ breeze := by
  induction h with
  | watch p b => trop [T.price_emit p]
  | @salt a l =>
    rw [emit_foam]
    have r := z.main.price_scalar_le_weil a
    rw [z.main_n,pencilWidthN_cast] at r
    trop
  | add => rw [emit_add]; trop
  | mul => rw [emit_mul]; trop

theorem thin_cheap (h : Thin u) : z.main.Cheap (T.emit u) := by trop [T.thin_price h]

theorem plain_ready (h : Buoy u) : z.main.ReadyPilot (T.branch (plain z u)) := by
  rw [T.branch_plain]
  refine ⟨?_,fun σ => ?_⟩
  · rw [z.main.priceB_vert]; trop [T.thin_price h.thin]
  · rw [z.main.vert_apply]
    exact T.emit_full h.lit

open HX
set_option synthInstance.maxSize 4096

variable {s : Slot}

theorem cold_plain_hom (hs : z.main.Live s) (h : Buoy u) :
    (T.cold s (plain z u)).hom = z.main.ver s (T.emit u) := by
  rw [cold,z.main.pilot_hom hs (T.plain_ready h),T.branch_plain]

theorem cold_plain_mul (hs : z.main.Live s) (hu : Buoy u) (hv : Buoy v) :
    T.cold s (plain z (u*v)) = T.cold s (plain z u) * T.cold s (plain z v) := by
  apply HX.Obj.Iso.hom_injective
  rw [HX.Obj.Iso.hom_mul,T.cold_plain_hom hs hu,T.cold_plain_hom hs hv,
    T.cold_plain_hom hs (hu.mul hv),T.emit_mul]
  exact z.main.ver_mul hs (T.thin_cheap hu.thin) (T.thin_cheap hv.thin)

end Torch
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
