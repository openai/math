module
-- OAI.NumberTheory.EllipticRank: cell payload action.
public import OAI.NumberTheory.RankCircuits.Marker.Panels
public import OAI.NumberTheory.RankCircuits.Igneous.Packet

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous
open EC NSA Growth ScaleSeq
open Matrix

section Stir

variable {G I J K : Type*} [AddCommGroup G] [Fintype J]

/-- Matrix-vector using integral coefficients. -/
def stir (A : Matrix I J ℤ) : (J → G) →+ (I → G) where
  toFun x i := ∑ j, A i j • x j
  map_zero' := by funext; simp
  map_add' x y := by funext i; simp [Finset.sum_add_distrib]

theorem stir_apply (A : Matrix I J ℤ) (x : J → G) (i : I) :
    stir A x i = ∑ j, A i j • x j := rfl

@[simp] theorem stir_one [DecidableEq J] (x : J → G) : stir 1 x = x := by
  funext j
  simp [stir_apply, Matrix.one_apply]

theorem stir_mul [Fintype K] (A : Matrix I J ℤ) (B : Matrix J K ℤ) (x : K → G) :
    stir (A * B) x = stir A (stir B x) := by
  funext i
  simp only [stir_apply, mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

end Stir

theorem zsmul_grid_congr {n : ℕ} (p : Grid n) {a b : ℤ}
    (h : (a : ZMod n) = b) : a • p = b • p := by
  have hd : (n:ℤ) ∣ a - b := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simp [h])
  obtain ⟨c,e⟩ := hd
  rw [← sub_eq_zero, ← sub_smul, e, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul]
  simp [show n • p = 0 from Subtype.ext (Grid.val_killed p)]

namespace Rack

variable {E : Env} {r : Rack} {u : Job E}

abbrev Paint (r : Rack) := Payload r.Marker r.Bit

variable (s t : r.Paint)

/-- Extended signal mod d. -/
def hue (x : r.Marks u) (z : r.Bits E) : r.Col → ZMod u.d :=
  Sum.elim x fun k => (z k).val

theorem signal_cast (x : r.Marks u) (z : r.Bits E) (c : r.Col) :
    (signal x z c : ZMod u.d) = hue x z c := by
  cases c <;> simp [signal,hue]

/-- Change on markers conditioned on bits. -/
def repaint (x : r.Marks u) (z : r.Bits E) : r.Marks u :=
  fun i => stir s.mat.val (hue x z) (.inl i)

theorem repaint_eq (x : r.Marks u) (z : r.Bits E) :
    repaint s x z = stir s.bend.val x + stir s.delta (fun j => ((z j).val : ZMod u.d)) := by
  funext i
  rw [repaint,stir_apply,Fintype.sum_sum_type]
  rfl

theorem hue_repaint (x : r.Marks u) (z : r.Bits E) :
    hue (repaint s x z) z = stir s.mat.val (hue x z) := by
  funext c
  cases c with
  | inl i => rfl
  | inr j =>
    rw [stir_apply,Fintype.sum_sum_type]
    simp [Payload.mat_val, Matrix.one_apply,hue]

@[simp] theorem repaint_one (x : r.Marks u) (z : r.Bits E) :
    repaint 1 x z = x := by
  funext i
  simp [repaint,hue]

theorem repaint_mul (x : r.Marks u) (z : r.Bits E) :
    repaint (s*t) x z = repaint s (repaint t x z) z := by
  funext i
  rw [repaint,repaint, Payload.mat_mul, Units.val_mul, stir_mul, hue_repaint]

variable (u) in
def paintPacket : Equiv.Perm (r.Packet u) where
  toFun v := (repaint s v.1 v.2.1, v.2)
  invFun v := (repaint s⁻¹ v.1 v.2.1, v.2)
  left_inv v := Prod.ext (by simp only [← repaint_mul, inv_mul_cancel, repaint_one]) rfl
  right_inv v := Prod.ext (by simp only [← repaint_mul, mul_inv_cancel, repaint_one]) rfl

variable (u) in
@[simp] theorem paintPacket_one : paintPacket (r := r) u 1 = 1 :=
  Equiv.ext fun _ => Prod.ext (repaint_one ..) rfl

variable (u) in
theorem paintPacket_mul :
    paintPacket u (s*t) = paintPacket u s * paintPacket u t :=
  Equiv.ext fun _ => Prod.ext (repaint_mul ..) rfl

/-- Pull on registers, contravariant. -/
def tug : r.Registry u →+ r.Registry u where
  toFun ρ p := stir s.mat.valᵀ (fun c => ρ (p.1,c)) p.2
  map_zero' := by funext p; simp [stir_apply]
  map_add' _ _ := by funext p; simp [stir_apply,Finset.sum_add_distrib]

theorem tug_apply (ρ : r.Registry u) (a : r.Row) (c : r.Col) :
    tug s ρ (a,c) = ∑ k, s.mat.val k c • ρ (a,k) := rfl

@[simp] theorem tug_one (ρ : r.Registry u) : tug 1 ρ = ρ := by
  funext p
  rcases p with ⟨a,c⟩
  simp [tug_apply,Matrix.one_apply]

theorem tug_mul (ρ : r.Registry u) :
    tug (s*t) ρ = tug t (tug s ρ) := by
  funext p
  change stir _ _ _ = _
  rw [Payload.mat_mul,Units.val_mul,transpose_mul,stir_mul]
  rfl

theorem modulate_repaint (x : r.Marks u) (z : r.Bits E) (ρ : r.Registry u) :
    modulate (repaint s x z) z ρ = modulate x z (tug s ρ) := by
  funext a
  change r.chop u a.1 (∑ k, signal (repaint s x z) z k • ρ (a,k)) =
    r.chop u a.1 (∑ c, signal x z c • tug s ρ (a,c))
  apply congrArg
  simp only [tug_apply, Finset.smul_sum, ← mul_smul]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul]
  apply zsmul_grid_congr
  rw [signal_cast, hue_repaint, stir_apply, Int.cast_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [Int.cast_mul, signal_cast,zsmul_eq_mul,mul_comm]

theorem paint_advance (ρ : r.Registry u) :
    paintPacket u s * advance (tug s ρ) = advance ρ * paintPacket u s := by
  apply Equiv.ext
  rintro ⟨x,z,y,d,S⟩
  simp only [Equiv.Perm.mul_apply,paintPacket,advance, Equiv.coe_fn_mk,modulate_repaint]

variable (u) in
/-- Action on registry and cell payload. -/
def paintCell : Equiv.Perm (r.Cell u) :=
  Equiv.prodCongr
    { toFun := tug s⁻¹
      invFun := tug s
      left_inv v := by simp only [← tug_mul,inv_mul_cancel,tug_one]
      right_inv v := by simp only [← tug_mul,mul_inv_cancel,tug_one] }
    (hearPod (paintPacket u s))

theorem paintCell_apply (v : r.Cell u) :
    paintCell u s v = (tug s⁻¹ v.1, hearPod (paintPacket u s) v.2) := rfl

variable (u) in
@[simp] theorem paintCell_one : paintCell (r := r) u 1 = 1 := by
  apply Equiv.ext
  intro v
  simp [paintCell_apply]

variable (u) in
theorem paintCell_mul : paintCell u (s*t) = paintCell u s * paintCell u t := by
  apply Equiv.ext
  intro v
  simp only [Equiv.Perm.mul_apply,paintCell_apply,_root_.mul_inv_rev,tug_mul,paintPacket_mul,map_mul]

/-- Pull through a change of variables. -/
theorem paintCell_shift (ρ : r.Registry u) (v : r.Cell u) :
    paintCell u s (cellShift (tug s ρ) v) = cellShift ρ (paintCell u s v) := by
  simp [cellShift,paintCell_apply,← tug_mul]

theorem observe_paintCell (v : r.Cell u) :
    observe (paintCell u s v) = hearPod (paintPacket u s) (observe v) := by
  rw [paintCell_apply]
  unfold observe
  dsimp only
  rw [← Equiv.Perm.mul_apply,← map_mul,← paint_advance, ← tug_mul, inv_mul_cancel, tug_one, map_mul, Equiv.Perm.mul_apply]

end Rack
end OAI.NumberTheory.RankCircuits.Igneous
