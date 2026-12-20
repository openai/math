/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Biscuit.Oven
public import OAI.NumberTheory.RankCircuits.Pas.Motion.Retie

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Ink

variable [PlaceAPI] {z : Archive} {F : Cab z} {ε : ℝˢ} {s : Slot}
  {m : ℕˢ} {D : Rotor z.Spect m}

namespace Oven

variable (e : Oven ε s)
include e

section
omit [PlaceAPI]

lemma via_ramp {P : zMat z.Spect} (l : LoadsMat P) :
    (z.main.rampX s).Via ((z.helm s).seat P) (z.main.rampX s) :=
  have k := z.main.rampX_follows (e.live (z:=z))
  k.via k (fun r _ => Stairs.move_ker ((link_res z e.live (s.thin_le r)).seat l))

lemma send_ramp (p : Bit z.Spect) :
    e.wire.send p (z.main.rampX s) = (z.main.rampX s).prod (z.main.rampX s) :=
  e.wire.send_eq p _ (fun _ => z.main.rampX s)
    (fun _ _ => e.via_ramp (p.load_leg ..)) (fun _ _ => e.via_ramp (p.load_leg ..))

lemma rotate_ramp (σ : HPerm z.Spect) :
    (z.helm s).rot σ • z.main.rampX s = z.main.rampX s := by
  apply Flag.Via.fixed
  rw [e.wire.rot_hom]
  exact e.via_ramp (e.wire.ok_rot _)

omit e in
lemma deal {o o' : Orders z.Spect}
    (h : hpFree D.strip o) (j : hpFree D.strip o') :
    ∃ σ, hrotate σ (D.paint o) = D.paint o' := by
  obtain ⟨x,a⟩ := D.seated o h
  obtain ⟨y,b⟩ := D.seated o' j
  obtain ⟨σ,c⟩ := tether x y
  use σ
  rw [Rotor.paint,Rotor.paint,← a,← b]
  standardize with c; funext; simp only [Function.comp_apply,c.get]

lemma rotate_stripe {f g : Paint z.Spect}
    (u : Printable z.main.G f) (v : Printable z.main.G g) {σ} (k : hrotate σ f = g) :
    (z.helm s).rot σ • (z.helm s).stripe f = (z.helm s).stripe g := by
  have m {f g} (a : Printable z.main.G f) (b : Printable z.main.G g) {σ}
      (c : hrotate σ f = g) :
      ((z.helm s).stripe f).Via ((z.helm s).rot σ).hom ((z.helm s).stripe g) := by
    rw [e.wire.rot_hom]
    subst g
    exact (e.wire.stripe a).image e.wire (e.wire.stripe b) (e.wire.ok_rot _) (fits_hrotate σ f)
  apply (m u v k).smul_eq _ (m v u (σ:=σ⁻¹) (k ▸ hrotate_symm ..))
  exact ((z.helm s).rot σ⁻¹).2.1

lemma roll_gate (T : Torch z) (v : D.Valid s.t) {o} (h : hpFree D.strip o) :
    ∃ u : (z.main.X s).Aut, u • D.sorted z s o = D.gate T s := by
  have l : hpFree D.strip (natural _) := by standardize; intros i j; rfl
  obtain ⟨σ,k⟩ := deal h l
  have t : (z.helm s).rot σ • D.sorted z s o = D.sorted z s (natural _) := by
    rw [v.sorted_eq, v.sorted_eq, act_add, act_scale, e.rotate_ramp,
      e.rotate_stripe (v.ink o) (v.ink _) k]
  use T.yaw s (-D.k) * D.pulse z s * (z.helm s).rot σ
  rw [mul_smul,t,mul_smul]; rfl

end

lemma weight (F : Cab z) (v : D.Valid s.t) {o} (h : hpFree D.strip o) :
    (e.topping F (D.gate F.torch s)).npair (e.topping F (D.gate F.torch s)) =
    (e.topping F (D.sorted z s o)).npair (e.topping F (D.sorted z s o)) := by
  obtain ⟨u,w⟩ := e.roll_gate F.torch v h
  unfold topping
  rw [e.wire.send_np e.mass,e.wire.send_np e.mass,← w,← act_scale,Flag.npair_eq,Flag.npair_eq,
    Flag.smul_eq,Iso.pair_move]
