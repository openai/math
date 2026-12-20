module

public import OAI.NumberTheory.ShaAV.SF.Arch.Frame
public import OAI.NumberTheory.ShaFiniteness.Arch.Prism

/- Modified from ShaFiniteness.Arch.Bend; see also credits in ShaFiniteness. -/

/-!
# Bending cuts split by place
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open OAI.NumberTheory.RankCircuits NSA NumberField OAI.NumberTheory.HeckeWeil.AR Stage Obj Paint

variable {u : ParamV} {D : ActDataV u} {d : ℕ}

namespace FrameV

variable (F : FrameV D d) (g : u.Grid d → Gate)

lemma bend_block (i) :
    F.bend g * Op.block F.point i = Op.gate (g i) * Op.block F.point i := by
  classical
  rw [bend, ← Op.control_const, gates]
  obtain ⟨p,_⟩ := F
  dsimp only
  standardize
  simp only [Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  by_cases h : p x = i <;> simp [h]

variable [NeZero d] {S : Square D.script} (t : Tape S) [t.Register]

lemma bend_inv :
    t.act (F.bend g) * t.act (F.bend g⁻¹) = 1 := by
  rw [← t.act_mul (F.bend_good _).rat (F.bend_good _).rat, ← bend_inverse,
    Ring.mul_inverse_cancel _ (F.bend_unit _), t.act_one]

lemma bend_bijective : Function.Bijective (t.act (F.bend g)) := by
  refine Hom.bijective_of_comp ?_ (F.bend_inv g t)
  have e := F.bend_inv g⁻¹ t
  rw [inv_inv] at e
  exact e

def twist (a : D.script.R) := F.bend g⁻¹ * a * F.bend g

omit [NeZero d] in
lemma twist_block {ι : Type} (b : D.S ⟶ᵢ fixed ι) (i j) :
    F.twist g (Op.block b i * F.raw * Op.block b j) = Op.block b i * F.test g * Op.block b j := by
  have hi : Commute (F.bend g⁻¹) (Op.block b i) := F.bend_commute g⁻¹ _
  have hj : Commute (F.bend g) (Op.block b j) := F.bend_commute g _
  simp only [twist,test,mul_assoc,hi.left_comm,hj.eq]

lemma gap_twist {a : D.script.R} (ha : a.Rat D.n) (X Y : t.Cut) :
    gap ((t.act (F.twist g a)).map X) Y =
      gap ((t.act a).map ((t.act (F.bend g)).map X)) ((t.act (F.bend g)).map Y) := by
  rw [← Hom.gap_map_eq (F.bend_bijective g t).1,twist,
    t.act_mul ((F.bend_good _).rat.mul ha) (F.bend_good _).rat,
    t.act_mul (F.bend_good _).rat ha,
    ← Hom.mul_map, ← mul_assoc, ← mul_assoc,bend_inv,one_mul,Hom.mul_map]

end FrameV

namespace Canvas

variable [NeZero d] {S : Square D.script} {t : Tape S} [t.Register]
    [IsTotallyComplex D.script.K] {n : ℕ} {w : ℝ} (c : Canvas t n w)
    (F : FrameV D d) (g : u.Grid d → Gate)

lemma bend_meshV (z) :
    t.act (F.bend g) * (c.mesh F.point).e z =
      (c.mesh F.point).e z * t.act (Op.gate (g z.2)) := by
  rw [← (c.gate_commute_mesh ..).eq]
  have e : (c.mesh F.point).e z = t.act (Op.block F.point z.2) * c.prism.e z.1 :=
    (c.prism_commute_block F.point z.1 z.2).eq
  rw [e, ← mul_assoc, ← mul_assoc,
    ← t.act_mul (F.bend_good _).rat (Op.rat_block ..),
    F.bend_block, t.act_mul (Op.rat_gate _) (Op.rat_block ..)]

lemma bend_glueV {X} (hx : ∀ v, t.Cheap (X v)) (hs : ∀ v, t.Sp (X v)) :
    (t.act (F.bend g)).map (c.prism.blocks.glue X) =
      (c.mesh F.point).blocks.glue (fun z => t.motion (g z.2) (X z.1)) := by
  have h : (c.mesh F.point).blocks.glue (fun z => X z.1) = c.prism.blocks.glue X :=
    c.prism.joint_glue _ _ (fun v => c.stable_prism (hx v) (hs v) _)
      (fun v _ => hs v (Op.good_block ..) (Op.pure_block ..))
  have he z := c.stable_mesh F.point (hx _) (hs _) z (X := X z.1)
  rw [← h, (c.mesh F.point).glue_map he, Hom.map_iSup, (c.mesh F.point).glue_map ?_]
  · refine iSup_congr fun z => ?_
    rw [← Hom.mul_map, c.bend_meshV, Hom.mul_map, t.motion_apply]
  · intro z
    rw [t.motion_apply]
    exact (he z).map (c.gate_commute_mesh ..).symm.eq

end Canvas
end OAI.NumberTheory.ShaFiniteness.Arch
