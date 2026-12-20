/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Hoard

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096

open ScaleSeq Param SQ Filter St

namespace Cab

local notation "g" => z.main.G
local notation "cap" => 20 * deskScale.v
local notation "ι" => z.main.G.ofReal

variable {ε : ℝˢ}


variable {s : Slot} {F : Cab z} (G : Gear z.rankR) (v : ℝ)
variable [Passage] [PassagePlus]

local notation "X" => F.lamp s (std (G.east v))
local notation "V" => z.main.X s
local notation "P" => ι (Swept.opt G)
local notation "m" => ι G.m / 2

omit [PlaceAPI] [Passage] [PassagePlus] in
lemma half_pos : 0 < m := div_pos ((cast_lt ..).mpr (one_pos.trans_le G.hm)) (by norm_num)

lemma Lit.margin_st (r : F.Lit) (h : Needle s)
    {A : (V).Flag} (a : A.box (cap)) :
    P ≤ₐ[2] z.torque.energy s A + (m) * A.nd X ^ 2 := by
  have live : z.main.Live s := by trop only [h.good]
  have unit := z.main.volumeUnit_X (s:=s) (by trop only [h.good])
  have cal := CalSlot.needle (z:=z) h
  rw [unit] at cal
  obtain ⟨Z,b,c,d⟩ := cal.prune (k:=amplitude) (by trop only)
    (by trop only) (by trop only) a
  change (z.torque.energy s Z).val ≤ₐ[deskScale.v] (z.torque.energy s A).val at c
  have e := (r.rig h).moreau 0 (one_pos.trans_le G.hm) v
  rw [F.halo_zero live, sky, F.orbit_zero live (by standardize; rfl), unit] at e
  specialize e Z (b.mono (by trop only))
  rw [cast_div, cast_ofNat] at e
  refine e.trans ((show z.torque.energy s Z ≤ₐ[2] _ by rtrop only [c]).add
    (AlmostLE.of_le ?_))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Z.nd_nonneg _)
    (d X (F.lamp_box _ (ns_std _))) _) (half_pos G).le

lemma Lit.margin (r : F.Lit) (h : Needle s) :
    ∀ᶠ ε in Slow, ∀ A : (V).Flag, A.box (cap) →
      P ≤ₐ[(z.main.G.res ε)⁻¹] z.torque.energy s A + (m) * A.nd X ^ 2 := by
  let grid : Quoin g (cap) := (Quoin.nonempty (by trop only) (by trop only)).some
  have hot := (z.torque.body s 0).legal_hot
  have hi := uniform_max_slack (G:=g) (by trop only)
    (Flag.stocked_on (fun _ : fixed Unit => V) (fun _ => grid.mesh))
    (fun _ Z => P - (z.torque.energy s Z.val + (m) * Z.val.nd X ^ 2))
    (by simp only [Setup.energy,div_eq_mul_inv]; legal)
    (by
      simp only [Setup.energy, Flag.nd,Flag.unitPt, div_eq_mul_inv]
      have : 0 ≤ ((g).res s.mu)⁻¹ := by rtrop only [h.good]
      rich)
    (fun _ Z => by
      have k := Lit.margin_st G v r h (grid.box Z.prop)
      trop only [k])
  filter_upwards [slow_pace,hi] with ε p hi A a
  obtain ⟨Z,b,n,d⟩ := grid.snap (z.torque.body s 0) a
  specialize hi (std ()) ⟨Z,b⟩
  dsimp only at hi
  rw [Scale.res_inv (by trop only [p]) (by trop only [p])] at hi
  have e : P ≤ₐ[(z.main.G.res ε)⁻¹] z.torque.energy s Z + (m) * Z.nd X ^ 2 :=
    by trop only [hi]
  apply e.trans
  refine (AlmostLE.of_le (div_le_div_of_nonneg_right (neg_le_neg d)
    (by rtrop only [h.good]))).add ?_
  apply AlmostLE.mul_left_nonneg _ (half_pos G).le (by rtrop only [p])
  have fit : (X).Fits deskScale :=
    (F.lamp_box _ (ns_std _)).fits (by trop only)
  have k : deskScale.Tiny (Z.nd A).val := by
    have l := nudged_nd n (by trop only) (by trop only)
    rtrop only [l,Z.nd_nonneg A]
  have t := nd_stable (by trop only) ((grid.box b).fits (by trop only))
    fit k (Y':=X) (by rw [Flag.nd_self]; rtrop only)
  rtrop only [p,t]
