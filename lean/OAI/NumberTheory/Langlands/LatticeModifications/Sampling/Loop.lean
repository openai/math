module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Fount
public import OAI.AlgebraicGeometry.Langlands.Berk.Inner
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.VG
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Rig
import OAI.AlgebraicGeometry.Langlands.FiniteSurj

/-! # Room for chords -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands
open Wall Berk

variable {G : Ground}

structure Loop (F : FieldOver G) (l r a b : ℝ) extends Fount F where
  g : Aˣ
  wide : ∀ x : Berk A, Real.exp (-b) ≤ x g ∧ x g ≤ Real.exp (-a)
  inner : ∀ x : Berk A, Real.exp (-r) ≤ x g → x g ≤ Real.exp (-l) →
    x ∈ Berk.inner F.K A
  center : z g = 1

namespace Loop

variable {F : FieldOver G} {l r a b : ℝ} (L : Loop F l r a b)

def pull {J : Fount F} (f : L.Cover J) : Loop F l r a b where
  toFount := J
  g := Units.map f.map.toMonoidHom L.g
  wide x := L.wide (map f.map x)
  inner x h k := (map_mem_inner_iff f.map f.finite x).mp (L.inner _ h k)
  center := (DFunLike.congr_fun f.over _).trans L.center

lemma obtain (F : FieldOver G) (ha : a < l) (hl : l < 0)
    (hr : 0 < r) (hb : r < b) :
    Nonempty (Loop F l r a b) := by
  obtain ⟨s,v,ax,xl⟩ := VG.between F.K ha
  obtain ⟨t,w,ry,yb⟩ := VG.between F.K hb
  have lo := xl.trans hl
  have hi := hr.trans ry
  let x : BLine.Disk F.K := ⟨0,_,Real.exp_pos _,v⟩
  let y : BLine.Disk F.K := ⟨0,_,Real.exp_pos _,w⟩
  let B : BLine.Box F.K := ⟨x,{y}, by simp [x,y,(Real.exp_pos _).le,(lo.trans hi).le],by simp⟩
  have iff (z : BLine F.K) :
      z ∈ B.set ↔ z 0 ≤ Real.exp (-s) ∧ Real.exp (-t) ≤ z 0 := by
    simp [B,x,y,BLine.Box.set]
  obtain ⟨J⟩ := Rig.obtain (show BLine.pt (1 : F.K) ∈ B.set from
    (iff _).mpr (by
      change dist (1 : F.K) 0 ≤ _ ∧ _
      simp [lo.le,hi.le]))
  have e (z : Berk J.A) : line F.K J.t z 0 = z J.t := by change z (_ - _) = _; simp
  have wide (z : Berk J.A) : Real.exp (-b) ≤ z J.t ∧ z J.t ≤ Real.exp (-a) := by
    have m := (iff _).mp (J.box.mem z)
    rw [e] at m
    exact ⟨(Real.exp_le_exp.mpr (neg_le_neg yb.le)).trans m.2,
            m.1.trans (Real.exp_le_exp.mpr (neg_le_neg ax.le))⟩
  have u := Berk.isUnit F.K (a := J.t) (fun z => ((Real.exp_pos _).trans_le (wide z).1).ne')
  refine ⟨J.toFount,u.unit,wide,fun z h k => J.box.mem_inner ?_,J.eq⟩
  refine interior_maximal (t := {x : BLine F.K | x 0 ∈ Set.Ioo (Real.exp (-t)) (Real.exp (-s))})
    (fun x h => (iff x).mpr ⟨h.2.le,h.1.le⟩)
    (isOpen_Ioo.preimage (by fun_prop))
    (by
      rw [Set.mem_ofPred,e]
      exact ⟨(Real.exp_lt_exp.mpr (neg_lt_neg ry)).trans_le h,
        k.trans_lt (Real.exp_lt_exp.mpr (neg_lt_neg xl))⟩)


def pos (z : L.Spot) := - Real.log ‖z L.g‖

lemma norm_eq (z) : ‖z L.g‖ = Real.exp (-L.pos z) := by
  rw [pos,neg_neg,Real.exp_log]; exact (Real.exp_pos _).trans_le (L.wide (pt z)).1

lemma pos_mem (z) : L.pos z ∈ Set.Icc a b := by
  have w : Real.exp (-b) ≤ ‖z L.g‖ ∧ ‖z L.g‖ ≤ Real.exp (-a) := L.wide (pt z)
  simpa only [L.norm_eq,Real.exp_le_exp,neg_le_neg_iff,Set.mem_Icc] using w.symm

def track (x : F.K) (n : ℤ) : L.A :=
  algebraMap F.K _ x * (L.g ^ n).val

private lemma eval_pow (z : L.Spot) (n : ℤ) :
    z (L.g ^ n).val = z L.g ^ n := by
  change Units.val (Units.map z.toMonoidHom _) = _
  rw [map_zpow,Units.val_zpow_eq_zpow_val]
  rfl

lemma center_track (x n) : L.z (L.track x n) = x := by simp [track,L.eval_pow,L.center]

lemma run {x : F.K} {t} (hx : ‖x‖ ≤ Real.exp (-t)) (n : ℤ) (z : L.Spot) :
    ‖z (L.track x n)‖ ≤ Real.exp (-(t + n * L.pos z)) := by
  rw [track,map_mul,AlgHom.commutes,norm_mul,neg_add,Real.exp_add]
  refine mul_le_mul hx (le_of_eq ?_) (norm_nonneg _) (Real.exp_pos _).le
  rw [L.eval_pow, norm_zpow,L.norm_eq,← mul_neg]
  exact_mod_cast (Complex.exp_int_mul (-L.pos z) n).symm

end Loop
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
