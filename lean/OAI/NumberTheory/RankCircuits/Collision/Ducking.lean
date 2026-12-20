/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Unison
public import OAI.NumberTheory.RankCircuits.Collision.Glint
import OAI.NumberTheory.RankCircuits.Por.Lift

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Arena
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V W : C.Obj}
variable {X Y Z T : V.Flag}

lemma bend_shift (X : V.Flag) {a b : ℝˢ} (p : 0 ≤ a) (m : G.Mod a) (n : G.Mod b) :
    (X.shift b n).scale a m = (X.scale a m).shift (a*b) (m.mul n) := by
  simp only [← Flag.plus_const, Flag.scale_add,Flag.const_scale,max_eq_left p]

lemma adjoin_shift (X : V.Flag) (Y : V.Flag) {t : ℝ} (p : 0 ≤ std t) {b} (n : G.Mod b) :
    adjoin X t (Y.shift b n) = (adjoin X t Y).shift (std t*b) (by trop) := by
  unfold adjoin
  rw [bend_shift _ p, Flag.plus_comm, Flag.shift_add, Flag.plus_comm]

lemma duck {f : V ⟶ₕ W} (s : f.Surjective)
    (vol : V.volumeUnit ≼ W.volumeUnit)
    {t} (p : 0 ≤ t) (h : Unison Z (adjoin X t Y))
    {A : W.Flag} {b n} (v : Y.Via f (A.shift b n))
    {c} (m : G.Mod c) (l : std t * b ≤ c) :
    ∃ U, Unison (s.push Z) U ∧ U ≤ (adjoin (s.push X) t A).shift c m := by
  refine ⟨s.push (adjoin X t Y), ?_, ?_⟩
  · have d := (Por.push_gentle s vol).dist Z (adjoin X t Y)
    change Unison (s.cutMap.map _) (s.cutMap.map _)
    trop only [h,d]
  refine (s.push_add_le _ _).trans ?_
  rw [s.push_scale]
  apply (Flag.add_mono le_rfl (Flag.scale_mono ((s.push_le ..).mpr v))).trans
  rw [← adjoin, adjoin_shift _ _ (by standardize; exact p)]
  exact Flag.shift_mono le_rfl l

lemma Unison.owe_bound (h : Unison X Z) {a} (p : 0 ≤ a) {m : G.Mod a}
    (l : Z ≤ Y.shift a m) : X.nowe Y 0 ≤ₐ[2] G.res a := by
  have n : 0 ≤ G.res a := by rtrop
  have k := Pt.owe_mono _ _ _ _ (Flag.unitPt_mono l) (le_refl Y.unitPt) (le_refl 0)
  rw [Flag.unitPt_shift,Pt.owe_shift,zero_add,Pt.owe_self,max_eq_left n] at k
  exact (h.nowe (.refl Y) 0).le.trans (.of_le
    (k.trans (mul_le_of_le_one_right n V.mass_unitView_le)))

end OAI.NumberTheory.RankCircuits.Collision
