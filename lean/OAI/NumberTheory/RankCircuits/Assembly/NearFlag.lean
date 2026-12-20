/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Nudge
public import OAI.NumberTheory.RankCircuits.Assembly.Height
public import OAI.NumberTheory.RankCircuits.Assembly.Grab

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth HX HX.Obj Square

set_option synthInstance.maxSize 4096

namespace HX.Obj.Flag

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
variable {X Y Z T : V.Flag} {k : ℝˢ}

/-- Limited literal discrepancy. -/
def Close (X Y : V.Flag) := ∃ k : ℝˢ, 0 < k ∧ k ≼ 1 ∧ X.Nudged Y k

namespace Nudged

theorem close (h : X.Nudged Y k) (f : k ≼ 1) : X.Close Y :=
  ⟨_, lt_max_of_lt_right one_pos, by trop, h.mono (le_max_left ..)⟩

theorem fits {g : Scale} (h : X.Nudged Y k) (y : Y.Fits g) (m : g.Mod k) : X.Fits g :=
  let ⟨_,p,b⟩ := y; (h.box b).fits (p.add m)

theorem unit (h : X.Nudged Y k) (m : G.Mod k := by score_mod) :
    X.unitPt ≤ Y.unitPt.shift (G.res k) := by
  rw [← Y.unitPt_shift m]
  exact unitPt_mono h.le_shift

theorem nd_sq (h : X.Nudged Y k) (m : G.Mod k := by score_mod) :
    X.nd Y ^ 2 ≤ G.res k * X.nd₁ Y :=
  X.unitPt.d_sq_le_d₁ _ _ h.unit h.symm.unit

theorem nd₁ (h : X.Nudged Y k) (m : G.Mod k := by score_mod) :
    X.nd₁ Y ≤ max (G.res k) 0 := by
  rw [nd₁_eq]
  exact (div_le_iff₀ V.volumeUnit_pos).mpr (h.d₁.trans
    (mul_le_mul_of_nonneg_left V.dim_le_volumeUnit (le_max_right ..)))

end Nudged


namespace Close

theorem refl (X : V.Flag) : X.Close X := (Nudged.refl X).close (by trop)

theorem symm : X.Close Y → Y.Close X
  | ⟨k,p,f,h⟩ => ⟨k,p,f,h.symm⟩

theorem trans : X.Close Y → Y.Close Z → X.Close Z
  | ⟨_,_,_,h⟩,⟨_,_,_,i⟩ => (h.trans i).close (by trop)

theorem fits {g : Scale} (h : X.Close Y) (y : Y.Fits g) : X.Fits g :=
  let ⟨_,_,_,i⟩ := h; i.fits y (by trop)

theorem nd (h : X.Close Y) : X.nd Y ≼ 1 := by
  obtain ⟨k,_,_,i⟩ := h
  have m : G.Mod k := by trop
  rtrop [i.nd_sq,i.nd₁]

theorem tiny_nd (h : X.Close Y) (e : X.nd₁ Y ≺ 1) : X.nd Y ≺ 1 := by
  obtain ⟨k,_,_,i⟩ := h
  have m : G.Mod k := by trop
  rtrop [i.nd_sq]

theorem seg (x : X.Close Z) (y : Y.Close Z) {r : ℝˢ} (p : 0 ≤ r) (u : r ≤ 1) :
    (X.seg Y r).Close Z := by
  obtain ⟨_,_,_,h⟩ := x; obtain ⟨_,_,_,i⟩ := y
  simpa only [seg_self] using (h.seg i p u).close (by trop)
