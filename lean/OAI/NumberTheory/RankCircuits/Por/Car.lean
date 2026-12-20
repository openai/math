/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Velocity
public import OAI.NumberTheory.RankCircuits.SQ.RawPts

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


variable {G : Scale} {κC : HX.Sig G} {C : HX G κC}

/-- A tangent velocity plane. -/
structure Car (X : C.Obj) where
  focus : Focus X.unitView
  plane : Plane focus.Tang

namespace Car

variable {X : C.Obj} (c : Car X)

/-- Joint probability measure of the two coordinate velocities. -/
abbrev law : Measure Phase := c.plane.law

/-- Flag A renders PL label f. -/
structure Seen (f : Label) (A : X.Flag) : Prop where
  pl : PL f
  seen : (c.plane.render f).Seen A.unitPt

include c in
lemma volume : X.volumeUnit = X.dim := by
  have h := c.focus.mass
  rw [X.mass_unitView] at h
  exact ((div_eq_one_iff_eq X.volumeUnit_pos.ne').mp h).symm

lemma flag_of_tang {F : Focus X.unitView} (x : F.Tang) : ∃ A : X.Flag, x.Seen A.unitPt := by
  obtain ⟨P,h⟩ := x.exists_seen
  obtain ⟨A,_,rfl⟩ := X.unitView.exists_project P
  exact ⟨A,h⟩

variable {A B : X.Flag} {f g : Label}

lemma exists_seen (h : PL f) : ∃ A, c.Seen f A := by
  obtain ⟨A,k⟩ := flag_of_tang (c.plane.render f)
  exact ⟨A,h,k⟩

namespace Seen
variable {c} (h : c.Seen f A) (k : c.Seen g B)
include h k

lemma sup : c.Seen (fun z => max (f z) (g z)) (A ⊔ B) := by
  refine ⟨h.pl.sup k.pl,?_⟩
  rw [A.unitPt_sup, c.plane.render_sup h.pl k.pl]
  exact h.seen.sup k.seen

lemma inf : c.Seen (fun z => min (f z) (g z)) (A ⊓ B) := by
  refine ⟨h.pl.inf k.pl,?_⟩
  rw [A.unitPt_inf, c.plane.render_inf h.pl k.pl]
  exact h.seen.inf k.seen

lemma seg {t : ℝ} (t' : UnitSeg t) :
    c.Seen (fun z => (1-t)*f z + t*g z) (A.seg B (std t)) := by
  refine ⟨(h.pl.scale _).add (k.pl.scale _),?_⟩
  rw [A.unitPt_seg B (by trop),G.res_std,c.plane.render_seg h.pl k.pl t']
  exact h.seen.seg k.seen t


lemma ui : A.unitPt.UI B.unitPt := h.seen.ui₂ k.seen
lemma bdd : A.nd B ≼ 1 := h.seen.bdd k.seen

lemma nd_sq : HasSt (A.nd B ^ 2) (∫ z, (f z - g z)^2 ∂c.law) := by
  convert h.seen.D k.seen using 1
  exact (c.plane.distance h.pl k.pl).val

lemma ntr : HasSt (A.ntr - B.ntr) (∫ z, f z - g z ∂c.law) := by
  convert h.seen.tr.sub k.seen.tr using 1
  · exact (sub_sub_sub_cancel_right _ _ _).symm
  · exact ((c.plane.mean h.pl).sub (c.plane.mean k.pl)).val

omit k

lemma shift (t : ℝ) : c.Seen (fun z => f z + t) (A.shift (std t) (by trop)) := by
  refine ⟨h.pl.add (PL.const _),?_⟩
  rw [A.unitPt_shift,G.res_std,c.plane.render_shift h.pl]
  exact h.seen.shift t

lemma of_tiny (e : B.nd A ≺ 1) : c.Seen f B := ⟨h.pl,h.seen.of_tiny e⟩

lemma tiny (b : c.Seen f B) : A.nd B ≺ 1 := h.seen.tiny b.seen

lemma of_ae (hg : PL g) (e : f =ᵐ[c.law] g) : c.Seen g A := by
  refine ⟨hg,?_⟩
  have s : c.plane.render f = c.plane.render g := by
    rw [← Kit.D_zero, ← (c.plane.distance h.pl hg).val]
    apply integral_eq_zero_of_ae
    filter_upwards [e] with z hz
    simp [hz]
  exact s ▸ h.seen

include k
lemma le (le : f ≤ g) : A.nowe B 0 ≺ 1 :=
  (h.seen.le_owe k.seen).mp (c.plane.mono h.pl k.pl le)

lemma ntail (t : ℝ) :
    HasSt (A.ntail B (G.ofReal t)^2)
      (∫ z, (max (f z + t - g z) 0)^2 ∂c.law) := by
  have j := ((h.shift t).sup k).nd_sq k
  simp only [← max_sub_sub_right, sub_self] at j
  rw [HX.Obj.Flag.nd, HX.Obj.Flag.unitPt_sup, HX.Obj.Flag.unitPt_shift,G.res_std] at j
  exact j

end Seen
end Car

/-- Linear label. -/
def lin (v : Phase) : Label := fun z => v.1*z.1 + v.2*z.2

lemma pl_lin (v : Phase) : PL (lin v) := (PL.first.scale _).add (PL.second.scale _)

lemma render_lin {P : Type*} [Lattice P] [Zero P] [Kit P] (S : Plane P) (v : Phase) :
    S.render (lin v) = S.base v := by
  simpa only [add_zero,shift_zero] using! S.render_aff v.1 v.2 0

namespace Car
variable {X : C.Obj} (c : Car X)

lemma seen_lin (v : Phase) (A : X.Flag) :
    c.Seen (lin v) A ↔ (c.plane.base v).Seen A.unitPt := by
  rw [← render_lin]
  exact ⟨Seen.seen,fun h => ⟨pl_lin _,h⟩⟩

lemma seen_zero (A : X.Flag) :
    c.Seen 0 A ↔ (0:c.focus.Tang).Seen A.unitPt := by
  rw [← c.plane.render_zero]
  exact ⟨Seen.seen,fun h => ⟨PL.const _,h⟩⟩

end Car
