/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Assembly.Grab
public import OAI.NumberTheory.RankCircuits.Pas.Linen
public import OAI.NumberTheory.RankCircuits.Pas.Pack.Flash

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth ScaleSeq HX HX.Obj Arena
set_option synthInstance.maxSize 4096

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
variable {S A : NSA.Obj.{0}} [HIdx S]


namespace Parcel
variable [Nonempty S] [Testable S] {W : C.View g} {z : g.R} {b : Board S W.carrier}
variable {p q : W.Pt} {s t : S → W.Pt}

lemma gap_cut (h : Parcel z b p s) (k : Parcel z b q t) {a : g.R} (ha : a ≼ₐ[z] 1) :
    p.gap q a =ₐ[z] rexpect (HDist.unif S) (fun i => (s i).gap (t i) a) := by
  unfold Pt.gap Pt.oweCut
  have ls : Legal s := h.reg; have lt : Legal t := k.reg
  rw [rexpect,reval_add (G:=g) (HDist.measure (HDist.unif S)),
    reval_sub (G:=g) (HDist.measure (HDist.unif S)),
    reval_sub (G:=g) (HDist.measure (HDist.unif S)),← rexpect,← rexpect,← rexpect,← rexpect]
  · have an : -max a 0 ≼ₐ[z] 1 := by trop only [ha]
    have az : (0 : g.R) ≼ₐ[z] 1 := by trop
    trop only [h.owe k az, h.owe k an, k.owe h az, k.owe h an]
  all_goals legal

end Parcel


omit [HIdx S] in
lemma tiny_expect [Testable S] {z : g.R} {f : S → g.R} (P : HDist S) (l : Legal f)
    (h : ∀ i, f i ≺ₐ[z] 1) :
    rexpect P f ≺ₐ[z] 1 := by
  by_contra k
  let a := |rexpect P f| / 2
  have u : rexpect P f ≤ a := by
    rw [← rexpect_const P a]
    exact reval_mono (G:=g) (I:=S) (g:=fun _ => a) (HDist.measure P) l (by legal)
      fun i => by unfold a; trop only [k,h i]
  have d : -a ≤ rexpect P f := by
    rw [← rexpect_const P (-a)]
    exact reval_mono (G:=g) (I:=S) (f:=fun _ => -a) (g:=f) (HDist.measure P) (by legal) l
      fun i => by unfold a; trop only [k,h i]
  have : rexpect P f = 0 := by unfold a at *; cash only [u,d]
  trop only [k,this]


variable {z w : G.R} {b : Board S V} {X Y Z : V.Flag}

/-- gap(1) negligible through z. -/
@[trop_unfold] def Fog (z : G.R) (X Y : V.Flag) :=
  X.unitPt.gap Y.unitPt 1 ≺ₐ[z] 1

lemma Mist.fog (h : Mist z X Y) : Fog z X Y := by
  trop only [h,X.unitPt.gap_le_d₁ Y.unitPt 1,X.unitPt.d₁_le_d Y.unitPt,V.mass_unitView_le,
    Scale.R.sqrt_props V.unitView.mass]

namespace Fog

lemma refl (X : V.Flag) : Fog z X X := (Mist.refl _).fog

lemma symm (h : Fog z X Y) : Fog z Y X := by unfold Fog; rw [Pt.gap_comm]; exact h

lemma trans (h : Fog z X Y) (k : Fog z Y Z) : Fog z X Z := by
  trop only [h,k,X.unitPt.gap_triangle Y.unitPt Z.unitPt 1]

instance : Trans (Fog z) (Fog z) (Fog z (V := V)) := ⟨trans⟩

lemma smul (a : V.Aut) (h : Fog z X Y) : Fog z (a • X) (a • Y) := by
  unfold Fog; rw [unit_smul,unit_smul]
  unfold Pt.gap Pt.oweCut
  simp only [(V.unitView.act a).owe]
  exact h

lemma mono (h : Fog z X Y) (k : w ≼ₐ[z] 1) : Fog w X Y := by trop only [h,k]

end Fog


local notation "πr" => G.res (Q 1000000)

/-- Packed unit points (Linen precision). -/
def Ramp (b : Board S V) (X : V.Flag) (u : S → V.Flag) :=
  Parcel πr b X.unitPt (fun i => (u i).unitPt)

lemma Linen.ramp (h : Linen b X) : Ramp b X (fun _ => X) :=
  h.wrapped.parcel

lemma Linen.ramp_port [Nonempty S] [HIdx A] (h : Linen b X) (p : HP S A) :
    Ramp (b.focus p) X (fun _ => X) :=
  (h.wrapped.focus p).parcel

namespace Ramp
variable {u v : S → V.Flag} (h : Ramp b X u)
include h

lemma parcel : Parcel πr b X.unitPt (fun i => (u i).unitPt) := h

lemma smul {a f} (r : Route b a f) : Ramp b (a • X) (fun i => f i • u i) := by
  simp only [Ramp,unit_smul]
  exact h.parcel.act r

lemma reg : Legal (fun i => (u i).unitPt) := h.parcel.reg

variable [Nonempty S] [Testable S] (k : Ramp b Y v)
include k

lemma mist (hz : z ≼ₐ[πr] 1) (p : ∀ i, Mist z (u i) (v i)) :
    Mist z X Y := by
  have t := tiny_expect (z:=z) (HDist.unif S) (f:=fun i => (u i).unitPt.d (v i).unitPt ^ 2)
  have lu := h.reg; have lv := k.reg
  trop only [hz,h.parcel.d_sq k.parcel,t (by legal) (fun i => by trop only [p i])]


lemma fog (hz : z ≼ₐ[πr] 1) (p : ∀ i, Fog z (u i) (v i)) :
    Fog z X Y := by
  have t := tiny_expect (z:=z) (HDist.unif S) (f:=fun i => (u i).unitPt.gap (v i).unitPt 1)
  have lu := h.reg; have lv := k.reg
  trop only [hz,h.parcel.gap_cut k.parcel (a:=1) (by trop),t (by legal) p]

end Ramp
