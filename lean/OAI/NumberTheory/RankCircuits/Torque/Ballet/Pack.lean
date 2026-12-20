/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.EllipticRank.Down.Lane

public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Flags
public import OAI.NumberTheory.RankCircuits.Torque.Prism.ParcelStripe
public import OAI.NumberTheory.RankCircuits.NSA.RAvg

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
  {V : C.Obj} {V' : HPrime → H.Obj} {a : w.Bundle V V'}
variable {d : Recipe} {q : Strip} {ε : ℝˢ}
variable {p : Play d q ε V} {z : G.R} {m K : ℝ}


open Arena

/-- An averaged statistic, through standard part (possibly infinite values,
in which case the **difference** must still be infinitesimal). -/
structure Across (x : G.R) (f : lane → G.R) : Prop where
  reg : Legal f
  mean : x =ₐ[2] ravg f

namespace Across

variable {x y : G.R} {f g : lane → G.R}

lemma mk' (l : Legal f) (h : x =ₐ[z] ravg f) : Across x f :=
  ⟨l, by trop⟩

lemma const (x : G.R) : Across x (fun _ => x) := ⟨by legal, by rw [ravg_const (I:=lane) x]; trop⟩

lemma add (a : Across x f) (b : Across y g) :
    Across (x+y) (fun i => f i + g i) := by
  have l := a.reg; have l' := b.reg
  exact ⟨by legal, by rw [ravg_add l l']; trop only [a.mean,b.mean]⟩

lemma sub (a : Across x f) (b : Across y g) :
    Across (x-y) (fun i => f i - g i) := by
  have l := a.reg; have l' := b.reg
  exact ⟨by legal, by rw [ravg_sub l l']; trop only [a.mean,b.mean]⟩

lemma mul (a : Across x f) (c : G.R) (b : c ≼ 1 := by trop) :
    Across (c*x) (fun i => c * f i) := by
  have l := a.reg
  exact ⟨by legal, by rw [ravg_mul _ l]; xtrop only [a.mean,b]⟩


lemma bound (a : Across x f) (h : ∀ i, f i ≤ₐ[2] y) : x ≤ₐ[2] y := by
  obtain ⟨i,m⟩ := a.reg.exists_max
  have l : ravg f ≤ ravg (fun _ : lane => f i) := ravg_mono (I:=lane) (h:=fun _ => f i) a.reg (by legal) m
  rw [ravg_const (I:=lane) (f i)] at l
  trop only [a.mean,l,h i]

lemma eq (a : Across x f) (h : ∀ i, f i =ₐ[2] y) : x =ₐ[2] y := by
  have l := a.bound (y:=y) (fun i => by trop only [h i])
  have m := ((const y).sub a).bound (y:=0) (fun i => by trop only [h i])
  trop only [l,m]

lemma tiny (a : Across x f) (h : ∀ i, f i ≺ 1) : x ≺ 1 := by
  trop only [a.eq (y:=0) (fun i => by trop only [h i])]

lemma cmp (a : Across x f) (b : Across y g) (h : ∀ i, f i =ₐ[2] g i) : x =ₐ[2] y :=
  (a.sub b).tiny h

end Across

/-- Parcel with a flag as packed witness; points rather than flags in lanes. -/
def Shows (p : Play d q ε V) (z : G.R) (X : V.Flag) (f : lane → V.unitView.Pt) :=
  Parcel z p.b X.unitPt f



lemma unit_shift (X : V.Flag) (r : ℝ) :
    (X.shift (std r)).unitPt = X.unitPt.shift (G.ofReal r) := by
  rw [X.unitPt_shift, Scale.res_std]

namespace Shows

variable {X Y : V.Flag} {f g : lane → V.unitView.Pt}
variable (x : Shows p z X f)
include x

lemma parcel : Parcel z p.b X.unitPt f := x

lemma bound : ∃ r, r ≼ₐ[z] 1 ∧ X.unitPt.box r := by
  obtain ⟨P,t,e,-⟩ := x
  rw [e]
  exact t.bound _

lemma tr : Across X.ntr (fun i => (f i).tr) := by
  have := x.parcel.reg
  exact Across.mk' (by legal) x.parcel.tr

lemma scale (r : ℝ) :
    Shows p z (X.scale (std r)) (fun i => G.ofReal r • f i) := by
  rw [Shows, unit_scale]
  exact x.parcel.smul (by trop)

lemma shift (r : ℝ) :
    Shows p z (X.shift (std r)) (fun i => (f i).shift (G.ofReal r)) := by
  rw [Shows, unit_shift]
  exact x.parcel.shift (by trop)

variable (y : Shows p z Y g)
include y

lemma add : Shows p z (X+Y) (fun i => f i + g i) := by
  rw [Shows, X.unitPt_add]; exact x.parcel.add y.parcel

lemma sup : Shows p z (X⊔Y) (fun i => f i ⊔ g i) := by
  rw [Shows, X.unitPt_sup]; exact x.parcel.sup y.parcel

lemma inf : Shows p z (X⊓Y) (fun i => f i ⊓ g i) := by
  rw [Shows, X.unitPt_inf]; exact x.parcel.inf y.parcel


lemma seg (r : ℝ) :
    Shows p z (X.seg Y (std r)) (fun i => (f i).seg (g i) (G.ofReal r)) := by
  rw [Shows, unit_seg]
  exact x.parcel.seg y.parcel _

lemma pair : Across (X.npair Y) (fun i => (f i).pair (g i)) := by
  have l := x.parcel.reg; have l' := y.parcel.reg
  exact Across.mk' (by legal) (x.parcel.pair y.parcel)

lemma sq : Across (X.nd Y ^ 2) (fun i => ((f i).d (g i)) ^ 2) := by
  have l := x.parcel.reg; have l' := y.parcel.reg
  exact Across.mk' (by legal) (x.parcel.d_sq y.parcel)

lemma tail_sq (u : G.R) (hu : u ≼ₐ[z] 1) :
    Across (X.ntail Y u ^ 2) (fun i => ((f i).tail (g i) u) ^ 2) := by
  have l := x.parcel.reg; have l' := y.parcel.reg
  exact Across.mk' (by legal) (x.parcel.tail_sq y.parcel hu)

lemma span {r : ℝ} (h : ∀ i, Capped ((f i).d (g i)) r) : Span X Y r := by
  have nonneg : 0 ≤ G.ofReal r := by
    xrtrop +cash only [h (Classical.ofNonempty : lane)]
  have s := (x.sq y).bound (y:=G.ofReal r ^ 2) fun i => by xtrop only [h i]
  xtrop only [nonneg,s]

lemma same (h : ∀ i, f i = g i) : Span X Y 0 :=
  x.span y fun i => by rw [h, Pt.d_self]; exact .zero


lemma uitail (h : ∀ i, (f i).UITail (g i)) : X.unitPt.UITail Y.unitPt := by
  intro u un ui
  by_cases hu : u ≼ₐ[z] 1
  · have s := (x.tail_sq y (-u) (by trop)).tiny fun i => by trop only [h i un ui]
    trop only [s]
  · obtain ⟨a,ba,-,xa⟩ := x.bound
    obtain ⟨b,bb,yb,-⟩ := y.bound
    rw [(Pt.tail_eq_zero ..).mpr ((Pt.shift_mono xa le_rfl).trans (le_trans _ yb))]
    · trop
    · have hb : a + (-u) ≤ -b := by trop only [un,hu,ba,bb]
      flat X.unitPt; cash only [hb]

lemma ui (h : ∀ i, (f i).UI (g i)) : X.unitPt.UI Y.unitPt :=
  ⟨x.uitail y fun i => (h i).pos, y.uitail x fun i => (h i).neg⟩

end Shows
