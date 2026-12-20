/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Relay.Hit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Pas

variable {S : NSA.Obj.{0}}

lemma Bit.take_eq (p : Bit S) (i) {A : NSA.Obj.{0}} (f : S ⟶ᵢ A) :
    p.take i f = atPort p f (std i) := by standardize; rfl

abbrev pageBool := fixed Bool

@[internal] private def unitLeg (i j : Bool) : zMat pageBool :=
  ★(Matrix.single i j 1)

private lemma unitLeg_l (i j) :
    Fits (unitLeg i j) (iid pageBool) (iconst _ (std j)) := by
  standardize
  intro a b h
  simp [Matrix.single] at h
  exact h.2.symm

private lemma unitLeg_r (i j) :
    Fits (unitLeg i j) (iconst _ (std i)) (iid pageBool) := by
  standardize
  intro a b h
  simp [Matrix.single] at h
  exact h.1

private lemma unitLeg_height (i j) : zHt (unitLeg i j) = 0 := by
  standardize
  apply le_antisymm _ (zHeight_nonneg _)
  rw [zHeight_le]
  cases i <;> cases j <;> simp [Matrix.single]

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {p : Bit S}
variable {b : Board S V} {ok} [HIdx S]

omit [HIdx S] in
private lemma unitLeg_eq (p : Bit S) (b : Board S V) (i j) :
    b.leg p i j = (b.focus p).seat (unitLeg i j) := by
  unfold Board.leg Board.focus
  congr 1

  standardize; rfl

namespace Board.Covers

open scoped HX.Sizes
variable {X : V.Flag} {Y : pageBool → V.Flag}
variable (h : b.Covers ok)
include h

private lemma relay_sm {z : G.R} {p : Bit S} (A B : Bool → V.Flag)
    (m : V.unitView.mass = 1)
    (f : ∀ i j, (A i).unitPt.leak (b.leg p i j) (B j).unitPt ≺ₐ[z] 1) :
    (h.relay p • (A false).prod (A true)).over ((B false).prod (B true)) /
      (V ×ₕ V).volumeUnit ≺ₐ[z] 1 := by
  obtain ⟨⟨i,j⟩, _, t⟩ := Finset.exists_max_image Finset.univ
    (fun x : Bool × Bool => (A x.1).leak (b.leg p x.1 x.2) (B x.2))
    Finset.univ_nonempty
  have e := h.relay_over p A B (fun k l => t (k,l) (Finset.mem_univ _))
  have g := f i j
  rw [unit_leak] at g
  rw [volume_pair m]
  xrtrop only [e,g,V.volumeUnit_pos, (h.relay p • (A false).prod (A true)).over_nonneg
    ((B false).prod (B true))]

lemma send_parcel {z}
    (m : V.unitView.mass = 1)
    (c : Parcel z (b.focus p) X.unitPt (fun i => (Y i).unitPt)) :
    (h.send p X).nd₁ ((Y (std false)).prod (Y (std true))) ≺ₐ[z] 1 := by
  obtain ⟨P,w,x,y⟩ := c
  have Yeq (i) : (Y i).unitPt = P (iconst _ i) := congrFun y i
  rw [Flag.nd₁_eq,Flag.d₁,add_div]
  have add {a c : G.R} (f : a ≺ₐ[z] 1) (g : c ≺ₐ[z] 1) : a+c ≺ₐ[z] 1 := by xtrop
  apply add
  · apply h.relay_sm (fun _ => X) (fun i => Y (std i)) m
    intro i j
    rw [x,Yeq,unitLeg_eq]
    exact w.follows (unitLeg_height ..) (unitLeg_l _ _)
  · rw [← (h.relay p).over_move]
    change (h.relay p • ((Y (std false)).prod (Y (std true)))).over (h.relay p • _) / _ ≺ₐ[z] _
    rw [h.return_send]
    apply h.relay_sm (fun i => Y (std i)) (fun _ => X) m
    intro i j
    rw [x,Yeq,unitLeg_eq]
    exact w.follows (unitLeg_height ..) (unitLeg_r _ _)

lemma send_ramp (c : Ramp (b.focus p) X Y)
    (l : Loft X) (r : ∀ i, Loft (Y i)) :
    Mist (G.res (Q 1000000)) ((Y (std false)).prod (Y (std true))) (h.send p X) := by
  have m := V.mass_volView le_rfl l.eq
  have e : (V ×ₕ V).volumeUnit = (V ×ₕ V).dim := by
    rw [volume_pair m,l.eq,dim_prod,two_mul]
  apply Mist.symm
  apply Mist.of_d₁ (by trop) (by trop [l.le])
    ⟨l.le,e,h.send_box _ l.box⟩ ⟨l.le,e,(r _).box.prod (r _).box⟩
  exact h.send_parcel m c

lemma send_blur (c : Ramp (b.focus p) X Y)
    (l : Loft X) (r : ∀ i, Loft (Y i)) :
    Ink.Blur ((Y (std false)).prod (Y (std true))) (h.send p X) := by
  xrtrop only [h.send_ramp c l r]
