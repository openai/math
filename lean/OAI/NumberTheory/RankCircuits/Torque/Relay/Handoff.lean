/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Relay.Paid
public import OAI.NumberTheory.RankCircuits.Torque.Relay.Hit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Ink

open scoped HX.Sizes

lemma Blur.err {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {X Y : V.Flag} (b : Blur X Y) :
    X.d₁ Y / V.volumeUnit ≺ 1 := by
  rw [← Flag.nd₁_eq]
  xrtrop +zetaDelta only [b, X.unitPt.d₁_le_d Y.unitPt,V.mass_unitView_le]

section

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
variable (v : V.unitView.mass = 1) (u : V.Aut) {Z : (V ×ₕ V).Flag}
variable (b : Blur Z u.graph.flag)
variable (X Y : V.Flag) {k : G.R} (p : 1 ≤ k) (m : k ≼ 1)
include v b p m

lemma miss :
    (Y.unitPt.grab (u.move X).unitPt k).d₁
      (Exchange.snd X Y Z k k.mod).unitPt ≺ 1 := by
  have e : (Exchange.snd X Y u.graph.flag k k.mod).unitPt =
      Y.unitPt.grab (u.move X).unitPt k := by
    rw [Exchange.snd_eq X Y u (by xrtrop), Flag.unitPt_sup,Flag.unitPt_inf,
      Flag.unitPt_shift,Flag.unitPt_shift, Scale.res_neg,Scale.res_val]
    rfl
  rw [← e,Arena.Pt.d₁_comm,← Flag.nd₁_def,Flag.nd₁_eq]
  have l := Exchange.distance X Y (X':=X) (Y':=Y) (Z:=Z) (Z':=u.graph.flag)
    (mk:=k.mod) (by xrtrop)
  rw [Flag.d₁_self,Flag.d₁_self,zero_add,zero_add,Scale.res_val] at l
  have r := b.err
  rw [volume_pair v] at r
  xrtrop only [l,r,m,p,V.volumeUnit_pos,
    (Exchange.snd X Y Z k k.mod).d₁_nonneg (Exchange.snd X Y u.graph.flag k k.mod),
    (Exchange.fst X Y Z k k.mod).d₁_nonneg (Exchange.fst X Y u.graph.flag k k.mod)]

lemma toss {T} (f : Fog 2 T (u.move X)) :
    k * T.nd₁ (Exchange.snd X Y Z k k.mod) ≤ₐ[2] (Y.nd T)^2 := by
  let H := Y.unitPt.grab T.unitPt k
  let J := Y.unitPt.grab (u.move X).unitPt k
  let E := (Exchange.snd X Y Z k k.mod).unitPt
  have mH : H.d₁ E ≺ 1 := by
    unfold H E
    have w := T.unitPt.gap_mul (u.move X).unitPt 1 (b:=2*k) (by trop)
    rw [mul_one] at w
    xrtrop +zetaDelta only [w,p,m,f,miss v u b X Y p m,
      T.unitPt.d₁_grab_gap (u.move X).unitPt Y.unitPt k (by trop),
      H.d₁_triangle J E]
  xrtrop +zetaDelta only [mH,p,m,Y.unitPt.miss₁_grab T.unitPt k (by trop),H.d₁_comm T.unitPt,
    T.unitPt.d₁_triangle H E]

end

variable [PlaceAPI]
variable {z : Archive} {s : Slot}

lemma Toll.catchUp (v : (z.main.X s).unitView.mass = 1)
    {Z} (t : Toll z s Z) {u : (z.main.X s).Aut} (b : Blur Z u.graph.flag)
    {X Y T} (x : Floats z s X) (y : Floats z s Y)
    (j : Still z s T) (f : Fog 2 T (u.move X)) (d : Y.nd T ≼ 1) :
    Floats z s T := by
  apply Floats.of_approx j
  intro e ep h
  let k := 1 + ((Y.nd T)^2 + 1)/e
  have p : 1 ≤ k := by unfold k; xrtrop
  have m : k ≼ 1 := by unfold k; xrtrop
  refine ⟨_, x.exchange y t (k:=k) (by xrtrop) (by xrtrop), ?_⟩
  have g : k*e = e + (Y.nd T)^2 + 1 := by dsimp [k]; field_simp; ring
  xrtrop only [toss v u b X Y p m f,g,ep,p]

lemma Fly.handoff [Keeps z] {m} {D : Rotor z.Spect m} (g : Fly z s D) (T : Torch z)
    {X Y H} (x : Floats z s X) (y : Floats z s Y)
    (j : Still z s H) (f : Fog 2 H ((D.hook T s).move X)) (d : Y.nd H ≼ 1) :
    Floats z s H :=
  (g.toll T).catchUp (g.ready.mass z) (g.flies T) x y j f d
