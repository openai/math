/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Relay.Coupon

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace HX.Obj.Flag

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
variable (u : V.Aut)

lemma dim_graph_inf (A B : V.Sub) :
    (A.prod B ⊓ u.graph).dim = (u.image A ⊓ B).dim := by
  have h : A.prod B ⊓ u.graph = u.graphOver (A ⊓ u.preimage B) := by
    ext v
    simp
    intro e _; rw [e]
  rw [h,Hom.dim_graphOver,← u.dim_image,Hom.image_inf_preimage]

lemma pair_graph (X Y : V.Flag) :
    (X.prod Y).pair u.graph.flag = (u.move X ⊓ Y).tr := by
  rw [pair_comm,Sub.indicator_pair,moment]
  layer t

  rw [cut_prod, inf_comm, dim_graph_inf, cut_inf,Iso.cut_move,cut_zero,cut_zero]
  split <;> simp [Hom.dim_graph]

variable (v : V.unitView.mass = 1) (X Y : V.Flag)
include v

lemma npair_graph :
    (X.prod Y).npair u.graph.flag = ((u.move X).unitPt ⊓ Y.unitPt).tr / 2 := by
  rw [npair_eq,pair_graph,← unitPt_inf,← ntr_def,ntr_eq,volume_pair v]
  ring

lemma gap_graph :
    (u.move X).unitPt.gap Y.unitPt 1 = 2 * (
      (((X.shift 1).prod Y).npair u.graph.flag - (X.prod Y).npair u.graph.flag) +
      ((X.prod (Y.shift 1)).npair u.graph.flag - (X.prod Y).npair u.graph.flag)) := by
  simp only [npair_graph u v, Iso.move_shift,unitPt_shift,Scale.res_one,Arena.Pt.gap,Arena.Pt.oweCut]
  flat (u.move X).unitPt Y.unitPt
  cash

end HX.Obj.Flag

namespace Ink.Fly

open scoped HX.Sizes

variable [PlaceAPI]
variable {z : Archive} {s : Slot}
variable [Keeps z]
variable {m : ℕˢ} {D : Rotor z.Spect m} (f : Fly z s D) {T : Torch z}
variable {X A B : (z.main.X s).Flag} {reel : HPrime → Shift z.Spect}

include f

lemma push (i)
    (per : ∀ p, Shot z s p → D.Periodic p (reel p))
    (x : Cargo T s D (first _ (!i)) reel X)
    (a : Blur (A.prod B) (f.wire.send D.plug X)) :
    let H := (D.hook T s).graph.flag
    (if i then A.prod (B.shift 1) else (A.shift 1).prod B).npair H - (A.prod B).npair H ≺ 1 := by
  let K := ((z.helm s).band D.plug i).flag
  have y : Cargo T s D (first _ (!i)) reel (X+K) := by
    have c := D.plug.wink_print (G:=z.main.G) (by trop) i (r:=1) (by trop)
    dsimp [K]
    rw [(f.wire.band_striped D.plug i).eq (f.wire.stripe c)]
    exact x.stripe f.ready c (D.plug.wink_bound i 1) (by trop) (D.wink_order i zero_le_one)
  have d : (X+K).nd X ≼ 1 := by
    have w : K.box 1 := (Sub.flag_within _).mono (by norm_num) le_rfl
    rw [Flag.nd_def,Flag.unitPt_add]

    have l : (X.unitPt + K.unitPt).d X.unitPt ^ 2 = K.unitPt.norm ^ 2 := by
      flat X.unitPt K.unitPt; cash
    rtrop only [l,(w.unitPt z.main.G.mod_one).norm_sq,f.ready.mass z]
  have b : Blur (if i then A.prod (B.shift 1) else (A.shift 1).prod B)
      (f.wire.send D.plug (X+K)) := by
    rw [f.wire.send_add]
    have l := a.add (Blur.refl (f.wire.send D.plug K))
    dsimp [K] at l ⊢
    rw [f.wire.send_band] at l ⊢
    cases i <;> simpa [Flag.add_prod] using l
  have q := f.quota _ per y x d b a
  dsimp only at q ⊢
  rw [f.wire.send_band] at q
  have zero (F : (z.main.X s).Flag) : F.npair 0 = 0 := by simp [Flag.npair_def]
  cases i <;> simp [Flag.npair_prod (f.ready.mass z),zero] at q ⊢ <;> trop only [q]

lemma hit (per : ∀ p, Shot z s p → D.Periodic p (reel p))
    (x : ∀ i, Cargo T s D (first _ i) reel X)
    (a : Blur (A.prod B) (f.wire.send D.plug X)) :
    ((D.hook T s).move A).unitPt.gap B.unitPt 1 ≺ 1 := by
  have l := f.push false per (x _) a
  have r := f.push true per (x _) a
  simp only [Bool.false_eq_true,↓reduceIte] at l r
  rw [Flag.gap_graph _ (f.ready.mass z)]
  trop only [l,r]
