module

public import OAI.NumberTheory.Langlands.Low.Door.Basic
public import OAI.NumberTheory.Langlands.Low.Dock

/-! # Door of candle -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Low.Flame

open CategoryTheory.Langlands

open scoped Ac

variable [Wires.ExtensionKit.{0,0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]
  {B : Cloud} [B.Central] {F : TFun B.N (FB C)} (L : Candle B F)

def door : Door B F where
  Pair hd _ u p := L.cut hd u = p
  free_iff hd _ a := (L.link hd).free_iff a
  size := by rintro _ hd _ u _ rfl; exact L.len_cut hd u
  top hd _ := (L.link hd).e.app_top
  bot hd _ := (L.link hd).e.app_bot
  sup := by rintro _ hd _ _ _ _ _ rfl rfl; exact L.cut_sup hd ..
  inf := by rintro _ hd _ _ _ _ _ rfl rfl; exact (L.link hd).e.app_inf ..
  push := by rintro _ hd _ _ _ _ f rfl; exact L.cut_push hd f _
  pull := by rintro _ hd _ _ _ _ f rfl; exact (L.link hd).e.app_pre f _
  cyl := by rintro _ hd _ _ _ Y rfl; exact L.cut_wr hd _ Y
  down_push := by rintro _ _ _ _ _ hc le rfl; exact L.down_push hc le _
  down_pull := by rintro _ _ hc _ _ _ le rfl; exact L.down_pull hc le _
  tau_graph hd s X := by
    rw [← L.map_tau hd]
    exact (L.link hd).e.graph ..
  product := by
    rintro _ hd _ _ _ f _ _ _ _ h rfl rfl
    exact (L.product hd f _ _ h.symm).symm


variable {d : ℝ} (hd : 0 < d) {X : B.N}

lemma door_pair (u : Sb (win d (F X))) : L.door.Pair hd u (L.cut hd u) := rfl

lemma door_on (u : Sb (win d (F X))) : L.door.On hd u :=
  (L.door_pair hd u).on

lemma door_cut (u : Sb (win d (F X))) : L.door.cut hd u = L.cut hd u :=
  (L.door_pair hd u).cut

lemma door_replica (p : Sb (B.W.eval d X)) {m n}
    (h : Disjoint (B.S.act m ⊤) (B.S.act n ⊤)) :
    ∃ u, dist p (L.door.cut hd u) ≤ dist (B.R.moveSb m p) (B.R.moveSb n p) := by
  simp only [L.door_cut]
  exact (L.link hd).replica p h

end OAI.NumberTheory.Langlands.Low.Flame
