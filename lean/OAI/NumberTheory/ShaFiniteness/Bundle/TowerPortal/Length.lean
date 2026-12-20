module

public import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Join
public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Basic
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Idx
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Profile

/-! Lengths and joins under a tower portal. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}
namespace StagePortal.Swing.TLink

variable {X Y Z : TowerFam M} {x y z : Tower N}
variable {l : S.TLink X x} {m : S.TLink Y y} {n : S.TLink Z z}
variable {L K : X.Lats} {L' K' : x.Lat} {A B : Y.Lats} {A' B' : y.Lat}
variable {f g : X.Arrow Y} {f' g' : x ⟶ₜ y}

theorem Join.reads_gap (h : l.Join L L') (k : l.Join K K') :
    s.Reads (fun i => (M i).unit * gap (L i) (K i)) (N.unit * gap L' K') := by
  simpa only [TowerFam.Lats.window, Lat.vol_window] using (l.window h k).reads_vol

theorem Join.reads_idx (h : l.Join L L') (k : l.Join K K') :
    s.Reads (fun i => (M i).unit * (L i).idx (K i)) (N.unit * L'.idx K') := by
  have e {H : Stage} {M : H.Motion} {T : Tower M} (L K : T.Lat) :
      L.idx K = gap L K - gap K L := by
    rw [Lat.idx_eq, gap, gap, inf_comm K L, sub_sub_sub_cancel_right]
  simp_rw [e, mul_sub]
  exact (h.reads_gap k).sub (k.reads_gap h)

theorem Join.reads_sub_cut (h : l.Join L L') (k : l.Join K K') (U : X.Subs) :
    s.Reads (fun i => len ((U i).cut (L i) (K i))) (len ((l.sub U).cut L' K')) := by
  rw [← l.window_cut_sub h k]
  exact (l.window h k).reads_len _

theorem Join.reads_sub_idx (h : l.Join L L') (k : l.Join K K') (U : X.Subs) :
    s.Reads (fun i => (M i).unit * (U i).idx (L i) (K i)) (N.unit * (l.sub U).idx L' K') := by
  simp_rw [Tower.Sub.idx, mul_div_cancel₀ _ (M _).pos.ne', mul_div_cancel₀ _ N.pos.ne']
  exact (h.reads_sub_cut k U).sub (k.reads_sub_cut h U)

theorem reads_sub_rank (l : S.TLink X x) (U : X.Subs) :
    s.Reads (fun i => (M i).unit * (U i).rank) (N.unit * (l.sub U).rank) := by
  simpa only [Tower.Sub.idx_down, mul_one] using l.join_root.reads_sub_idx (l.join_root.down 1) U

private theorem le_of_sub_cut_le (_h : l.Join L L') {U V : x.Sub} (k : ∀ a b,
    U.cut (L'.down a) (L'.down b) ≤ V.cut (L'.down a) (L'.down b)) : U ≤ V :=
  Rigid.le_of_cuts (U := U.rigid) (V := V.rigid) _ k

@[simp] theorem sub_bot (l : S.TLink X x) : l.sub (fun _ => ⊥) = ⊥ := by
  apply le_bot_iff.mp
  apply le_of_sub_cut_le l.join_root
  intro a b
  rw [← l.window_cut_sub (l.join_root.down _) (l.join_root.down _)]
  simp

@[simp] theorem sub_top (l : S.TLink X x) : l.sub (fun _ => ⊤) = ⊤ := by
  apply top_le_iff.mp
  apply le_of_sub_cut_le l.join_root
  intro a b
  rw [← l.window_cut_sub (l.join_root.down _) (l.join_root.down _)]
  simp

theorem reads_rank (l : S.TLink X x) :
    s.Reads (fun i => (M i).unit * (X i).rank) (N.unit * x.rank) := by
  simpa using l.reads_sub_rank (fun _ => ⊤)

theorem fits (l : S.TLink X x) : s.FitsTower X := l.reads_rank.bound

variable [D.Strict]

theorem sub_mono (l : S.TLink X x) {U V : X.Subs}
    (h : ∀ᶠ i in s.filter, U i ≤ V i) : l.sub U ≤ l.sub V := by
  apply le_of_sub_cut_le l.join_root
  intro a b
  rw [← l.window_cut_sub (l.join_root.down _) (l.join_root.down _),
    ← l.window_cut_sub (l.join_root.down _) (l.join_root.down _)]
  exact Link.cut_mono' _ (h.mono fun _ e => Tower.Sub.cut_mono e _ _)

theorem sub_congr (l : S.TLink X x) {U V : X.Subs}
    (e : ∀ᶠ i in s.filter, U i = V i) : l.sub U = l.sub V :=
  (l.sub_mono (e.mono fun _ => Eq.le)).antisymm (l.sub_mono (e.mono fun _ => Eq.ge))

theorem Join.le_iff (h : l.Join L L') (k : l.Join K K') :
    L' ≤ K' ↔ s.Reads (fun i => (M i).unit * gap (L i) (K i)) 0 := by
  rw [← gap_eq_zero]
  constructor
  · intro e; simpa only [e, mul_zero] using h.reads_gap k
  · intro e
    exact (mul_eq_zero.mp ((h.reads_gap k).unique e)).resolve_left N.pos.ne'

theorem Join.inf (h : l.Join L L') (k : l.Join K K') :
    l.Join (fun i => L i ⊓ K i) (L' ⊓ K') := by
  let R := l.lat (fun i => L i ⊓ K i)
  have hr := (h.bound.inf k.bound).join
  suffices R = L' ⊓ K' by rwa [← this]
  have le : R ≤ L' ⊓ K' := le_inf
    (hr.le h (Eventually.of_forall fun _ => inf_le_left))
    (hr.le k (Eventually.of_forall fun _ => inf_le_right))
  have e : gap L' K' = L'.idx R :=
    mul_left_cancel₀ N.pos.ne' (((h.reads_gap k).congr fun i =>
      congrArg (_ * ·) (Lat.idx_eq (L i) (L i ⊓ K i)).symm).unique (h.reads_idx hr))
  rw [Lat.idx_eq, gap] at e
  by_contra n
  exact (strictMono_len (le.lt_of_ne n)).ne (sub_right_injective e.symm)

theorem Join.sup (h : l.Join L L') (k : l.Join K K') :
    l.Join (fun i => L i ⊔ K i) (L' ⊔ K') := by
  let R := l.lat (fun i => L i ⊔ K i)
  have hr := (h.bound.sup k.bound).join
  suffices L' ⊔ K' = R by rwa [this]
  have le : L' ⊔ K' ≤ R := sup_le
    (h.le hr (Eventually.of_forall fun _ => le_sup_left))
    (k.le hr (Eventually.of_forall fun _ => le_sup_right))
  have aux {H : Stage} {M : H.Motion} {T : Tower M} (L K : T.Lat) :
      gap L K = (L ⊔ K).idx K := by
    rw [Lat.idx_eq, gap]; linarith [len_val L K]
  have e : gap L' K' = R.idx K' :=
    mul_left_cancel₀ N.pos.ne' (((h.reads_gap k).congr fun i =>
      congrArg (_ * ·) (aux (L i) (K i))).unique (hr.reads_idx k))
  rw [aux, Lat.idx_eq, Lat.idx_eq] at e
  by_contra n
  exact (strictMono_len (le.lt_of_ne n)).ne (sub_left_injective e)

end StagePortal.Swing.TLink
end OAI.NumberTheory.ShaFiniteness
