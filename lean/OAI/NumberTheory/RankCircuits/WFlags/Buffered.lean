/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Flags.Extract
public import OAI.NumberTheory.RankCircuits.Flags.Supermodular

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC}
namespace HX.Obj.Flag

variable {V : C.Obj} {s : Grain G}

def bulge (F : V.Flag) (d x : ℝˢ) :=
  (F.cut (x-d)).dim - (F.cut x).dim

@[legal] lemma legal_bulge : Legal (@bulge G _ C) := by unfold bulge; legal

lemma bulge_nonneg (F : V.Flag) {d} (hd : 0 ≤ d) (x) : 0 ≤ F.bulge d x :=
  sub_nonneg.mpr (Sub.dim_mono (F.antitone (sub_le_self x hd)))

def stress (F : V.Flag) (f : V.Sub → G.R) (d : ℝˢ) (w : G.R) (x : ℝˢ) :=
  w * F.bulge d x - f (F.cut x)

@[legal] lemma legal_stress : Legal (@stress G _ C) := by unfold stress; legal

/-- A pick maximizing fee minus weighted cut congestion at scale d.
Even very large weight (for narrower d) can cost little in the integrated fee.
Immediate existence (legal families) by `Grain.choose_pick`. -/
structure Buffered (F : V.Flag) (f : V.Sub → G.R) (d : ℝˢ) (w : G.R) (p : s.Pick) : Prop where
  box : F.Within s.lo s.hi
  legal : Legal f
  nonneg : 0 ≤ d
  md : G.Mod d
  w_nonneg : 0 ≤ w
  opt : p.Minimizes (F.stress f d w)

variable {F : V.Flag} {f : V.Sub → G.R} {d : ℝˢ} {w : G.R} {p : s.Pick}

lemma Within.exists_buffered (h : F.Within s.lo s.hi)
    (f : V.Sub → G.R) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (md : G.Mod d := by score_mod) (l : Legal f := by legal) :
    ∃ p : s.Pick, F.Buffered f d w p := by
  obtain ⟨r,g⟩ := F.grain
  obtain ⟨u,n⟩ := (F.shift d md).grain
  have g' := (g.mono (show _ ⊆ r ∪ u from Grain.subset_union_left)).mono
    (show _ ⊆ s ∪ (r ∪ u) from Grain.subset_union_right)
  have n' := (n.mono (show _ ⊆ r ∪ u from Grain.subset_union_right)).mono
    (show _ ⊆ s ∪ (r ∪ u) from Grain.subset_union_right)
  obtain ⟨p,hp⟩ := s.exists_pick (F.stress f d w) (s ∪ (r ∪ u)) Grain.subset_union_left
    (fun x _ hx => by
      have v := n'.ceil hx
      rw [cut_shift,cut_shift] at v
      unfold stress bulge
      rw [g'.ceil hx,v])
  exact ⟨p,h,l,hd,md,hw,hp⟩

namespace Buffered

variable (h : F.Buffered f d w p)
include h

lemma earns (P : Piece G) (k : ∀ x, P x ≤ w * F.bulge d (p.snap x)) :
    F.lift f - (F.round p).lift f + P.integral ≤ w * (G.res d * V.dim) := by
  have l : Legal f := h.legal
  have eq : (F.shift d h.md).tr - F.tr = G.res d * V.dim := by
    rw [tr_shift]; ring
  rw [←eq]
  layer x
  rw [h.box.cut_round,cut_shift]
  have a := h.opt.snap x
  have b := k x
  unfold stress at a
  unfold bulge at *
  linarith

lemma lift :
    F.lift f - (F.round p).lift f ≤ w * (G.res d * V.dim) := by
  have := h.earns 0 fun _ => mul_nonneg h.w_nonneg (F.bulge_nonneg h.nonneg _)
  rwa [Piece.integral_zero,add_zero] at this

lemma sample (i : s.cell) :
    s.mass i * (w * F.bulge d (p.sample i)) ≤
      (F.round p).lift f - F.lift f + w * (G.res d * V.dim) := by
  have e := h.earns (Piece.pulse _ _ (s.left_mod i) (s.right_mod i)
    (w * F.bulge d (p.sample i))) (by
      intro x; rw [Piece.pulse_val]
      split
      · next a => rw [p.snap_cell (show s.Has i x from a)]
      · exact mul_nonneg h.w_nonneg (F.bulge_nonneg h.nonneg _))
  rw [Piece.integral_pulse, ←Grain.mass, max_eq_left (s.mass_nonneg i)] at e
  linarith

end Buffered

lemma cut_leak_bulge {U : C.Obj} (E : U.Flag) (g : U ⟶ₕ V)
    (F : V.Flag) (hd : 0 ≤ d) (x)
    (md : G.Mod d := by score_mod) (mx : G.Mod x := by score_mod) :
    G.res d * ((g.image (E.cut x)).leak (F.cut x) - F.bulge d x) ≤ E.leak g F := by
  have e := E.cut_le_leak g F (x-d) x
  rw [Scale.res_sub mx md,sub_sub_cancel, max_eq_left (by rtrop)] at e
  have l : (F.cut (x-d)).leak (F.cut x) = F.bulge d x := by
    rw [Sub.leak,inf_of_le_right (F.antitone (sub_le_self x hd))]
    rfl
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr ?_) (by rtrop)) e
  rw [←l]; exact Sub.leak_triangle _ _ _

lemma Buffered.round_leak (h : F.Buffered f d w p) (g : V ⟶ₕ V)
    (i : s.cell) (pos : 0 < G.res d) :
    (g.image ((F.round p).cut (s.right i))).leak ((F.round p).cut (s.right i)) ≤
      F.leak g F / G.res d + F.bulge d (p.sample i) := by
  rw [round_cut_right,←sub_le_iff_le_add,le_div_iff₀' pos]
  exact F.cut_leak_bulge g F h.nonneg (p.sample i) h.md

end HX.Obj.Flag
end OAI.NumberTheory.RankCircuits
