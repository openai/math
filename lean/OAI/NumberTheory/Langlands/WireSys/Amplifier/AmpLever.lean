module

public import OAI.NumberTheory.Langlands.InnerSlide
public import OAI.NumberTheory.Langlands.TensorPP.Controller
import OAI.NumberTheory.Langlands.GraphSquare
import OAI.NumberTheory.Langlands.AF.AFGraph
import OAI.NumberTheory.Langlands.MapWire
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.PackOn.Install

/-! # Release through the lever -/

noncomputable section
public section
namespace OAI.NumberTheory.Langlands.WireSys.Amplifier
open scoped Ac
universe u

variable {N C D : Ac.{u}} [Tensor N] [Abel C] [Abel D] [Measured C] [Measured D]
    {F : AF N C} {G : AF N D} {p : Porthole F} {q : Porthole G}
    {S : Store} {B : ChartBook S} {K : PackOn B N}
    (A : p.sys.Amplifier K q.sys)
    {X X' Y Y' : N}

variable {i j k : B.Chart}

/-- Free a part of the battery by adjoining its wire. -/
theorem lever_push (h : B.Split i j k) (x : p.sys.pred (K.bat k ⊗ₒ X)) :
    ∃ y, (q.active.wl X (A.lever i)).push (q.sys.ten.cyl _ (A.close k x)) =
      A.close j y := by
  let sh := (K.prepend h.symm X).inv ≫ₐ K.bat j ◁ₐ (tBraid ..).hom
  refine ⟨p.sys.map sh x, ?_⟩
  rw [Active.wl, lever, ← A.tick_install j h.symm, tick_wr]
  simp only [← A.tick_passive k, ← A.tick_seq]
  rw [← A.close_cyl12, tick_push, ← A.close_install h]
  -- braid swap via compatibility with join
  rw [PackOn.install, TensorPP.lcyl, p.sys.ten.cyl_map, TensorPP.cyl12]
  unfold sh
  simp only [PackOn.installCmd, PackOn.prepend_hom, PackOn.prepend_inv, ← p.sys.toPP.map_seq]
  rw [← K.join_braid h]
  congr 2
  strings

/-- When freeing the entire chart, land in a passive cylinder. -/
theorem lever_push_full (i) (x : p.sys.pred (K.bat i ⊗ₒ X)) :
    ∃ y, (q.active.wl X (A.lever i)).push (q.sys.ten.cyl _ (A.close i x)) =
      A.base y := by
  refine ⟨p.sys.map (tBraid ..).hom x, ?_⟩
  rw [Active.wl, lever, tick_wr]
  simp only [← A.tick_passive i, ← A.tick_seq]
  rw [← A.close_cyl12, tick_push, ← A.close_lcyl i, TensorPP.lcyl, TensorPP.cyl12,
    p.sys.ten.cyl_map]
  simp only [← p.sys.toPP.map_seq]
  congr 2
  strings

@[expose] def release (i) (g : Mor (G X) (G Y)) :
    Mor (G (X ⊗ₒ K.bat i)) (G (Y ⊗ₒ K.bat i)) :=
  q.active.wl X (A.lever i) ≫ₐ q.active.wr g _ ≫ₐ q.active.wl Y (A.lever i)

theorem graph_release (i) (g : Mor (G X) (G Y)) :
    ((tRight (K.bat i)).seq G).graphSb (A.release i g) =
      (q.active.wl (bip X Y) (A.lever i)).push (q.sys.ten.cyl (K.bat i) (G.graphSb g)) := by
  let r := (tRight (K.bat i)).seq G
  let u : AT r r := ⟨fun Z => q.active.wl Z (A.lever i),
    fun f => (q.active.wl_natural f _).symm⟩
  have hu : u.app X ≫ₐ u.app X = aid _ := by
    change q.active.wl X _ ≫ₐ q.active.wl X _ = _
    rw [← q.active.wl_seq, lever_sq, q.active.wl_aid]
    rfl
  let e : IsoA (r X) (r X) := ⟨_, _, hu, hu⟩
  rw [show q.sys.ten.cyl _ _ = _ from q.ten.cyl_graph g (K.bat i)]
  symm
  apply u.graphSb_eq _ _ e.hom_epic
  change _ ≫ₐ u.app X ≫ₐ _ ≫ₐ u.app Y = _
  rw [← Mor.seq_assoc, hu, Mor.aid_seq]

variable {A}

theorem lever_handle (a : A.Full) (T : q.ten.Controller S)
    (d : A.Dances (.id S) T.storage) (i) :
    T.stored.IsHandle (B.loc i) (A.lever i) where
  supports := T.supports_graph_iff .. |>.mp (d.tick_support _)
  invol := A.lever_sq i
  release {X Y} g := by
    obtain ⟨k, le, x, hx⟩ :=
      ((B.eventually_le i).and (a.eventually_close (G.graphSb g))).exists
    obtain ⟨j, h⟩ := B.exists_prefix le
    obtain ⟨y, hy⟩ := A.lever_push h.symm x
    intro m n e
    apply ((tRight (K.bat i)).seq G).graphSb_inj.mp
    change ((tRight (K.bat i)).seq G).graphSb ((T.run m).mapWire (A.release i g)) =
      ((tRight (K.bat i)).seq G).graphSb ((T.run n).mapWire (A.release i g))
    rw [← RawPP.Hom.wireSb_graph_seq, ← RawPP.Hom.wireSb_graph_seq,
      A.graph_release, ← hx, hy]
    exact d.support j y (e.mono h.disjoint.le_compl_right)


theorem release_passive (i) (g : Mor (G X) (G Y))
    (h : ∃ x, A.close i x = G.graphSb g) :
    ∃ y, A.base y = G.graphSb (A.release i g) := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := A.lever_push_full i x
  rw [hx, ← A.graph_release, G.seq_graphSb, AF.eqSb] at hy
  let e := (tRight (K.bat i)).bipIso X Y
  refine ⟨p.sys.map e.hom y, ?_⟩
  rw [A.base.app_map, ← hy]
  exact (G.iso e).hom_epic.push_pull _

open Filter

theorem Dances.common_chart {V : ∀ X, Storage S (q.sys.pred X)}
    (d : A.Dances (.id S) V) (a : A.Full)
    {ι : Type} [Finite ι] {Z : ι → N} {b} (hb : S.Bank b)
    (x : ∀ t, q.sys.pred (Z t)) (hx : ∀ t, (V _).Supports b (x t)) :
    ∃ i, B.loc i ≤ b ∧ ∀ t, ∃ y, A.close i y = x t := by
  obtain ⟨i, h⟩ := (eventually_all.mpr fun t => a.eventually_close (x t)).exists
  have tiny : S.Tiny (B.loc i ⊓ b) := (B.tiny i).mono inf_le_left
  obtain ⟨m, e, le, _⟩ := hb.fresh tiny
  obtain ⟨j, hj⟩ := B.exists_sends m i
  refine ⟨j, ?_, fun t => ?_⟩
  · rw [← hj]
    exact (S.act_le m _).trans (le.trans (sup_le inf_le_right le_rfl))
  · obtain ⟨y, hy⟩ := h t
    refine ⟨_, (d.equiv hj y).symm.trans (Eq.trans ?_ hy)⟩
    exact ((d.support i y).inf (hy.symm ▸ hx t)).fix e

end OAI.NumberTheory.Langlands.WireSys.Amplifier
