module

public import OAI.NumberTheory.Langlands.InnerSlide
public import OAI.NumberTheory.Langlands.WireSys.Amplifier.KnitSpin
import OAI.NumberTheory.Langlands.AF.AFGraph
import OAI.NumberTheory.Langlands.MapWire

/-! # Controller on full amplifier -/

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

theorem reflect_graph (s : p.Emb q)
    (x : Sb (F (bip X Y))) (g : Mor (G X) (G Y))
    (h : s.sb x = G.graphSb g) :
    ∃ f, s.map f = g := by
  change s.hom.wireSb x = _ at h
  have inj : Function.Injective (s.hom.wireSb (X := bip X Y)) := s.injective
  obtain ⟨f, hf⟩ := F.of_complement x
    (inj (by simp [h, RawPP.Hom.wireSb_prod, AF.graphSb_inf]))
    (inj (by simp [h, RawPP.Hom.wireSb_prod, AF.graphSb_sup]))
  refine ⟨f, G.graphSb_inj.mp ?_⟩
  rw [← s.graph, hf]
  exact h

theorem reflect_spin (i) (x : Sb (F (K.bat i ⊗ₒ bip X Y))) (g : Mor (G X) (G Y))
    (h : A.close i x = G.graphSb g) :
    ∃ f, A.spin i f = g :=
  reflect_graph (A.socket i) x g h

variable {A} (a : A.Full)

theorem Full.spin_exists (a : A.Full) (g : Mor (G X) (G Y)) :
    ∃ i f, A.spin i f = g := by
  obtain ⟨i, x, h⟩ := a (G.graphSb g)
  exact ⟨i, A.reflect_spin i x g h⟩

private abbrev run (m : S.Move) : G.pp.Hom G.pp := (a.slide m).toHom

private theorem separate_slide (quiet : p.ten.Quiet)
    {m n} (hd : Disjoint (S.act m ⊤) (S.act n ⊤))
    (x : Sb (G X)) (g : Mor (G Y) (G Y')) :
    (q.active.wl X ((run a n).mapWire g)).push (q.sys.ten.cyl Y (a.slide m x)) ≤
      q.sys.ten.cyl Y' (a.slide m x) := by
  obtain ⟨i, x, rfl⟩ := a x
  obtain ⟨j, y, hy⟩ := a (G.graphSb g)
  obtain ⟨k, hk⟩ := B.exists_sends m i
  obtain ⟨l, hl⟩ := B.exists_sends n j
  have dis : Disjoint (B.loc k) (B.loc l) := by
    rw [← hk, ← hl]
    exact hd.mono (S.act_mono m le_top) (S.act_mono n le_top)
  have h : a.slide n (A.close j y) = G.graphSb ((run a n).mapWire g) := by
    rw [hy]; exact (run a n).wireSb_graph _
  rw [a.slide_close hl] at h
  obtain ⟨f, e⟩ := A.reflect_spin l _ _ h
  rw [a.slide_close hk, ← e]
  exact A.separated quiet dis _ f

def Full.controller (quiet : p.ten.Quiet) : q.ten.Controller S where
  run := run a
  one := fun x => a.slide_one x
  mul := fun m n _ x => a.slide_mul m n x
  compat := fun m => (a.slide m).app_cyl
  tiny := fun x => (a.storage _).exists_tiny x
  disjoint := fun hd _ _ _ x g => separate_slide a quiet hd x g
  inner := by
    intro r t m h
    obtain ⟨i, rfl⟩ := B.exists_loc t
    have g : B.Sends m i i := h.tiny_perm t
    refine ⟨A.tickIso i ((tRight (tUnit N)).iso (K.ren g)), ?_,
      fun x => a.slide_inner_cyl h g x⟩
    intro j k e
    apply G.graphSb_inj.mp
    rw [← RawPP.Hom.wireSb_graph, ← RawPP.Hom.wireSb_graph]
    exact a.dances.tick_support ((K.ren g).hom ▷ₐ tUnit N) e

theorem Full.controller_run (quiet : p.ten.Quiet) (m) :
    (a.controller quiet).run m = (a.slide m).toHom := by unfold controller; rfl

theorem Full.controller_dances (quiet : p.ten.Quiet) :
    A.Dances (.id S) (a.controller quiet).storage :=
  a.dances

end OAI.NumberTheory.Langlands.WireSys.Amplifier
