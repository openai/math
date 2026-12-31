module

public import OAI.NumberTheory.Langlands.WireSys.Amplifier.Slide
public import OAI.NumberTheory.Langlands.WireSys.Amplifier.Wheel
import OAI.NumberTheory.Langlands.PackOn.Install
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-! # Local permutations are inner -/

noncomputable section
namespace OAI.NumberTheory.Langlands
open scoped Ac
universe u

variable {S : Store}

public theorem Store.Agree.tiny_perm {r : S.Region} {m : S.Move}
    (h : S.Agree rᶜ m 1) (hr : S.Tiny r) : S.act m r = r := by
  have hc : S.act m rᶜ = rᶜ := (h _ le_rfl).trans (S.one_act _)
  have d := S.act_disjoint m (disjoint_compl_right (a := r))
  rw [hc] at d
  have l : S.act m r ≤ r := by simpa using d.le_compl_right
  obtain ⟨k, n, e, _, g, h'⟩ := S.extend m hr
  rw [sup_eq_left.mpr l] at h'
  have p := g.sup (h'.trans h.symm)
  rw [sup_compl_eq_top] at p
  have ht : ⊤ ≤ S.act m ⊤ := by
    have a := S.act_mono k (show S.act n ⊤ ≤ ⊤ from le_top)
    rwa [← S.mul_act, e, S.one_act, p _ le_top] at a
  have u : r ≤ S.act m r ⊔ rᶜ := by
    simpa only [S.act_sup, hc] using
      (show r ≤ S.act m (r ⊔ rᶜ) by rw [sup_compl_eq_top]; exact le_top.trans ht)
  replace u := inf_eq_left.mpr u
  rw [inf_sup_left, inf_compl_eq_bot, sup_bot_eq] at u
  exact l.antisymm (inf_eq_left.mp u)

namespace WireSys.Amplifier

variable {B : ChartBook S}
    {N C D : Ac.{u}} [Tensor N] [Abel C] [Abel D] [Measured C] [Measured D]
    {F : AF N C} {G : AF N D} {p : Porthole F} {q : Porthole G}
    {K : PackOn B N} {A : p.sys.Amplifier K q.sys} (a : A.Full)
    {m : S.Move} {i : B.Chart}

public theorem Full.slide_inner (h : S.Agree (B.loc i)ᶜ m 1) (g : B.Sends m i i)
    {X} (x : q.sys.pred X) :
    a.slide m x = (A.tick i ((K.ren g).hom ▷ₐ X)).push x := by
  obtain ⟨k, hik, y, rfl⟩ : ∃ k, B.loc i ≤ B.loc k ∧ ∃ y, A.close k y = x :=
    ((B.eventually_le i).and (a.eventually_close x)).exists
  obtain ⟨j, s⟩ := B.exists_prefix hik
  have hj := h.mono s.disjoint.le_compl_right
  have gj : B.Sends m j j := (hj _ le_rfl).trans (S.one_act _)
  have gk : B.Sends m k k := by
    rw [ChartBook.Sends, ← s.union, S.act_sup, g, gj]
  have f : (K.ren gk).hom =
      (K.join s).inv ≫ₐ (_ ◁ₐ (K.ren g).hom) ≫ₐ (K.join s).hom := by
    have u := K.join_ren s gj g gk
    rw [K.ren_agree gj (B.sends_one j) hj, K.ren_one] at u
    rw [← Mor.aid_seq (K.ren gk).hom, ← (K.join s).inv_hom, Mor.seq_assoc, u]
  have l : (K.ren gk).hom ▷ₐ X = K.installCmd s ((K.ren g).hom ▷ₐ X) := by
    rw [f, PackOn.installCmd, PackOn.prepend_hom, PackOn.prepend_inv]
    strings
  rw [a.slide_close gk, PackOn.relocate, l, ← A.tick_install j s, tick_push]

public theorem Full.slide_inner_cyl (h : S.Agree (B.loc i)ᶜ m 1) (g : B.Sends m i i)
    {X} (x : q.sys.pred X) :
    (q.active.wl X (A.tick i ((K.ren g).hom ▷ₐ tUnit N))).push (q.sys.ten.cyl _ x) =
      q.sys.ten.cyl _ (a.slide m x) := by
  rw [← (a.slide m).app_cyl, a.slide_inner h g, Active.wl, tick_wr]
  simp only [← A.tick_passive i, ← A.tick_seq]
  congr 2
  strings

public theorem Dances.tick_support {V : ∀ X, Storage S (q.sys.pred X)}
    (d : A.Dances (.id S) V) {X Y} (t : Mor (K.bat i ⊗ₒ X) (K.bat i ⊗ₒ Y)) :
    (V _).Supports (B.loc i) (G.graphSb (A.tick i t)) := by
  rw [tick_graph]
  exact d.support i _

@[expose] public def tickIso (A : p.sys.Amplifier K q.sys) (i : B.Chart) {X Y}
    (t : IsoA (K.bat i ⊗ₒ X) (K.bat i ⊗ₒ Y)) : IsoA (G X) (G Y) where
  hom := A.tick i t.hom
  inv := A.tick i t.inv
  hom_inv := by rw [← tick_seq, t.hom_inv, tick_id]
  inv_hom := by rw [← tick_seq, t.inv_hom, tick_id]

end WireSys.Amplifier
end OAI.NumberTheory.Langlands
