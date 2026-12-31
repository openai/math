module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Panel.PlateModel
public import OAI.NumberTheory.Langlands.Probe.ComparisonAPI
import OAI.NumberTheory.Langlands.Probe.Travel
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Grid synthesis via mesh projection
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Plate

open _root_.CategoryTheory DG Probe Panel

variable {E : Ac.{0}}

section

variable {ι : Type} {d : ι → ℕ} {p : Panel d}

abbrev pre {C D : TriCat.{0}} {F : C ⥤ D}
    (t : TriCat.Exact F) (s : Raster p D E) : Raster p C E where
  view x := t.af.seq (s.view x)
  edge i k a b := (s.edge i k a b).pre t.af

lemma via [Finite ι] [Abel E] [Measured E]
    {C : DGCat.{0}} [Stable C] {D T : TriCat.{0}}
    {F : C.triCat ⥤ D} {G : D ⥤ T}
    {P P' : Price C.triCat} {Q : Price D} {V : Price T}
    (near : P.Close P' drift)
    (f : P.Display Q F) (g : MeshMatch Q V G drift)
    {r : Raster p C.triCat E} {s : Raster p T E} {b}
    (ok : (p.format b).Ok)
    (ag : r.Agrees (pre (f.exact.comp g.exact) s))
    (modl : (s.screen b).Model V) : (r.screen b).Projects P' := by
  obtain ⟨e,he⟩ := ag
  let proj : Projector (r.screen b) := {
    cat := T
    price := V
    proj := F ⋙ G
    exact := f.exact.comp g.exact
    screen := s.screen b
    compare l := sumAI (fun i => e (entry b l i))
    edge i k X := matrix_natural _ _ _ _ fun a b => he i k a b X
  }
  have e2 : Real.exp drift ≤ 2 := by
    unfold drift
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have cost (X) : V.mass (G.obj (F.obj X)) ≤ 4 * P'.mass X := by
    have h := g.cost (F.obj X)
    rw [f.mass X] at h
    refine h.trans ?_
    linarith [(near.mass' X).trans (mul_le_mul_of_nonneg_right e2 (P'.mass_nonneg X))]
  refine ⟨⟨C,inferInstance,rfl⟩,ok,proj,modl,?_,?_,?_,?_,?_⟩
  · intro X a h p hp
    exact g.sends.ge (f.ge_iff.mpr (near.disp.symm.ge h)) (by unfold drift; linarith)
  · intro X a h
    exact V.low_mono (g.sends.low (f.low (near.disp.symm.low h))) (by unfold drift; linarith)
  · intro X
    exact (cost X).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (P'.mass_nonneg _))
  · intro X
    have h := g.recover (F.obj X)
    rw [f.mass X] at h
    change P'.mass X ≤ 4 * V.mass (G.obj (F.obj X))
    linarith [(near.mass X).trans (mul_le_mul_of_nonneg_right e2 (P.mass_nonneg X))]
  · intro i X
    calc
      _ ≤ _ := (modl.forward i).cost (G.obj (F.obj X))
      _ ≤ _ := mul_le_mul_of_nonneg_left (cost X) ok.cost.le
      _ = _ := by ring

variable {A C : TriCat.{0}}

variable {I J : Type} [Category.{0} I] [Category.{0} J]

/-- Lines sampled at points and arrows sampled on tests. -/
structure Net (p : Panel d) (I : Type) [Category.{0} I] where
  line : p.Point → I
  diff (i : p.Test) (k : ℕ) (j : i.Layer (k+1)) (l : i.Layer k) :
    line (i.pt l) ⟶ line (i.pt j)

def Net.map (n : Net p I) (L : I ⥤ J) : Net p J where
  line x := L.obj (n.line x)
  diff i k j l := L.map (n.diff i k j l)

abbrev ink (n : Net p I) (P : I ⥤ (C ⥤ A))
    (t : ∀ x, TriCat.Exact (P.obj (n.line x)))
    (H : AF A.ac E) : Raster p C E where
  view x := (t x).af.seq H
  edge i k j l := {
    app X := H.map (A.packMor ((P.map (n.diff i k j l)).app (C.unpack X)))
    natural g := by
      refine (H.map_seq _ _).symm.trans (Eq.trans ?_ (H.map_seq _ _))
      exact congrArg (fun f => H.map (A.packMor f)) ((P.map _).naturality g.untri)
  }

lemma ink_eq (n : Net p I) {P Q : I ⥤ (C ⥤ A)} (e : P = Q)
    (t s) (H : AF A.ac E) : ink n P t H = ink n Q s H := by subst Q; rfl

lemma ink_congr {m n : Net p I} (e : m = n)
    (P : I ⥤ (C ⥤ A)) (t s) (H : AF A.ac E) :
    ink m P t H = ink n P s H := by subst m; rfl

lemma ink_comm {D T : TriCat.{0}} {F : C ⥤ D} {G : D ⥤ T}
    {n : Net p I} {m : Net p J} {L : I ⥤ J}
    {P : I ⥤ (T ⥤ A)} {Q : J ⥤ (D ⥤ A)}
    (sq : P ⋙ (Functor.whiskeringLeft ..).obj G = L ⋙ Q)
    (e : n.map L = m)
    (f : TriCat.Exact F) (g : TriCat.Exact G)
    (cp cq) (H : AF A.ac E) :
    pre f (ink m Q cq H) = pre (f.comp g) (ink n P cp H) := by
  subst m
  exact congrArg (pre f) (ink_eq n sq.symm cq (fun x => g.comp (cp x)) H)

abbrev netRaw (p : Panel d) : Net p (Line ℤ d) :=
  ⟨fun x => bundle d x.val, fun i => i.diff⟩

lemma pre_eq {F G : C ⥤ A} (e : F = G)
    (t : TriCat.Exact F) (s : TriCat.Exact G) (r : Raster p A E) :
    pre t r = pre s r := by subst G; rfl

end

variable {ι : Type} {d : ι → ℕ} {A : DGCat.{0}} [Stable A]

lemma raw_eq (p : Panel d) (H : AF A.triCat.ac E) :
    raw p H = ink (netRaw p) (Probe.panel ℤ _ _)
      (fun _ => eval_exact ..) H := by
  dsimp only [ink, raw, netRaw]
  rfl

variable {C : TriCat.{0}} (p : Panel d) (w : Zoom ι)
    {F : C ⥤ (cat ℚ d A).triCat} (t : TriCat.Exact F) (H : AF A.triCat.ac E)

/-- Many-axis canonical raster. -/
public def wide : Raster p C E :=
  pre t (ink ((netRaw p).map (w.ints.line d)) (Probe.panel ℚ _ _)
    (fun _ => eval_exact ..) H)

public lemma view_wide (x) :
    (wide p w t H).view x = t.af.seq ((eval_exact _ _ _ (w.ints.level x.val)).af.seq H) := by
  constructor

lemma wide_eq :
    wide p w t H =
      pre ((t.comp (w.res d A).exact).comp
        ((Affine.ints ι).res d A).exact) (raw p H) := by
  suffices e : wide p w t H = pre (t.comp (w.mesh _ _).exact) (raw p H) by
    refine e.trans (pre_eq ?_ _ _ _)
    rw [w.mesh_eq, Strict.comp_h, Functor.assoc]
  rw [wide, raw_eq]
  exact ink_comm (w.ints.panel_res d A) rfl t (w.mesh _ _).exact _ _ H

variable [Fintype ι]

public structure Planned (p : Panel d) (w : Zoom ι) (z : ι → ℂ) (b : Budget) : Prop where
  ok : (p.format b).Ok
  projects [PricingAPI] {C A : DGCat.{0}} [Stable C] [Stable A]
    {E : Ac.{0}} [Abel E] [Measured E]
    {P : { p : Price A.triCat // p.Complete }} {H : AF A.triCat.ac E}
    (zeroth : P.val.Zeroth H)
    {Q Q' : Price C.triCat}
    {F : C.triCat ⥤ (cat ℚ d A).triCat}
    (disp : Q.Display (price d P z) F)
    (near : Q.Close Q' drift)
    {r : Raster p C.triCat E} (e : r.Agrees (wide p w disp.exact H)) :
    (r.screen b).Projects Q'

public theorem plan [MeshAPI] [BoxedAPI] [ComparisonAPI]
    (z : ι → ℂ) (up : z ∈ upper)
    (frame : p.Framed (w.param z))
    (high : ∀ i, (table d).height drift ≤ (w.param z i).im) :
    ∃ b, Planned p w z b := by
  obtain ⟨b,ok,model⟩ := frame.fund ((table d).cost_pos drift)
  refine ⟨b,ok,?_⟩
  intro _ C A _ _ E _ _ P H zer Q Q' F disp near r e
  obtain ⟨V,ma,g⟩ := meshes d P drift (by unfold drift; norm_num) _ high
  have f := disp.trans (Zoom.display P w _ up)
  rw [wide_eq] at e
  exact via near f g ok e (model zer ma)

section

variable {n pad : ℕ} (a : Plate n pad)

abbrev net : Net a.panel (Line ℚ (one n)) :=
  ⟨fun x => ln n (a.grade x), a.cross⟩

lemma draw_wide {F : C ⥤ (cat ℚ (one n) A).triCat} (t : TriCat.Exact F) :
    a.draw t H = wide a.panel a.zoom t H := by
  have e : a.draw t H = pre t (ink (net a) (Probe.panel ℚ _ _)
      (fun _ => eval_exact ..) H) := by
    dsimp only [draw, ink, pre, net, sight, sightMap]
    rfl
  refine e.trans (congrArg (pre t) ?_)
  have e : net a = (netRaw a.panel).map (a.zoom.ints.line _) := rfl
  exact ink_congr e _ _ _ _

public theorem ready_of_planned {h}
    (g : Planned a.panel a.zoom (pt (z h)) a.budget) : a.Ready h := by
  refine ⟨g.ok,?_⟩
  intro _ C A _ _ E _ _ P H zer Q Q' F disp near r e
  rw [draw_wide] at e
  exact g.projects zer disp near e

end
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Plate
