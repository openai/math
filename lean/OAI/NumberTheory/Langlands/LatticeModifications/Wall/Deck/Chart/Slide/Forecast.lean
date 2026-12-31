module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Melody
public import OAI.NumberTheory.Langlands.AG.UltraCharted
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Suture

/-!
# Forecast residue and recovery from generic agreement
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape Filter
open scoped Ultra

namespace Deck.Chart.Slide

open AlgebraicGeometry.Langlands Langlands

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
  {O : Layer S} {σ : Type} {Y : Deck O σ} {W : Setting R} {r : Reading W O}
  {ct : Y.Activation r C}
  {D : CFF.FunctionField R.k} {T : Finset D.Places}
  {b : BG Y.special D T} {j : Y.Chart b} {U : Finset D.Places} {δ : ℝ}
  {I : Type} {Δ : UFrame I}
variable {s : j.Slide ct Δ U δ} (g : s.Route)

private lemma residue_calc (a : F.V Δ) (xs : I → F.K) (ys : I → R.k)
    (e : F.vIn Δ a = Δ.cls xs)
    (h : ∀ᶠ i in Δ.f, ‖xs i - algebraMap R.k F.K (ys i)‖ < 1) :
    F.vRes Δ a = Δ.cls ys := by
  obtain ⟨zs,rfl⟩ := Δ.cls_surjective a
  rw [F.vIn_cls, Δ.cls_eq] at e
  rw [F.vRes_cls, Δ.cls_eq]
  filter_upwards [e,h] with i ei hi
  exact F.residue_eq.mpr (by rw [ei]; exact hi)

variable (s) in
private lemma forecast {A : R.Alg} (u : RootPt Y.special A)
    (φ : A ⟶ Δ.up F.ring) (a : A → D.Generic)
    (e : ∀ x, F.vIn Δ (φ x) = Δ.cls fun i => D.eval (s.β i) (a x))
    (h : ∀ᶠ i in Δ.f, ∃ l : A ⟶ R.home,
      u.map l = b.center (s.β i).w ∧
      ∀ x, ‖D.eval (s.β i) (a x) - algebraMap R.k F.K (l x)‖ < 1) :
    Δ.Rep (Y.special.space.map (Δ.upMap F.red) (u.map φ).pt)
      (fun i => (b.center (s.β i).w).pt) := by
  obtain ⟨l,hl⟩ := h.choice
  have rr : Δ.Rep (X := Spec A) (φ ≫ Δ.upMap F.red) l :=
    UFrame.rep_affine.mpr fun x => residue_calc _ _ _ (e x) (hl.mono fun _ hi => hi.2 x)
  rw [show (u.map φ).pt = Y.special.space.map φ u.pt from rfl,
    ← Y.special.space.map_comp]
  exact (rr.app (ofPoint u.pt)).congr (hl.mono fun _ hi => congrArg RootPt.pt hi.1)

lemma Route.residue :
    Δ.Rep (Y.special.space.map (Δ.upMap F.red) g.fore.pt)
      (fun i => (b.center (s.β i).w).pt) := by
  cases g with
  | off h =>
    refine forecast s _ _ (fun x => x.1) h.vIn ?_
    filter_upwards [h] with i hi
    refine ⟨D.regLoc hi ≫ D.locRes _, ?_, fun x => ?_⟩
    · rw [RootPt.map_comp, b.off]
      rfl
    · rw [D.eval_of_mem _ (x.2 _ hi)]
      exact D.evalLocal_residue ..
  | focus w hw h =>
    refine forecast s _ _ (fun x => x.1) h.vIn ?_
    filter_upwards [h] with i hi
    subst w
    refine ⟨D.locRes _, rfl, fun x => ?_⟩
    rw [D.eval_of_mem _ x.2]
    exact D.evalLocal_residue ..

private lemma same_layer (w) (f : C.Framed) (d : W.Stone) (v : F.Vec σ)
    (ev : d ∈ b.event r) (badge : f.pilot.badge = (b.center w).badge) :
    Y.map.app (Y.space.map F.red (ct.pt d f v)) =
      Y.map.app (Y.spIncl.app (b.center w).pt) := by
  have ce : d ∈ (b.center w).event r :=
    (b.sat w).event_subset_map r (D.locRes w) (b.event_sat r w ev)
  rw [ct.red, Y.cart.w_app, Y.cart.w_app]
  apply congrArg
  calc
    _ = r.pick (ct.root d f v).badge.inspector d := (ct.event d f v).symm
    _ = _ := by rw [ct.badge, badge]; exact ce

variable [UltraCharted R.k] (hv : Y.Valid) (P : TwoStage F Δ)
  {d : I → W.Stone} {f : I → C.Framed} {v : I → F.Vec σ}
  {p : Y.space (Δ.up F.ring)}
  (ev : ∀ᶠ i in Δ.f, d i ∈ b.event r)
  (badge : ∀ᶠ i in Δ.f, (f i).pilot.badge = (b.center (s.β i).w).badge)
  (rp : Δ.Rep p (fun i => ct.pt (d i) (f i) (v i)))

include hv ev badge rp

private lemma layer :
    O.space.map (Δ.upMap F.red) (Y.map.app p) =
      O.space.map P.oL (Y.map.app (Y.spIncl.app (g.fore.map P.vO).pt)) := by
  have e : P.vO ≫ P.oL = Δ.upMap F.red := by
    ext x
    exact P.residue_reduce x
  rw [← Y.map.naturality, ← Y.map.naturality, ← Y.spIncl.naturality,
    show (g.fore.map P.vO).pt = Y.special.space.map P.vO g.fore.pt from rfl,
    ← Y.special.space.map_comp, e]
  have vk : VClosed R.home := VClosed.field R.k
  apply ((hv.layer.charted.repExact Δ vk).eq_iff ((rp.map F.red).app Y.map)
    ((g.residue.app Y.spIncl).app Y.map)).mpr
  filter_upwards [ev,badge] with i hi hb
  exact same_layer _ _ _ _ hi hb

lemma arrives_of_generic {J : Y.Spar}
    {a : S.Actor O.level P.AW} {y : Y.space P.AW}
    (co : J.Connects (s.mer P) y a)
    (act : Actor.map P.wκ a = (Actor.map P.wκ (g.seam P)).lower le_top)
    (gen : Y.space.map (CommAlgCat.ofHom (F.vIn Δ)) p = Y.space.map P.wH y) :
    s.Arrives P g J p := by
  suffices hc : Y.space.map P.wκ y = Y.space.map P.oκ (Y.spIncl.app (g.fore.map P.vO).pt) by
    obtain ⟨wc,ws⟩ := hv.suture P hv.charted.etale_chart p y _ hc gen
      (layer g hv P ev badge rp)
    exact ⟨⟨a,wc.symm ▸ co,act⟩,ws⟩
  rw [← Y.spIncl.naturality]
  change _ = Y.spIncl.app (((g.fore.map P.vO).map P.oκ).pt)
  rw [← RootPt.map_comp, P.oκ_square, RootPt.map_comp, ← g.compat, RootPt.map_act]
  have h := co.map P.wκ
  rw [act, s.mer_spec, RootPt.map_comp] at h
  obtain ⟨_,e⟩ := h.arr
  exact e.symm

end Deck.Chart.Slide
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
