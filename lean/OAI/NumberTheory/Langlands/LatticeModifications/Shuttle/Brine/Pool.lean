module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Thermal
public import OAI.NumberTheory.Langlands.Probe.ComparisonAPI
public import OAI.NumberTheory.Langlands.Price.RelationAPI
public import OAI.NumberTheory.Langlands.Price.BrodyAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Brine.Mild
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Brine.Pressure
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Brine.Slices
import OAI.NumberTheory.Langlands.Probe.Model.SlideAisle
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.CutError
import OAI.NumberTheory.Langlands.BUP.IntegralMatch.IntegerBUP

/-!
# Thermal bath from slicing complementary probes
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Brine

open _root_.CategoryTheory DG Stem Probe

private theorem lossAPI : LossAPI where
  loss h := ⟨_, add_pos zero_lt_one (tailConst_pos h),
    fun P _ _ f p => P.cost_upper_le_right f p h⟩

section

variable {ι : Type} [Fintype ι] {d : ι → ℕ}
variable [PricingAPI]
variable [ComparisonAPI] [Price.RelationAPI]
variable {ζ : ι → ℂ} {D : DGCat.{0}} [Stable D] {P : Price D.triCat}

variable {C T : DGCat.{0}} [Stable C] {Q : {q : Price C.triCat // q.Complete}}
    {F : D.triCat ⥤ (Probe.cat ℚ d (Probe.cat ℚ d C)).triCat}
    (h : Layered P Q ζ F)
    (hz : ζ ∈ upper) (hp : P.Regular) (e : TriCat.Exact F)

omit [Fintype ι] [PricingAPI] [ComparisonAPI] [Price.RelationAPI] in
private lemma pass {A D : DGCat.{0}} [Stable A] {s} (x : SubLine d s)
    (F : D.Obj ⥤ (Probe.cat ℚ d A).Obj) {X Y} (f : X ⟶ Y)
    {p : Cuts A.triCat} {t : ℝ} :
    Leg p t ((F ⋙ Probe.tests ℚ d A x.level).map f) →
      Leg p t ((vert A x).h.map ((F ⋙ (SubLine.restrict d s A).h).map f)) :=
  fun l => l.echo (Echo.route (pullVert (SubLine.inclusion d s) x A).symm (F.map f))

omit [Fintype ι] [PricingAPI] [ComparisonAPI] [Price.RelationAPI] in
private lemma pool_link {A B E : DGCat.{0}}
    (s : Set (ι → ℚ)) (J : Enh A B) (H : Enh E A) :
    (H.post (Probe.shape ℚ d)).h ⋙ Pane.view d s J =
      (SubLine.restrict d s E).h ⋙ ((J.comp H).post (SubLine.shape d s)).h := by
  rw [← Pane.view_post, Pane.view, Pane.view, DGCat.Obj.comp_post, DGCat.Obj.comp_h,
    Functor.assoc]

-- Keep nested diagram defeq inexpensive.
set_option backward.isDefEq.lazyProjDelta false in
private abbrev pool (j : Enh C T) (s) :
    Theater s P (Probe.price d Q ζ) j (Probe.cat ℚ d C) where
  joint := F ⋙ (SubLine.restrict d s _).h
  localPrice x := (Probe.price d Q (slide ζ (real x))).toCuts
  scene := j.comp (vert C (corner d 0)).enh
  partner := F ⋙ (focus d C 0).h
  link := ⟨eqToIso (by rw [Functor.assoc, Functor.assoc, pool_link])⟩
  partner_leg l := by
    have r := h.horizontal hz hp e 0
    have a : (fun i => ζ i + real (0 : ι → ℚ) i) = ζ := by funext i; simp [real]
    rw [a] at r
    exact Rack.leg ⟨e.comp (focus d C 0).exact, r⟩ l
  leg {X Y f t} l x :=
    pass x F f (Rack.leg ⟨e.comp (eval_exact ..), h.vertical hz hp e x.level⟩ l)
  mono hxy _ _ l := by
    refine (model d _).low_to_right (slide_upper hz _) (by simp) (fun i => ?_) l
    simpa [slide,real] using hxy i

end

-- Keep nested diagram defeq inexpensive.
set_option backward.isDefEq.lazyProjDelta false in
public theorem bath [ComparisonAPI] [FundingAPI] [Price.RelationAPI] [Price.Brody] :
    Thermal where
  bathe := by
    intro I U _ _ _ _ c _ ι _ d D _ P ζ Ω J h ac m p l u lu pay X
    have lay := layered_cur
      (fun α ha β hb eq => h.dual α β ha hb eq) ac
    have hz := h.upper
    obtain ⟨r,rp,lo,hi,t,mild,s⟩ :=
      choose_mild (seaPrice c) h.display c.imprint.z_price h.regular hz X lu pay
    refine ⟨r,lo,hi,rp,t,s,pool lay hz h.regular (J.exact.comp ac.cur.exact) c.arch _,
      Functor.assoc J.h ac.cur.h (SubLine.restrict _ _ _).h, ?_⟩
    intro b _
    have warm (n) := slide_upper hz (real (r.center n))
    refine ⟨fun n => boiling b d (slide ζ (real (r.center n))), fun g =>
      ⟨mild.expanding (seaPrice b) hz, ?_, rfl⟩, ?_⟩
    · intro n x A B f l
      exact (trolleyRack g x (warm n)).leg l
    · intro n X Y f l K _ ε he
      let := lossAPI
      exact pressure c (warm n) l K he

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Brine
