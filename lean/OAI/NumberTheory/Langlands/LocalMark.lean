module

public import OAI.NumberTheory.Langlands.SightLocal
public import OAI.NumberTheory.Langlands.AtlasRay
public import OAI.NumberTheory.Langlands.PagesProd
public import OAI.NumberTheory.Langlands.EN.Geo.GeoPage
import OAI.NumberTheory.Langlands.EN.LiftGeo.Page
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Specialization of passive marks

If a cut in the padded passive row is marked, it's the specialization
of the corresponding extended generic page, in arithmetic coordinates.
-/

public section

namespace OAI.NumberTheory.Langlands.EN

variable {A B : Lab finiteKit}

/-- Evaluation of products of book points. -/
theorem Geo.page_prod (G : Geo finiteKit) (z : BookPoint A) (y : BookPoint B) :
    G.page (A.prod B) (z.prod y) = G.page A z ⊗ₑ G.page B y := by
  obtain ⟨ι, _, p, x, rfl⟩ := z.exists_page
  obtain ⟨κ, _, q, y, rfl⟩ := y.exists_page
  rw [← p.point_prod, G.page_point, G.page_point, G.page_point,
    ← tile_id_eq, tile_tens, tile_tensPi, tile_tensPi, tile_tensPi, Fintype.prod_sum_type]
  rfl

theorem Geo.page_zero (G : Geo finiteKit) (A) : G.page A 0 = 0 := by
  rw [← (Page.one A).point_zero, G.page_point]
  simp [tensPi_zero]

private theorem LiftGeo.map_page_prod
    {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}
    {F : SGFun finiteKit.groupoid (Row.core C)}
    {G : Geo finiteKit} (L : LiftGeo G S F)
    (Ξ : Lab finiteKit) (a) (q : Piece A B) {t} (ht : 0 ≤ t) :
    L.map (G.page (A.prod Ξ) (((q.pagePoint a).scale t).prod 0)) =
      (L.padScreen A Ξ).line a q t := by
  rw [G.page_prod, G.page_zero]
  cases a with
  | pos => rw [Piece.pagePoint, G.page_readLine _ ht]; rfl
  | neg => rw [Piece.pagePoint, G.page_readLine_neg _ ht]; rfl

end OAI.NumberTheory.Langlands.EN

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Recorder.Local

open Geometry.Langlands

open EN ArithmeticGeometry.Langlands.Adic Arrows

variable {C : Ac.{0}} [Tensor C] [Rows C] {V : Type} {n : V → ℝ} {S : LMS.Stage C n}
  [Env] {p : ℕ} [Fact p.Prime] {ρ : ℝ} {R : Recorder S ρ} {v}
  [LiftGeo.SolidAPI] (D : R.Local v p)

private theorem sun_line {A B} (Ξ : Lab finiteKit) (a) (q : Piece A B)
    (t) (ht : 0 < t) :
    S.R v (dilate t (R.lift.map (R.gen.page (A.prod Ξ) ((q.pagePoint a).prod 0)))) =
      (D.lift.padScreen A Ξ).line a q t := by
  let l : ℝ → S.G (R.reg.row (A.prod Ξ)) := (R.lift.padScreen A Ξ).line a q
  have l0 : l 0 = 0 := Screen.line_start ..
  have ld (s u) : dist (l s) (l u) = |s - u| * √(R.gen.rate B) :=
    (R.lift.padSolid A Ξ).dist_line ..

  have rad : l t = dilate t (l 1) := by
    refine IsRadialPoint.eq ?_ ht.le
    constructor <;> rw [← l0, ld, ld] <;> simp [abs_of_pos ht]
  have unit : (q.pagePoint a).scale 1 = q.pagePoint a := by
    apply BookPoint.ext
    funext s
    simp [BookPoint.cut_scale]
  rw [← unit, R.lift.map_page_prod Ξ a q zero_le_one, ← rad]
  dsimp only [l]
  rw [← R.lift.map_page_prod Ξ a q ht.le, R.lift.sun_page D.lift D.sun_anchor,
    D.lift.map_page_prod Ξ a q ht.le]

/-- A marked passive cut in the padded cabinet, in the atlas. -/
theorem mark_asRoom (sm : SmoothingAPI.{0})
    [RecognitionAPI.{0}] [AtlasTheorem] [AtlasPrismTheorem]
    {Ω Ξ : Type} [Finite Ω] [Nonempty Ω] [Finite Ξ] [Nonempty Ξ]
    {C' : Ac.{0}} {V' : Rows.View C C'} {T : Atlas n C'}
    (b : S.AtlasBridge V' T)
    {X : C'} (j : V'.Frame X (R.reg.row (.ofFinite (Ω × Ξ))))
    {g : T.gen.Indicators} {W : ∀ i, (T.loc i).Windows}
    (Q : (T.present g W).Room (T.station g W) v X)
    {ι : Type} [Fintype ι] (P : Page Ω ι) (z : ι → ℝ) (t : ℝ)
    {w U} (h : (D.cab Ω Ξ).signals.mark (P.point z) t w U) :
    b.asRoom j Q U.val.val =
      (Q.win w ((T.present g W).sp v ((b.asScore g j (R.lift.map (R.gen.page _
        ((P.prod (.one Ξ)).point (Sum.elim z 0))))).ge t) 0 w)).val.val := by
  obtain ⟨a, B, q, hq, rfl⟩ := h
  rw [P.point_prod, hq, Page.point_zero]
  let := BTMetric.rankCC (S.L v (R.reg.row (.ofFinite (Ω × Ξ))))
  exact b.asRoom_rayFlag j Q sm ((D.cab Ω Ξ).solid.isBTRay a q) _
    (D.sun_line (.ofFinite Ξ) a q) w t

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Recorder.Local
