/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Slope
public import OAI.NumberTheory.RankCircuits.Por.Overtake

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


/-- Straight price per width/height. -/
lemma straight {ε : ℝˢ} (p : 0 < ε) (f : ∀ {x}, Size x ε → ℝ)
    (nn : ∀ {x} (X : Size x ε), 0 ≤ f X)
    (add : ∀ {x y} (X : Size x ε) (Y : Size y ε),
      span ε (x+y) * f (X.plus Y) = span ε x * f X + span ε y * f Y)
    {x y} (X : Size x ε) (Y : Size y ε) : f X = f Y := by
  let s : Slope ε := ⟨p,f,nn,fun X Y => (add X Y).ge⟩
  exact (s.const (fun X => add X X) X).trans (s.const (fun X => add X X) Y).symm

lemma span_mul {x y ε} (X : Size x ε) {t : ℝ} (z : HasSt y t) :
    span ε (x*y) = span ε x * t := by
  have k := X.span.mul z
  rw [div_mul_eq_mul_div] at k
  exact (has_sts (by trop)).unique k

open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

namespace Stage

variable (S : Stage F ξ ε r)
  {a b : Slot} {i j : ℤ} {w h : ℝˢ}

/-- Playability on all rectangles. -/
def Concert := ∀ {w h} (W : Size w ε) (H : Size h ε), (S.rect W H).Ready

include S in
lemma radius : Size ε ε := by trop [S.e]

def hall := S.rect S.radius S.radius

namespace Concert
variable {S} (q : S.Concert)
include q

lemma hall : S.hall.Ready := q _ _

lemma bar (ha : r.Tag ε i a) (H : Size h ε) : (S.bar ha H).Ready := by
  obtain ⟨_,g⟩ := S.over_bar (by trop [S.sector ha,r.log]) H ha le_rfl
  exact g.ready (q _ _)


lemma lens (ha : r.Tag ε i a) (hb : r.Tag ε j b) (ij : i < j) : (S.lens ha hb ij).Ready :=
  let ⟨_,g⟩ := S.fed ha hb ij
  g.ready (q.bar ha _)

lemma vertical_law {u} (W : Size w ε) (U : Size u ε) (H : Size h ε) :
    (S.rect W H).law = (S.rect U H).law := by
  refine Body.same_law _ _ (q _ _) (q _ _) (fun f p n => ?_)
  refine le_of_eq (straight S.e.1 (fun X => (S.rect X H).mean f)
    (fun X => Body.mean_nn _ n) ?_ W U)
  intro x y X Y
  have e := (S.vertical (X.plus Y) H X Y rfl).price (q _ _) p
  simp only [Body.price,S.rect_mass] at e
  apply mul_left_cancel₀ (H.span_pos S.e.1).ne'
  linarith

lemma horizontal_law {d} (W : Size w ε) (H : Size h ε) (D : Size d ε) :
    (S.rect W H).law = (S.rect W D).law := by
  refine Body.same_law _ _ (q _ _) (q _ _) (fun f p n => ?_)
  refine le_of_eq (straight S.e.1 (fun X => (S.rect W X).mean f)
    (fun X => Body.mean_nn _ n) ?_ H D)
  intro x y X Y
  have e := (S.horizontal W (X.plus Y) X Y rfl).price (q _ _) p
  simp only [Body.price,S.rect_mass] at e
  apply mul_left_cancel₀ (W.span_pos S.e.1).ne'
  linarith

lemma rect_law (W : Size w ε) (H : Size h ε) : (S.rect W H).law = S.hall.law :=
  (q.vertical_law W S.radius H).trans (q.horizontal_law _ H S.radius)


variable (ha : r.Tag ε i a)

lemma bar_const {d} (H : Size h ε) (D : Size d ε) {f} (p : PL f) (n : 0 ≤ f) :
    (S.bar ha H).mean f = (S.bar ha D).mean f := by
  refine straight S.e.1 (fun X => (S.bar ha X).mean f) (fun _ => Body.mean_nn _ n) ?_ H D
  intro x y X Y
  have k : z.main.G.res x ≤ z.main.G.res (x+y) := by
    rw [Scale.res_add (S.mod_size X) (S.mod_size Y)]; linarith [S.pos Y]
  have e := (S.bar_split ha (X.plus Y) X Y k rfl).price (q.bar ha _) p
  simp only [Body.price,S.bar_mass] at e
  apply mul_left_cancel₀ ((S.width ha).span_pos S.e.1).ne'
  linarith

open Filter
open scoped Topology

lemma bar_law (H : Size h ε) : (S.bar ha H).law = S.hall.law := by
  refine Body.same_law _ _ (q.bar ha H) q.hall (fun f p n => ?_)
  let w := a.t*r.p.log
  have W : Size w ε := S.width ha
  have U : Size (ε*a.b) ε := by trop [S.sector ha,S.e]
  have k : Continuous (fun y => (span ε w + span ε (ε*a.b)*y) * S.hall.mean f) := by fun_prop
  apply le_of_mul_le_mul_left _ (W.span_pos S.e.1)
  rw [show span ε w * S.hall.mean f =
      (span ε w + span ε (ε*a.b)*0)*S.hall.mean f by ring]
  apply ge_of_tendsto (k.continuousWithinAt (s := Set.Ioi 0))


  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hy' : 0 < std y := by standardize; exact hy
  have V : Size (ε*a.b*std y) ε := by trop
  have D : Size (ε*std y) ε := by trop [S.e]
  have wide : w + ε*std y*a.b ≤ w + ε*a.b*std y := by apply le_of_eq; ring
  obtain ⟨_,u⟩ := S.over_bar (W.plus V) D ha wide
  have g := u.price_le (q _ _) p n
  rw [Body.price,S.bar_mass,Body.price,S.rect_mass,W.span_add V,
    span_mul U (show HasSt (std y) y by trop)] at g
  have m : (S.rect (W.plus V) D).mean f = S.hall.mean f := by
    rw [Body.mean,q.rect_law]; rfl
  rw [m] at g
  rw [q.bar_const ha H D p n]
  apply le_of_mul_le_mul_left _ (D.span_pos S.e.1)
  rw [← mul_assoc,mul_comm _ (span ε w),← mul_assoc,
      mul_comm _ (span ε w + _)]
  exact g
