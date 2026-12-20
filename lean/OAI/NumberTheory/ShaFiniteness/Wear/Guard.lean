module
public import OAI.NumberTheory.ShaFiniteness.Wear.Sleeve
public import OAI.NumberTheory.ShaFiniteness.Wear.Twist
import OAI.NumberTheory.EllipticRank.Shield.Main

/-!
# Station comparison by upstream Wear
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Play
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

open Shield

section
variable {z : Plates true} [Pages z] [HIdx z.L] (t : Deck z)

omit [Pages z] [HIdx z.L] in
private theorem branch_one (x : z.branch) : x * 1 = 1 * x := by standardize; funext σ; simp

omit [Pages z] [HIdx z.L] in
private theorem mat_one (x : z.mat) : x * 1 = 1 * x := by standardize; simp

private theorem pivot : t.Pivot t.spin 1 where
  flies := t.flies_spin ..
  integral := z.ok_one.integralAt _
  cross := by rw [z.vert_one]; exact branch_one _
  bij := by
    rw [Deck.vert,z.verY_one t.live t.has z.valid_sep]
    exact (1 : t.Sep.Aut).bijective
  encode := mat_one _
  mask _ := mat_one _

private abbrev pushed := t.br (t.spin * z.vert (z.front t.E))

private theorem pushed_eq : pushed t = (t.br t.spin).comp t.encode :=
  z.brY_mul t.live t.has z.valid_sep z.valid_sep z.valid_sep (t.flies_spin ..) (t.flies ..)

private theorem pushed_injective : (pushed t).Injective := by
  rw [pushed_eq]
  exact (t.gw_bij t.live).1.comp (t.E_bij t.live z.valid_sep).1

private theorem pushed_le (h : Shield.Wear z) {lo hi V W} (k : t.Sleeve lo hi V W) :
    ((pushed t).image W).leak t.C.range ≤ V.leak t.C.range := by
  rw [pushed_eq,Hom.image_comp]
  exact (h t _ 1 (pivot t) _ _ _ _ k).trans_eq (t.encode_leak V)

end

theorem guarded (u : Play) : u.Guarded := by
  intro s p ι _ g lo hi k
  have e : u.tint s p (g.G 0) = pushed (u.deck g s p) := by
    rw [tint,playY,u.pal_twist]
    rfl
  have i : (u.tint s p (g.G 0)).Injective := by
    rw [e]; exact pushed_injective _
  rw [faded,faded,←u.paint_image s p (g.Ggood 0) i,e]
  exact pushed_le (u.deck g s p) (wear u.history) (u.sleeve g p lo hi k)

end OAI.NumberTheory.ShaFiniteness.Init.Play
