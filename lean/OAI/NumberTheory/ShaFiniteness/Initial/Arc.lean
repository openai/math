module
public import OAI.NumberTheory.ShaFiniteness.Initial.Digit

/-!
# Arc test
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Growth HX
set_option synthInstance.maxSize 4096


namespace RC.Heat.Link
variable {G : Scale} {κ : HX.Sig G} {H : HX G κ} [H.Rolls]
variable {B : G.R} {D : Stage} {M : D.Motion} [D.Strict]
variable {read : ∀ X : H.Obj, X.Sub → X.Sub → G.R}
  {P : Heat H B read M}
  {X Y Z : H.Obj} {x y z : Tower M}

theorem rollTest (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)
    {d e : G.R} {r s : ℝ}
    (hd : HasSt d r) (he : HasSt e s) (hr : 0 ≤ r) (hs : 0 ≤ s)
    {f : X ⟶ₕ Y} {g : X ⟶ₕ Z}
    (h : f.preimage (Y.rollIm d) ≤ g.preimage (Z.rollIm e))
    {a} (ha : a ∈ l.base) (hfa : l.map m f a ∈ m.base.down r) :
    l.map n g a ∈ n.base.down s := by
  have b := brief_rollIm Y hd.bdd
  have c := brief_rollIm Z he.bdd
  rw [← m.lat_rollIm hd hr] at hfa
  rw [← n.lat_rollIm he hs]
  exact ((l.mem_preimage n g c a).mp
    (l.lat_le (b.preimage f) h ((l.mem_preimage m f b a).mpr ⟨ha,hfa⟩))).2

end RC.Heat.Link

namespace Init
open OAI.NumberTheory.RankCircuits.Square
open Play (lip)

variable {u : Cutting}

theorem tile_hot_base (u : Cutting) (s : Stamp) (v) :
    ((u.tile s).hot v).base = (u.plate s).base v :=
  ((u.tile s).link 0).base v

namespace Splice
variable {v : FinPlace u.d.K} {d n w} (s : Splice u v.1 d n w)

def orb (a b : ℝ) :=
  (s.X.link.hot v).map (s.X.link.hot v) (u.z.arc (std v.1) s.x (std a) (std b))

theorem arc (t : Stamp) {r : ℝ} (hr : 0 ≤ r)
    (h : d + r * t.b < t.t * Real.log v.1.val)
    {c} (hc : c ∈ s.Z.B.base v) (k : s.Z.ey t v c ∈ ((u.plate t).base v).down r) :
    s.orb t.a t.b (s.cut c) ∈ (s.X.B.base v).down r := by
  have bound : s.x + std r * (lip t).b ≤ (lip t).t * HPrime.log (std v.1) := by
    rw [Play.lip_b,Play.lip_t,Play.lip_log]
    exact le_of_not_gt (fun g => ((s.cost.add ((HasSt.of_std r).mul (HasSt.of_std t.b))).lt
      ((HasSt.of_std _).mul (HasSt.of_std _))).mp h (.of_le g.le))
  have g := u.z.ey_prefix_eq (u.lip_live t) (u.has v.1) s.Z.width s.X.width s.le
    (e := s.e) (by rw [s.fare]; exact .refl _) (h := std r) (by trop) (.of_le bound)
  rw [Scale.res_std, Play.lip_a, Play.lip_b] at g
  rw [orb, cut, ← Tower.Hom.comp_apply, ← RC.Heat.Link.map_comp, ← s.X.link.base]
  rw [← s.Z.link.base] at hc
  rw [Strip.ey, ← tile_hot_base] at k
  refine RC.Heat.Link.rollTest _ _ _ (.ofReal _ _) (.ofReal _ _) hr hr ?_ hc k
  rw [← g]
  exact Hom.preimage_mono _ le_sup_right

theorem ends (a : ℝ) (ha : 0 < a) :
    s.orb a a = 0 ∧ s.orb a (a*v.1.val) = (s.X.B.loc v).id := by
  have g := u.z.arc_on (u.has v.1) s.X.width (a := std a) (by standardize; exact ha)
  have e : std (a*v.1.val) = std a * HPrime.num (std v.1) := by standardize; rfl
  rw [orb, orb, g.left, e, g.right, RC.Heat.Link.map_zero, RC.Heat.Link.map_id]
  exact ⟨rfl,rfl⟩

theorem diff {a b c : ℝ} (h : 0 < a) (i : a ≤ b) (j : b ≤ c) (k : c ≤ a*v.1.val) (x) :
    s.orb a c x - s.orb a b x = s.orb b c x := by
  have g := u.z.arc_step (u.has v.1) s.X.width (a := std a) (b := std b) (c := std c)
    (by standardize; exact h) (by standardize; exact i)
    (by standardize; exact j) (by standardize; exact k)
  rw [orb, orb, orb, ← g, RadialView.slice, RC.Heat.Link.map_sub]
  rfl

end OAI.NumberTheory.ShaFiniteness.Init.Splice
