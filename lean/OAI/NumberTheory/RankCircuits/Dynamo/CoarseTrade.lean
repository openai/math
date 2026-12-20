/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Stationary
public import OAI.NumberTheory.RankCircuits.Flags.Drop

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

open RP

open Crystal.Deck

variable {B : Arena gS} {P : B.Obj}

private theorem track_lift (z : Site → Site → gS.R) (l : Legal z)
    (eq : ∀ v w, z (ival (foot v)) (ival (foot w)) = z v w) :
    ∃ Z : Site → Site → 𝕜, Legal Z ∧ ∀ v w, Tracks (Z v w) (z v w) := by
  obtain ⟨f,h⟩ := (show Legal (fun x : Dynamo.Foot ×ᵢ Dynamo.Foot => z (ival (ifst x)) (ival (isnd x))) by legal).approxRes
  have k v w : f (ipair (foot v) (foot w)) =ₐ[gS.v] (z v w).val := by simpa [eq] using h (ipair (foot v) (foot w))
  exact ⟨fun v w => topS.res' (f (ipair (foot v) (foot w))) (by rtrop [k v w]),
    by legal, fun v w => by unfold Scale.res'; xrtrop [k v w]⟩


section
variable {x y : 𝕜} {a b : gS.R}
private theorem ta (p : Tracks x a) (q : Tracks y b) : Tracks (x+y) (a+b) := by xrtrop
private theorem ts (p : Tracks x a) (q : Tracks y b) : Tracks (x-y) (a-b) := by xrtrop
private theorem tm (p : Tracks x a) (q : Tracks y b) : Tracks (x*y) (a*b) := by xrtrop
private theorem tsq (p : Tracks x a) : Tracks (x^2) (a^2) := by xrtrop
private theorem coarsen_le (p : Tracks x a) (q : Tracks y b) (k : a ≤ b) :
    x ≤ₐ[rQ 199] y := by xrtrop unfold [rQ]
end

private theorem track_weights {f : Pin → 𝕜} {g : Pin → gS.R}
    (t : ∀ i, Tracks (f i) (g i)) (w : Weights) :
    Tracks (w.E f) (w.E g) := by
  have term i (x : ℝˢ) (a : 0 ≤ x) (b : x ≤ 1) :
      Tracks (ρ x * f i) (gS.res x * g i) :=
    tm (by xrtrop) (t i)
  exact ta (ta (term _ _ (by trop) (by trop)) (term _ _ (by trop) (by trop)))
    (term _ _ (by trop) (by trop))

local notation "e" => Zoom.final
local notation "r" => deckDamp

variable {D} {S X : V.Pt} {f g : Fuel}


private theorem coarsen_gap
    (src : D.Session S e r f X)
    (dst : D.Session S e r g X)
    {Z : Site → Site → 𝕜} {y : Site → P.Pt} {v} (t : On v)
    (dy : ∀ w, Tracks ((D.run e r g X v).d (D.run e r g X w)) ((y v).d (y w)))
    {x : P.Pt} (z : ∀ w, Tracks (Z v w) (x.d (y w)))
    (gap :
      gS.res (D.toll e r g X v).val + fid (Zoom.final.dist r v) (fun i => y (Zoom.final.wire v i)) (y v)
        + (y v).d x ^ 2 / 2 ≤
      gS.res (D.toll e r f X v).val + fid (Zoom.final.dist r v) (fun i => y (Zoom.final.wire v i)) x) :
    0 ≤ₐ[rQ 199] D.surplus e r f g X X Z v := by
  have d : Tracks
      ((Zoom.final.dist r v).E (fun i => Z v (Zoom.final.wire v i) ^ 2 -
        (D.run e r g X v).d (D.run e r g X (Zoom.final.wire v i)) ^ 2))
      ((Zoom.final.dist r v).E (fun i => x.d (y (Zoom.final.wire v i)) ^ 2 -
        (y v).d (y (Zoom.final.wire v i)) ^ 2)) :=
    track_weights (fun _ => ts (tsq (z _)) (tsq (dy _))) _

  have m : x.d (y v)^2 ≤ 2 * (gS.res (D.toll e r f X v).val - gS.res (D.toll e r g X v).val)
      + (Zoom.final.dist r v).E (fun i => x.d (y (Zoom.final.wire v i)) ^ 2 -
        (y v).d (y (Zoom.final.wire v i)) ^ 2) := by
    unfold fid at gap
    rw [Pt.d_comm (y v) x] at gap
    atom_sum at gap ⊢
    cash
  have s : Tracks (Z v v ^ 2) (x.d (y v) ^ 2) := by xrtrop [z v]
  unfold surplus
  xrtrop only [d,m,s,src.toll_le t,dst.toll_le t] unfold [rQ]

private theorem coarsen_quad
    {p q a b c d : 𝕜} (x x' y y' : P.Pt) {s : gS.R}
    (t : Tracks p s) (h : x.d x' ≤ s)
    (u : Tracks q (y.d y'))
    (i : Tracks a (x.d y')) (j : Tracks b (x'.d y))
    (k : Tracks c (x.d y)) (l : Tracks d (x'.d y')) :
    a^2 + b^2 ≤ₐ[rQ 199] p^2 + q^2 + 2*c*d := by
  have z : x.d y'^2 + x'.d y^2 ≤ s^2 + y.d y'^2 + 2*x.d y*x'.d y' := by
    xtrop [x.d_quad y x' y',y.d_comm x']
  exact coarsen_le (ta (tsq i) (tsq j)) (ta (ta (tsq t) (tsq u))
    (tm (tm (by xrtrop only) k) l)) z

private theorem lower_precision {Z} (h : D.NetTrade (rQ 199) e r f g X X Z) :
    D.NetTrade (rQ 190) e r f g X X Z where
  reversible := deck_rev
  legal_z := h.legal_z
  quad t u := by trop [h.quad t u]
  triangle t w := by trop [h.triangle t w]
  boundary t i off := by trop [h.boundary t i off]
  local_gap t := by trop [h.local_gap t]

private theorem same_foot {x : Site → P.Pt}
    (dx : ∀ v w, Tracks ((D.run e r f X v).d (D.run e r f X w)) ((x v).d (x w)))
    (v) : x (ival (foot v)) = x v := by
  by_cases t : On v
  · rw [atFoot (Zoom.final_good.mem t)]
  have h := dx (ival (foot v)) v
  rw [D.run_off _ _ _ (mt Zoom.final_good.foot_iff.mp t), D.run_off _ _ _ t,
    Pt.d_self] at h
  exact (Pt.d_eq_zero ..).mp (by xrtrop)

theorem coarse_compare
    (src : D.Session S e r f X)
    (dst : D.Session S e r g X)
    (x y : Site → P.Pt) (lx : Legal x) (ly : Legal y)
    (dx : ∀ v w, Tracks ((D.run e r f X v).d (D.run e r f X w)) ((x v).d (x w)))
    (dy : ∀ v w, Tracks ((D.run e r g X v).d (D.run e r g X w)) ((y v).d (y w)))
    (F : P.Pt → P.Pt) (legalF : Legal F)
    (shortF : ∀ a b, (F a).d (F b) ≤ a.d b)
    (boundary : ∀ v, On v → Zoom.final.mode v = .ignite → ∀ w, ¬ On w →
      ((F (x v)).d (y w)).val ^ 2 +
        2 * ((f.base E).val - (g.base E).val) ≤ₐ[Q 399]
        ((x v).d (x w)).val ^ 2)

    (gap : ∀ v, On v →
      gS.res (D.toll e r g X v).val +
          fid (Zoom.final.dist r v) (fun i => y (Zoom.final.wire v i)) (y v)
          + (y v).d (F (x v)) ^ 2 / 2 ≤
      gS.res (D.toll e r f X v).val +
          fid (Zoom.final.dist r v) (fun i => y (Zoom.final.wire v i)) (F (x v))) :
    D.value e r g X ≤ₐ[rQ 199] D.value e r f X ∧
    (D.value e r f X =ₐ[rQ 190] D.value e r g X →
      ((F (x tip)).d (y tip)).val ≺ₐ[Q 190] 1 ∧
      D.toll e r f X tip =ₐ[rQ 190] D.toll e r g X tip) := by
  obtain ⟨Z,l,z⟩ := track_lift (fun v w => (F (x v)).d (y w)) (by legal)
    (by intro v w; rw [same_foot dx, same_foot dy])
  have h : D.NetTrade (rQ 199) e r f g X X Z := by
    refine ⟨deck_rev',l,?_,?_,?_,?_⟩
    · intro v w _ _
      exact coarsen_quad _ _ _ _ (dx v w) (shortF ..) (dy v w)
        (z v w) (z w v) (z v v) (z w w)
    · intro v _ w
      xrtrop [z v v,z v w,dy v w,(F (x v)).d_triangle (y v) (y w),
        (y v).d_triangle (F (x v)) (y w),(y v).d_comm (F (x v))] unfold [rQ]

    · intro v t i off
      have m : Zoom.final.mode v = .ignite :=
        Classical.byContradiction fun n => off (Zoom.final_good.wire_on t n i)
      rw [spanCost,Template.refund,ite_eq_right off,Template.refund,ite_eq_right off]
      generalize Zoom.final.wire v i = w at off ⊢
      xrtrop [boundary v t m w off,tsq (dx v w),tsq (z v w)] unfold [rebate,rQ]
    intro v t
    exact coarsen_gap src dst t (dy v) (z v) (gap v t)
  refine ⟨h.value_le,?_⟩
  intro eq
  have le : D.value e r f X ≤ₐ[rQ 190] D.value e r g X := by trop
  refine ⟨?_,(lower_precision h).toll le dst on_tip (.inl tip_nonignite)⟩
  xrtrop only [(lower_precision h).close le on_tip,z tip tip] unfold [rQ]

end OAI.NumberTheory.RankCircuits.Harp.Instrument
