module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.EndpointTests

/-!
# Repeated displacement with shear handoffs
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Repeat

open Presentation Circuit Filter Topology Tensor Tensor.Flat Places ShiftedLattice Figure

variable {ι : Type} {s : Season ι} {v : Profile}

open scoped unitInterval

/-! ## Extending aligned triples -/

def part (n : ℕ) : I := ⟨((n:ℝ)+1)⁻¹, inv_nonneg.mpr (by positivity),
  inv_le_one_of_one_le₀ (by simp)⟩

section
open CAT

variable {Z : Type*} [MetricSpace Z] [CAT.Space Z]

/-- A chain of equal straight steps can be prolonged backwards:
it suffices that the first two steps are straight together. -/
lemma link {p k d q : Z} (n : ℕ)
    (h : k = chord p d halfTime)
    (hd : d = chord k q (part n)) :
    k = chord p q (part (n+1)) := by
  -- both sides fixed points of the same strict contraction
  let w := chord p q (part (n+1))
  have hw : w = chord p (chord w q (part n)) halfTime := by
    have e := (chord_convexComb p q (part (n+1)) 1 (part n)).symm
    rw [chord_one] at e
    unfold w
    rw [e, chord_chord_tip]
    congr 1
    ext
    simp [Set.Icc.coe_convexComb, part]
    field_simp
    ring
  have he := dist_chord_tip p d (chord w q (part n)) halfTime
  rw [coe_halfTime, ← hw, ← h, hd] at he
  have he' := dist_chord_le k q w q (part n)
  rw [dist_self, mul_zero] at he'
  change k = w
  apply dist_le_zero.mp
  linarith only [he, he', mul_nonneg (part n).property.1 (dist_nonneg (x := k) (y := w))]

end

variable {X Y : ThermalReg s.thermalScale} [Sound] [Frames] [HasCellAction]

section

def Divides (m : Model s) (u : I) (p k q : Figure s X) : Prop :=
  k.pt m = CAT.chord (p.pt m) (q.pt m) u

namespace Divides
variable {m : Model s} {u : I} {p k q : Figure s X}

omit [Frames] [HasCellAction] in
lemma move (h : Divides m u p k q) (f : Figure s X → Figure s Y)
    (hf : ∀ x y, dist ((f x).pt m) ((f y).pt m) = dist (x.pt m) (y.pt m)) :
    Divides m u (f p) (f k) (f q) := by
  apply CAT.eq_chord
  · rw [hf, hf, h, CAT.dist_chord_left]
  · rw [hf, hf, h, CAT.dist_chord_right]

variable [Basic m]

lemma pad (h : Divides m u p k q) (z : Figure s Y) :
    Divides m u (p.prod z) (k.prod z) (q.prod z) :=
  h.move (·.prod z) (fun _ _ => Basic.dist_prod_right ..)

lemma prepend (h : Divides m u p k q) (z : Figure s Y) :
    Divides m u (z.prod p) (z.prod k) (z.prod q) :=
  h.move z.prod (fun _ _ => Basic.dist_prod_left ..)

lemma relabel (h : Divides m u p k q) (e : ∀ i, X i ≃ Y i) :
    Divides m u (p.relabel e) (k.relabel e) (q.relabel e) :=
  h.move (·.relabel e) (fun _ _ => Basic.dist_relabel ..)

end Divides
end

/-! ## Handoff at a tie -/

section

def regroup (X Y : ThermalReg s.thermalScale) (i : ι) :
    ((X ◇ X) ◇ Y) i ≃ (X ◇ (X ◇ Y)) i := Equiv.prodAssoc ..

def rewire (c : ∀ i, Config (X i)) (Y : ThermalReg s.thermalScale) (i : ι) :
    (X ◇ (X ◇ Y)) i ≃ (X ◇ (X ◇ Y)) i :=
  (regroup X Y i).symm.trans <|
    ((c i).shear.prodCongr (Equiv.refl (Y i))).trans (regroup X Y i)

variable (m : Model s) [Basic m]

lemma shear_assoc (c : ∀ i, Config (X i)) (a d : Figure s X) (z : Figure s Y) :
    ((a.prod (d.prod z)).relabel (rewire c Y)).pt m =
      ((((a.prod d).relabel (fun i => (c i).shear)).prod z).relabel (regroup X Y)).pt m := by
  have ha : (((a.prod d).prod z).relabel (regroup X Y)).pt m = (a.prod (d.prod z)).pt m :=
    Basic.pt_assoc ..
  refine (Basic.relabel_congr ha.symm (rewire c Y)).trans ?_
  let e (i : ι) : ((X ◇ X) ◇ Y) i ≃ ((X ◇ X) ◇ Y) i :=
    (c i).shear.prodCongr (Equiv.refl (Y i))
  have he : (fun i => (regroup X Y i).trans (rewire c Y i)) =
      (fun i => (e i).trans (regroup X Y i)) := by
    funext i
    apply Equiv.ext
    intro u; simp [rewire, e]
  rw [Basic.pt_relabel_trans, he, ← Basic.pt_relabel_trans]
  apply Basic.relabel_congr
  refine (Basic.pt_relabel_prod ..).trans ?_
  exact Basic.prod_congr rfl (Basic.pt_relabel_refl _)

lemma handoff (h : Ridge m) (hX : X.Warm) (c : ∀ i, Config (X i))
    (x y : ℝ) {g : ℝ} (hg : 0 ≤ g) (z : Figure s Y) :
    let a := signed hX c x y
    let d := signed hX c x (y+g)
    let p := (signed hX c (x+g) (y+g)).prod z
    let k := (signed hX c (x+g) (y+g+g)).prod z
    ((d.prod p).relabel (rewire c Y)).pt m = (d.prod p).pt m ∧
    Divides m CAT.halfTime (a.prod p) (d.prod p) ((d.prod k).relabel (rewire c Y)) := by
  have hx : x ≤ x + g := by linarith
  dsimp only
  constructor
  · rw [shear_assoc]
    have ht := h.tie hX c hx (y+g)
    refine (Basic.relabel_congr (Basic.prod_congr ht.symm (Eq.refl (z.pt m))) _).trans ?_
    exact Basic.pt_assoc ..
  · have hc : Divides m CAT.halfTime
        (west hX c x (x+g) y (y+g))
        (west hX c x (x+g) (y+g) (y+g))
        (east hX c x (x+g) (y+g+g) (y+g)) := by
      have e := h.chord_chart hX c hx hx y (y+g) (y+g+g) (y+g) CAT.halfTime
      have rs w : ray w w CAT.halfTime = w := by unfold ray; ring
      have ry : ray y (y+g+g) CAT.halfTime = y+g := by
        rw [ray, CAT.coe_halfTime]; ring
      rw [h.toStraight.toTie.chart_east hX c hx (show y+g ≤ y+g+g by linarith),
        rs, rs, rs, ry, chart, ite_eq_left (show y ≤ y+g by linarith), chart, ite_eq_left le_rfl] at e
      exact e.symm
    have h' := (hc.pad z).relabel (regroup X Y)
    unfold Divides east west regroup at h'
    rw [Basic.pt_assoc, Basic.pt_assoc] at h'
    rw [Divides, shear_assoc]
    exact h'

end

/-! ## Keeping endpoint distance under control -/

section

/-- Keep two figures centered and keep track of their squared distance. -/
structure Near (m : Model s) (a b : Figure s X) (d : ℝ) : Prop where
  left : Core m a
  right : Core m b
  cost : dist (a.pt m) (b.pt m) ^ 2 = d

namespace Near

variable {m : Model s} [Basic m] {a b : Figure s X} {d : ℝ}

lemma relabel (h : Near m a b d) (e : ∀ i, X i ≃ Y i) :
    Near m (a.relabel e) (b.relabel e) d :=
  ⟨h.left.relabel _, h.right.relabel _, by rw [Basic.dist_relabel, h.cost]⟩

lemma prod {a' b' : Figure s Y} {d' : ℝ} (h : Near m a b d) (k : Near m a' b' d') :
    Near m (a.prod a') (b.prod b') (d+d') :=
  ⟨h.left.prod k.left, h.right.prod k.right, by
    rw [h.left.dist_prod_sq h.right k.left k.right, h.cost, k.cost]⟩

lemma step (h : Ridge m) (hX : X.Warm) (c : ∀ i, Config (X i)) (x y : ℝ) :
    Near m (signed hX c x y) (Figure.wire hX x) (X.rate/2 * (y-x)^2) := by
  refine ⟨h.signed_core .., (h.signed_core ..).congr (Basic.pt_signed_diag hX c _), ?_⟩
  rw [← Basic.pt_signed_diag hX c, h.dist_signed_sq, sub_self]
  ring

end Near
end

/-! ## Induction -/

namespace Game

/-- Repeating the step n+1 times. The train will run:
* from a product of the step's source with a fixed tail z;
* through the product of its target with z (on the cold chord);
* to a point q.

Total deficit thus accumulates. Moreover we carry along a
matched pair of stamps p', q', close to start and finish. -/
lemma train (t : Game s v) (hX : X.Warm) (c : ∀ i, Config (X i)) (x y : ℝ)
    {g : ℝ} (hg : 0 ≤ g) (r : ℝ) (n : ℕ) :
    let a := signed hX c x y
    let d := signed hX c x (y+g)
    ∃ (Y : ThermalReg s.thermalScale) (z : Figure s Y) (q p' q' : Figure s (X ◇ Y)),
      (X ◇ Y).Warm ∧ (X ◇ Y).rate = (n+1:ℝ)*X.rate ∧
      Divides t.cold (part n) (a.prod z) (d.prod z) q ∧
      (n+1:ℝ)*t.loss a d r ≤ t.loss (a.prod z) q ((n+1:ℝ)*r) ∧
      Stamped p' q' ∧
      Near t.cold (a.prod z) p' ((n+1:ℝ)*(X.rate/2 * (y-x)^2)) ∧
      Near t.cold q q' ((n+1:ℝ)*(X.rate/2 * (y+g-x)^2)) := by
  have := t.basic_cold
  induction n generalizing x y with
  | zero =>
    intro a d
    let z : Figure s unitR := Figure.wire ThermalReg.warm_unit 0
    have hz : Core t.cold z := Core.of_origin (Basic.pt_wire_zero _)
    have zz : Near t.cold z z 0 := ⟨hz,hz,by simp⟩
    refine ⟨_, z, d.prod z, _, _, hX.pair ThermalReg.warm_unit, ?_, ?_, ?_,
      (Stamped.wire hX x).prod (Stamped.wire ThermalReg.warm_unit 0), ?_, ?_⟩
    · rw [(hX.hasRate.pair ThermalReg.hasRate_unit).rate]; simp
    · rw [Divides, show part 0 = 1 by ext; norm_num [part], CAT.chord_one]
    · rw [loss_prod_right]; simp
    · simpa using (Near.step t.ridge hX c x y).prod zz
    · simpa using (Near.step t.ridge hX c x (y+g)).prod zz
  | succ n ih =>
    obtain ⟨Y,z,u,p',q',hw,hr,hd,hl,hs,hp,hq⟩ := ih (x+g) (y+g)
    intro a d
    let w := Figure.wire hX x
    let p := (signed hX c (x+g) (y+g)).prod z
    let e := rewire c Y
    let N := (n.succ+1:ℝ)
    let q := (d.prod u).relabel e
    obtain ⟨ht,hmid⟩ := handoff t.cold t.ridge hX c x y hg z

    -- straightness
    have hlink : Divides t.cold (part (n+1)) (a.prod p) (d.prod p) q := by
      refine link n hmid ?_
      have hk := (hd.prepend d).relabel e
      unfold Divides at hk
      rwa [ht] at hk

    refine ⟨_, p, q, w.prod p', (w.prod q').relabel e, hX.pair hw, ?_, hlink, ?_,
      ((Stamped.wire hX x).prod hs).relabel_right e, ?_, ?_⟩
    · rw [(hX.hasRate.pair hw.hasRate).rate, hr]
      push_cast
      ring
    · -- loss bound
      have hsc : (part (n+1):ℝ)*(N*r) = r :=
        inv_mul_cancel_left₀ (show N ≠ 0 from by unfold N; positivity) _
      have hrem : (1-(part (n+1):ℝ))*(N*r) = (n+1:ℝ)*r := by
        rw [sub_mul, hsc]
        unfold N
        push_cast
        ring
      have hrewire (s') : t.loss (d.prod p) q s' = t.loss p u s' :=
        calc
          _ = t.loss ((d.prod p).relabel e) ((d.prod u).relabel e) s' :=
            t.loss_congr ht.symm rfl s'
          _ = _ := by rw [loss_relabel, loss_prod_left]
      refine le_trans ?_ (t.loss_chain hlink (N*r))
      rw [hsc, hrem, hrewire, loss_prod_right]
      rw [loss_slide] at hl
      refine le_trans ?_ (add_le_add le_rfl hl)
      push_cast
      exact le_of_eq (by ring)
    · convert (Near.step t.ridge hX c x y).prod hp using 1
      push_cast
      ring
    · convert ((Near.step t.ridge hX c x (y+g)).prod hq).relabel e using 1
      push_cast
      ring

/-- Deficit vanishes in a single ascending step. -/
lemma no_loss [VolumeComparison.DeviationBound] (t : Game s v) (hX : X.Warm) (c : ∀ i, Config (X i)) (x y : ℝ)
    {g : ℝ} (hg : 0 ≤ g) (r : ℝ) :
    t.loss (signed hX c x y) (signed hX c x (y+g)) r = 0 := by
  refine le_antisymm ?_ (t.loss_nonneg ..)
  by_contra! h
  -- Choose a train long enough to swamp the square-root slack.
  have ht : Tendsto (fun n : ℕ => Real.sqrt (n+1:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  obtain ⟨n,hn⟩ := ((ht.atTop_mul_const h).eventually (eventually_gt_atTop (
    2000000 * (1 + X.rate) +
    2 * (Real.sqrt (X.rate/2 * (y-x)^2) + Real.sqrt (X.rate/2 * (y+g-x)^2))))).exists
  obtain ⟨Y,z,q,p',q',hw,hr,-,hl,hs,hp,hq⟩ := t.train hX c x y hg r n
  have pos : 0 < Real.sqrt (n+1:ℝ) := by positivity
  have H := hl.trans ((t.loss_bound ..).trans (add_le_add (t.bridge hw hs _ pos) le_rfl))
  have nn : 0 ≤ (n+1:ℝ) := by positivity
  have cost {a b : Figure s (X ◇ Y)} {d : ℝ} (k : Near t.cold a b ((n+1:ℝ)*d)) :
      dist (a.pt t.cold) (b.pt t.cold) = Real.sqrt (n+1:ℝ) * Real.sqrt d := by
    rw [← Real.sqrt_mul nn, ← k.cost, Real.sqrt_sq dist_nonneg]
  have adj : (X ◇ Y).rate / Real.sqrt (n+1:ℝ) = Real.sqrt (n+1:ℝ) * X.rate := by
    rw [hr, div_eq_iff pos.ne', mul_right_comm (Real.sqrt _), ← sq, Real.sq_sqrt nn]
  rw [cost hp, cost hq, adj] at H
  have hc := mul_lt_mul_of_pos_left hn pos
  rw [← mul_assoc _ _ (t.loss ..), ← sq, Real.sq_sqrt nn] at hc
  exact (hc.trans_le H).ne (by ring)

/-- Either orientation. -/
lemma no_loss' [VolumeComparison.DeviationBound] (t : Game s v) (hX : X.Warm) (c : ∀ i, Config (X i))
    (x y y' r : ℝ) :
    t.loss (signed hX c x y) (signed hX c x y') r = 0 := by
  rcases le_total y y' with a | a
  · simpa using t.no_loss hX c x y (sub_nonneg.mpr a) r
  · rw [loss_reflect]
    simpa using t.no_loss hX c x y' (sub_nonneg.mpr a) (-r)

end Game

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Repeat

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Repeat

theorem of_estimates [VolumeComparison.DeviationBound] : Agreement where
  agrees hv hc t _ b _ hX c x y y' r := by
    let game : Game _ _ := ⟨t, hv, hc, _, b⟩
    have k := game.agreement (game.no_loss' hX c x y y' r)
    exact k

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Repeat
