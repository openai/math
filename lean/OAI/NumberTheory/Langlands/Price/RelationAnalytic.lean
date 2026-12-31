module

public import OAI.NumberTheory.Langlands.Price.RelationAPI
import OAI.NumberTheory.Langlands.Price.PairBound
import OAI.NumberTheory.Langlands.Price.VertexQuiver
import OAI.NumberTheory.Langlands.Price.NoCap
import OAI.NumberTheory.Langlands.Price.HoloFinite
import OAI.NumberTheory.Langlands.Price.Continuation
import OAI.NumberTheory.Langlands.Price.Scale
import OAI.NumberTheory.Langlands.Price.Regular

/-!
# Analytic part of the pairing relation principle

From a small-disk test for zero defect, we prove maximum principles
for general defects. We work with the defect truncated by an arbitrary
lower bound, giving a real-valued function as soon as there is a bound.
Rephase holomorphically according to the viscosity test.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Set Filter Metric Topology

universe u

variable {C D : TriCat.{0}} {A : TriCat.{u}} {F : C ⥤ A} {G : D ⥤ A}

-- The small disk criterion needed; a base on the boundary suffices.
@[expose] public def PairDisk (F : C ⥤ A) (G : D ⥤ A) : Prop :=
  ∀ ⦃p : ℂ → Price C⦄ ⦃q : ℂ → Price D⦄ ⦃z : ℂ⦄ ⦃r : ℝ⦄,
  0 < r → HoloOn p (closedBall z r) → HoloOn q (closedBall z r) →
  (∀ w ∈ sphere z r, (p w).PairBound (q w) F G 0) →
  ∀ y ∈ sphere z r, (p y).Complete → (q y).Complete → (p y).PairNull (q y) F G →
  (∀ w ∈ closedBall z r, (p y).Close (p w) (1/4)) →
  (∀ w ∈ closedBall z r, (q y).Close (q w) (1/4)) →
  (p z).PairBound (q z) F G 0

namespace PairDisk

variable {p : ℂ → Price C} {q : ℂ → Price D} {s : Set ℂ}

private structure Scene (p : ℂ → Price C) (q : ℂ → Price D) (s : Set ℂ)
    (F : C ⥤ A) (G : D ⥤ A) : Prop where
  exact : TriCat.Exact F
  hp : HoloOn p s
  hq : HoloOn q s
  valid : ∀ z ∈ s, (p z).Complete ∧ (q z).Complete ∧ (p z).PairNull (q z) F G
  bdd : ∀ z ∈ s, ∃ a, (p z).PairBound (q z) F G a

private lemma move {P P' : Price C} {Q Q' : Price D} {a b c : ℝ}
    (h : P.PairBound Q F G a) (i : P.Close P' b) (j : Q.Close Q' c) :
    P'.PairBound Q' F G (a+b+c) :=
  fun _ _ _ x y => h (i.symm.disp.high x) (Q.low_mono (j.symm.disp.low y) (by linarith))

private lemma scene (ex : TriCat.Exact F)
    (con : IsPreconnected s)
    (hp : HoloOn p s) (hq : HoloOn q s)
    (ok : ∃ z ∈ s, (p z).Complete ∧ (q z).Complete ∧ (p z).PairNull (q z) F G)
    (b : ∃ z ∈ s, ∃ a, (p z).PairBound (q z) F G a) :
    Scene p q s F G := by
  refine ⟨ex,hp,hq,fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨z,hz,u,v,n⟩ := ok
    obtain ⟨_,i⟩ := exists_close con hp.continuousOn hz hw
    obtain ⟨_,j⟩ := exists_close con hq.continuousOn hz hw
    exact ⟨u.of_close i, v.of_close j, n.pre i.symm.mapBounded j.symm.mapBounded⟩
  · obtain ⟨z,hz,_,k⟩ := b
    obtain ⟨_,i⟩ := exists_close con hp.continuousOn hz hw
    obtain ⟨_,j⟩ := exists_close con hq.continuousOn hz hw
    exact ⟨_,move k i j⟩

private structure Defect (p : ℂ → Price C) (q : ℂ → Price D) (s : Set ℂ)
    (F : C ⥤ A) (G : D ⥤ A) (d : ℝ) (f : ℂ → ℝ) : Prop extends Scene p q s F G where
  lower : ∀ z ∈ s, d ≤ f z
  bound : ∀ z ∈ s, (p z).PairBound (q z) F G (f z)
  least : ∀ z ∈ s, ∀ a, d ≤ a → (p z).PairBound (q z) F G a → f z ≤ a

private lemma defect (h : Scene p q s F G) (d : ℝ) :
    ∃ f, Defect p q s F G d f := by
  let T z := {a | d ≤ a ∧ (p z).PairBound (q z) F G a}
  have b z : BddBelow (T z) := ⟨d, fun _ k => k.1⟩
  have n z (hz : z ∈ s) : (T z).Nonempty := by
    obtain ⟨a,k⟩ := h.bdd z hz
    exact ⟨max d a, le_max_left .., k.mono (le_max_right ..)⟩
  refine ⟨fun z => sInf (T z), h, fun z hz => le_csInf (n z hz) (fun _ k => k.1),
    fun z hz => ?_, fun z _ _ a k => csInf_le (b z) ⟨a,k⟩⟩
  obtain ⟨cp,_,nu⟩ := h.valid z hz
  refine nu.bound cp.regular h.exact fun c l => ?_
  obtain ⟨a,⟨_,k⟩,lt⟩ := exists_lt_of_csInf_lt (n z hz) l
  exact k.mono lt.le

variable {f : ℂ → ℝ} {d : ℝ}

private lemma cont (h : Defect p q s F G d f) : ContinuousOn f s := by
  intro z hz
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε e
  have r : 0 < ε/3 := by positivity
  filter_upwards [self_mem_nhdsWithin,
      (h.hp.continuousOn z hz).eventually ((p z).eventually_close r),
      (h.hq.continuousOn z hz).eventually ((q z).eventually_close r)] with w hw i j
  have u := h.least w hw _ (by linarith [h.lower z hz]) (move (h.bound z hz) i j)
  have v := h.least z hz _ (by linarith [h.lower w hw]) (move (h.bound w hw) i.symm j.symm)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

private lemma shiftBound (P : Price C) (Q : Price D) (k a : ℝ) :
    P.PairBound (Q.scale k a) F G 0 ↔ P.PairBound Q F G a := by
  simp only [PairBound, scale_low, sub_zero]

open scoped Real

private def tilt (q : ℂ → Price D) (g : ℂ → ℂ) (c : ℝ) (z : ℂ) : Price D :=
  (q z).scale (Real.exp (-π * (g z).im)) ((g z).re - c)

private lemma holo_tilt (hq : HoloOn q s) {g : ℂ → ℂ}
    (dg : DifferentiableOn ℂ g s) (c : ℝ) : HoloOn (tilt q g c) s := by
  have eq z : (tilt q g c z).Z =
      Complex.exp (π * Complex.I * (g z - c)) • (q z).Z := by
    funext X
    rw [tilt, (q z).scale_Z (Real.exp_pos _), ray, Complex.ofReal_exp, ← Complex.exp_add,
      Pi.smul_apply,smul_eq_mul]
    congr 2
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im]
  constructor
  · intro z hz
    have dc := (dg z hz).continuousWithinAt
    exact tendsto_scale (hq.continuousOn z hz)
      (continuousWithinAt_const.mul (Complex.continuous_im.continuousAt.comp_continuousWithinAt dc) |>.rexp)
      ((Complex.continuous_re.continuousAt.comp_continuousWithinAt dc).sub continuousWithinAt_const) (Real.exp_pos _)
  · intro X
    simp_rw [eq, Pi.smul_apply, smul_eq_mul]
    exact (((dg.sub_const _).const_mul _).cexp).mul (hq.differentiableOn X)
  · intro z hz
    obtain ⟨V,fin,e⟩ := hq.finite z hz
    refine ⟨V,fin,?_⟩
    filter_upwards [e] with w ew
    rw [eq]
    exact V.smul_mem _ ew

private lemma noCap (pd : PairDisk F G)
    (h : Defect p q s F G d f) (z) (hz : z ∈ interior s) : NoCap f z := by
  intro g δ δp eq gap
  -- neighborhood of touching
  let u := s ∩ {w | DifferentiableAt ℂ g w ∧ f w ≤ (g w).re - δ * dist w z ^ 2}
  have us : u ⊆ s := inter_subset_left
  have un : u ∈ 𝓝 z := inter_mem (mem_interior_iff_mem_nhds.mp hz) gap
  have zu := mem_of_mem_nhds un
  have dg : DifferentiableOn ℂ g u := fun _ hw => hw.2.1.differentiableWithinAt
  have ht := holo_tilt (h.hq.mono us) dg
  have a : (0 : ℝ) < 1/8 := by norm_num
  have cp := (((h.hp.mono us).continuousOn z zu).continuousAt un).eventually
    ((p z).eventually_close a)
  have ct := (((ht 0).continuousOn z zu).continuousAt un).eventually
    ((tilt q g 0 z).eventually_close a)
  obtain ⟨r,rp,close⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem un (cp.and ct))
  have sub : closedBall z r ⊆ u := fun _ hw => (close hw).1
  obtain ⟨y,hy⟩ : (sphere z r).Nonempty := NormedSpace.sphere_nonempty.mpr rp.le
  have cy := sphere_subset_closedBall hy
  obtain ⟨pc,qc,n⟩ := h.valid y (us (sub cy))
  let c := δ * r^2

  have edge w (hw : w ∈ sphere z r) : f w ≤ (g w).re - c := by
    have l := (sub (sphere_subset_closedBall hw)).2.2
    rwa [mem_sphere.mp hw] at l
  have result : (p z).PairBound (tilt q g c z) F G 0 := by
    refine pd rp (h.hp.mono (sub.trans us)) ((ht c).mono sub) ?_ y hy pc
      (qc.scale (Real.exp_pos _) _) ?_ ?_ ?_
    · intro w hw
      exact (shiftBound ..).mpr ((h.bound w (us (sub (sphere_subset_closedBall hw)))).mono
        (edge w hw))
    · refine n.pre (MapBounded.refl _) (M := 𝟭 D) ?_
      generalize hv : tilt q g c y = V
      let k := Real.exp (-π * (g y).im)
      let r' := (g y).re - c
      have v : V = (q y).scale k r' := hv.symm
      have kp : 0 < k := Real.exp_pos _
      have j : V.scale k⁻¹ (-r') = q y := by rw [v, (q y).scale_inv kp]
      rw [← j]
      exact V.mapBounded_scale (inv_pos.mpr kp) _
    · exact fun w hw => ((close cy).2.1.symm.trans (close hw).2.1).mono (by norm_num)
    · intro w hw
      have e x : tilt q g c x = (tilt q g 0 x).scale 1 (-c) := by
        simp only [tilt, scale_scale _ (Real.exp_pos _) one_pos, mul_one, add_zero, neg_zero, sub_eq_add_neg]
      rw [e y,e w]
      exact (((close cy).2.2.symm.trans (close hw).2.2).mono (by norm_num)).scale one_pos _
  -- truncation floor via the ordinary maximum principle
  have floor : d ≤ (g z).re - c := by
    have v := disk_re (g := fun w => d - (g w - c)) rp
      (((dg.mono sub).sub_const _).const_sub _) (by
        intro w hw
        simpa using (h.lower w (us (sub (sphere_subset_closedBall hw)))).trans (edge w hw))
    simpa using v
  have key := h.least z (us zu) _ floor ((shiftBound ..).mp result)
  linarith [show 0 < c by unfold c; positivity]

public lemma propagate (pd : PairDisk F G) (ex : TriCat.Exact F)
    (p : ℂ → Price C) (q : ℂ → Price D) :
    Propagation p q (fun z => (p z).PairNull (q z) F G)
      (fun z => (p z).PairBound (q z) F G) where
  disk := by
    intro z r d rp hp hq ok edge w hw
    obtain ⟨y,hy⟩ : (sphere z r).Nonempty := NormedSpace.sphere_nonempty.mpr rp.le
    obtain ⟨f,h⟩ := defect (scene ex (convex_closedBall ..).isPreconnected hp hq ok
      ⟨y, sphere_subset_closedBall hy, d, edge y hy⟩) d
    refine (h.bound w hw).mono (NoCap.max_const (noCap pd h) (isCompact_closedBall ..)
      (cont h) ?_ hw)
    rw [frontier_closedBall z rp.ne']
    exact fun x hx => h.least x (sphere_subset_closedBall hx) d le_rfl (edge x hx)
  halfPlane := by
    intro d hp hq ok b edge z hz
    obtain ⟨M,b⟩ := b
    obtain ⟨S,count,edge⟩ := edge
    have op : IsOpen uhp := isOpen_lt continuous_const Complex.continuous_im
    have con : Convex ℝ uhp := convex_halfSpace_gt Complex.imLm.isLinear 0
    obtain ⟨f,h⟩ := defect (scene ex con.isPreconnected hp hq ok ⟨z,hz,M,b z hz⟩) d
    have cap := noCap pd h
    rw [op.interior_eq] at cap
    refine (h.bound z hz).mono (NoCap.halfPlane (M := max M d) rfl (cont h) cap ?_ count ?_ hz)
    · exact fun w hw => h.least w hw _ (le_max_right ..) ((b w hw).mono (le_max_left ..))
    · intro x n a gt
      filter_upwards [self_mem_nhdsWithin, edge x n a gt] with w hw bw
      exact h.least w hw a gt.le bw

end PairDisk

variable {p : ℂ → Price C} {q : ℂ → Price D}
    {c c' : ℂ → Prop} {goal : ℂ → ℝ → Prop}

private lemma Propagation.weaken' (h : Propagation p q c goal)
    (m : ∀ z, (p z).Complete → (q z).Complete → c' z → c z) :
    Propagation p q c' goal := by
  have transfer {s : Set ℂ}
      (a : ∃ z ∈ s, (p z).Complete ∧ (q z).Complete ∧ c' z) :
      ∃ z ∈ s, (p z).Complete ∧ (q z).Complete ∧ c z := by
    obtain ⟨z,hz,x,y,t⟩ := a
    exact ⟨z,hz,x,y,m z x y t⟩
  exact ⟨fun _ _ _ rp hp hq u => h.disk rp hp hq (transfer u),
    fun _ hp hq u => h.halfPlane hp hq (transfer u)⟩

private lemma prop_swap (h : Propagation p q c goal) :
    Propagation q p c goal := by
  have transfer {s : Set ℂ}
      (a : ∃ z ∈ s, (q z).Complete ∧ (p z).Complete ∧ c z) :
      ∃ z ∈ s, (p z).Complete ∧ (q z).Complete ∧ c z := by
    obtain ⟨z,hz,x,y,t⟩ := a
    exact ⟨z,hz,y,x,t⟩
  exact ⟨fun _ _ _ rp hp hq u => h.disk rp hq hp (transfer u),
    fun _ hp hq u => h.halfPlane hq hp (transfer u)⟩

public theorem relation_of_pair (pair : PairPropagation.{0}) (big : PairPropagation.{1}) :
    RelationAPI where
  pair := pair
  big := big
  high {C D} _ _ p q F := by
    have h := pair p q F D.eta
    rw [D.eta_h] at h
    rw [show (fun z => (p z).SendsHigh (q z) F.h) =
        (fun z => (p z).PairBound (q z) F.h (𝟭 _)) from
      funext fun _ => funext fun _ => propext (sendsHigh_iff_pairBound _)]
    exact h.weaken' fun _ _ cq m => cq.pairNull.pre m (MapBounded.refl _)
  low {C D} _ _ p q F := by
    have h := pair q p D.eta F
    rw [D.eta_h] at h
    rw [show (fun z => (p z).SendsLow (q z) F.h) =
        (fun z => (q z).PairBound (p z) (𝟭 _) F.h) from
      funext fun _ => funext fun _ => propext (sendsLow_iff_pairBound _)]
    exact (prop_swap h).weaken' fun _ _ cq m => cq.pairNull.pre (MapBounded.refl _) m

end OAI.NumberTheory.Langlands.Price
