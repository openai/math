module

public import OAI.NumberTheory.Langlands.Tensor.Branching.Twist
public import OAI.NumberTheory.Langlands.Tensor.Branching.Round
public import OAI.NumberTheory.Langlands.Tensor.Branching.Page
public import OAI.NumberTheory.Langlands.Tensor.Branching.Cube
public import OAI.NumberTheory.Langlands.Tensor.CurvatureExtensionAPI
public import OAI.NumberTheory.Langlands.Tensor.CurvatureAPI
public import OAI.NumberTheory.Langlands.Tensor.PlacementAPI
public import OAI.NumberTheory.Langlands.Tensor.WidthAPI

import OAI.NumberTheory.Langlands.Tensor.Branching.Reservoir.Supports.Legs
import OAI.NumberTheory.Langlands.Tensor.Branching.Reservoir.Harvest
import OAI.NumberTheory.Langlands.Tensor.Branching.Rigidity
import OAI.NumberTheory.Langlands.Tensor.Branching.FullWires
import OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw.Product

/-!
# One branching step

Global prices on X times arbitrarily large Euclidean space supply
a global price on X times a pair of pages. Exact gaps are preserved,
and also budgets with defective local metrics.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Branching

open Classical Finset

variable {K X : Type} [Field K] [PseudoMetricSpace X]

/-- A successful global price (still allowing defective local metrics). -/
public structure Successful [SMul ℝ X]
    (P : Round K → Prop) (p : Price X K) : Prop where
  metric : p.MetricLaw .trivial
  homogeneous : p.Homogeneous
  budget : ∀ R, P R → R.Budget p

namespace Step

variable [Zero X] [MulAction ℝ X]

public abbrev J := {n : ℕ // 0 < n}
private instance : Nonempty J := ⟨⟨1,by decide⟩⟩
public abbrev Y (X : Type) (j : J) := Box X (Space j.val)

@[expose] public def send (j : J) (i : Vertex j.val) (x : Book X) : Y X j :=
  WithLp.toLp 2 (x.fst, x.snd.coord • dir i)

variable (X) in
@[expose] public def sendFold (j : J) : Fold (Vertex j.val) (Book X) (Y X j) :=
  ⟨fun x => x.snd.which, send j, 0⟩

omit [Zero X] [MulAction ℝ X] in
private theorem send_dist (j : J) (i : Vertex j.val) (x y : Book X)
    (h : x.snd.which = y.snd.which) :
    dist (send j i x) (send j i y) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [box_sq, box_sq, Page.dist_eq, ite_eq_left h]
  change dist x.fst y.fst ^ 2 + dist (x.snd.coord • dir i) (y.snd.coord • dir i) ^ 2 = _
  rw [dist_eq_norm,←sub_smul,norm_smul,norm_dir j.property,Real.norm_eq_abs,mul_one]

omit [MulAction ℝ X] in
private theorem send_zero_dist (j : J) (i : Vertex j.val) (x : Book X) :
    dist 0 (send j i x) = dist x 0 := by
  rw [dist_comm 0]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [box_sq,box_sq,Page.dist_eq]
  change dist x.fst 0 ^ 2 + dist (x.snd.coord • dir i) 0 ^ 2 = dist x.fst 0 ^ 2 +
    (if x.snd.which = false then |x.snd.coord-0| else |x.snd.coord| + |0|)^2
  simp [norm_smul,norm_dir j.property]

variable (X) in
private abbrev atlas : Atlas (Book X) where
  J := J
  I j := Vertex j.val
  Y := Y X
  f := sendFold X
  radius x := dist x 0

variable {P : Round K → Prop}
  {Q : ∀ j : J, Price (Y X j) K → Prop}
  (H : ∀ j : J, ∃ p : Price (Y X j) K, Successful P p ∧ Q j p)

private def pool (H : ∀ j : J, ∃ p : Price (Y X j) K, Successful P p ∧ Q j p) :
    Reservoir (atlas X) (Tariff.trivial (K:=K)) where
  admits j (q : Price (Y X j) K) := Successful P q ∧ Q j q
  exists_price := H
  law h := h.1.metric.toLaw
  na := rfl
  bound {j} {_} h i x :=
    (h.1.metric.gap_eq _ _).trans_le (send_zero_dist j i x).le

variable {H} {q : Price (Book X) K} (hq : (pool H).Supports q)
include hq

private theorem same (x y : Book X) (h : x.snd.which = y.snd.which) :
    q.gap .trivial x y = dist x y := by
  refine hq.gap_eq x y (fun _ => h) _ ?_
  intro j p hp i
  change Successful P (p : Price (Y X j) K) ∧ Q j p at hp
  exact (hp.1.metric.gap_eq _ _).trans (send_dist j i x y h)

private theorem bound (x : X) (b c : Bool) :
    q.gap .trivial (point x b 0) (point x c 0) = 0 := by
  refine hq.gap_zero _ _ fun j => ⟨(WithLp.toLp 2 (x,0) : Y X j), fun i => ?_⟩
  have hh (b) : send j i (point x b 0) = WithLp.toLp 2 (x,0) :=
    congrArg (fun z => WithLp.toLp 2 (x,z)) (zero_smul ℝ (dir i))
  exact ⟨hh b,hh c⟩


private theorem center (x : Book X) :
    q.gap .trivial 0 x = dist x 0 := by
  let b := x.snd.which
  let y := point (0:X) b 0
  have dy : dist 0 y = 0 := by
    rw [←sq_eq_zero_iff,box_sq]
    change dist (0:X) 0 ^2 + dist (Page.mk false 0) (Page.mk b 0) ^ 2 = _
    simp [Page.dist_eq]
  have h : dist y x = dist x 0 := by
    linarith [dist_triangle 0 y x, dist_triangle y 0 x,
      dist_comm x 0, dist_comm y 0]
  have sy := same hq y x rfl
  have a : q.gap .trivial 0 y = 0 := bound hq 0 false b
  linarith [hq.law.gap_triangle 0 y x,hq.law.gap_triangle y 0 x,
    q.gap_comm .trivial 0 y]

omit hq
private theorem conic [PlacementAPI] (hf : Frame X) : (pool H).Conic := by
  have i : ∀ {t : ℝ}, 0 < t → ∀ x : Book X, t⁻¹ • t • x = x := by
    intro t ht x
    rw [←mul_smul,inv_mul_cancel₀ ht.ne',one_smul]
  refine ⟨i,Reservoir.homogeneous i ?_,?_⟩

  · intro j p hp t ht
    change Successful P p ∧ Q j p at hp
    refine ⟨(t • ·),fun _ => rfl,?_, (hf.box (Frame.normed _)).smul_zero _,
      hp.1.homogeneous _ ht⟩
    intro i x
    change WithLp.toLp 2 (t • x.fst, (t*x.snd.coord) • dir i) =
      WithLp.toLp 2 (t • x.fst, t • x.snd.coord • dir i)
    rw [mul_smul]
  · intro q hq t ht
    have hb := hf.box Page.frame
    have ht' := zero_lt_one.trans_le ht
    have k : (q.along id).scale t⁻¹⁻¹ ≤ q.along (t • ·) := by
      refine radial_le hq.law _ _ 0 ⟨inv_pos.mpr ht',inv_le_one_of_one_le₀ ht⟩ ?_ ?_
      · intro x
        rw [center hq,center hq,hb.center,abs_of_pos ht',inv_mul_cancel_left₀ ht'.ne']; rfl
      · intro x
        rw [same hq (id x) (t • x) rfl,center hq,hb.center,abs_of_pos ht']
        have a := hb.ray t 1 x
        rw [one_smul,abs_of_nonneg (sub_nonneg.mpr ht),dist_comm] at a
        rw [id_eq,a,sub_mul 1,inv_mul_cancel_left₀ ht'.ne']
        ring
    rwa [Price.along_id,inv_inv] at k

private abbrev E := Bool → Bool

private def tip (b : Bool) (e : E) : Book X :=
  point 0 b (sign (e b))

private def probe : Ticket (Book X) K :=
  ⟨∏ e : E, wire (tip false e) (tip true e),prod_ne_zero_iff.mpr (fun _ _ => wire_ne_zero _ _)⟩

include hq

section

variable [PlacementAPI] [GaugeAPI] [ExtensionAPI] [CurvatureAPI] [WidthAPI]

private theorem price_probe (ha : (pool H).Attains q probe.val) :
    2*Fintype.card E * Real.log 2 ≤ value q probe := by
  by_contra! hlow
  obtain ⟨r,hqr,hr⟩ := exists_between hlow
  rw [←WithBot.coe_lt_coe,←value_cast hq.law] at hqr
  obtain ⟨m,hm,C,hC,hrate⟩ := ((Filter.eventually_gt_atTop 0).and (ha r hqr)).exists
  let z (b) (k : Fin m × E) : Book X := tip b k.2
  have : NeZero m := ⟨hm.ne'⟩
  have hcm : ↑m*r < 2 * Fintype.card (Fin m × E) * Real.log 2 := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    exact (mul_lt_mul_of_pos_left hr (show 0 < (m:ℝ) by positivity)).trans_eq (by ring)
  obtain ⟨n,hn,h⟩ := full_wires K z _ C hcm hC
  let j : J := ⟨n,hn⟩
  let e (u : Space n) : Y X j := WithLp.toLp 2 (0,u)
  obtain ⟨p,hp⟩ := H j
  have hi u v : p.gap .trivial (e u) (e v) = dist u v := by
    rw [hp.1.metric.gap_eq]
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [box_sq]
    change dist (0:X) 0 ^2 + dist u v ^2 = _
    simp
  let τ (b) (k : Fin m × E) : Equiv.Perm (Vertex n) := xor (fun _ => k.2 b)
  have hs (b) (k) (i) :
      ((atlas X).f j).atSite i (z b k) = e (dir (τ b k i)) := by
    rw [show dir (τ b k i) = _ from dir_flip (k.2 b) i]
    rfl
  obtain ⟨d,hd⟩ := h p hp.1.metric.toLaw ((atlas X).f j) (fun _ _ => rfl) e rfl hi τ hs
  rw [Fintype.prod_prod_type] at hd
  simp only [z,prod_const,card_univ,Fintype.card_fin] at hd
  exact hd.not_ge (hrate j d p hp)

end

private theorem saturated
    (h : 2*Fintype.card E * Real.log 2 ≤ value q probe)
    (e : E) : q.gap .trivial (tip false e) (tip true e) = 2 := by
  have k (b) (e) : q.gap .trivial 0 (tip b e) = 1 := by
    rw [center hq]
    apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
    rw [box_sq]
    change dist (0:X) 0 ^2 + dist (Page.mk b (sign (e b))) (Page.mk false 0) ^2 = 1^2
    rw [Page.dist_eq]
    cases w : e b <;> simp [sign]
  have u (e) : q.gap .trivial (tip false e) (tip true e) ≤ 2 := by
    refine (hq.law.gap_triangle _ 0 _).trans ?_
    rw [q.gap_comm _ _ 0,k,k]; norm_num
  have v := value_cast hq.law probe
  unfold probe at v
  dsimp only at v
  rw [hq.law.mul_many] at v
  simp_rw [price_wire _ _ hq.law rfl] at v
  rw [←WithBot.coe_sum,WithBot.coe_eq_coe,←sum_mul] at v
  have w := (mul_le_mul_iff_left₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp (h.trans_eq v.symm)
  by_contra hn
  have a := sum_lt_sum (s:=univ) (fun i _ => u i)
    (⟨e,mem_univ _,(u e).lt_of_ne hn⟩)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm] at a
  exact a.not_ge w

private theorem axis (fr : Frame X) (hhom : q.Homogeneous)
    (h : 2*Fintype.card E * Real.log 2 ≤ value q probe)
    (u v : ℝ) (he : |v| = |u|) :
    q.gap .trivial (point 0 false u) (point 0 true v) = 2 * |u| := by
  by_cases hu : u = 0
  · subst u
    simp at he
    rw [he,bound hq]; simp
  let c : Bool → ℝ := fun b => cond b v u
  let e : E := fun b => decide (c b < 0)
  have eq (b) : |u| • (tip b e : Book X) = point 0 b (c b) := by
    have a : |c b| = |u| := by cases b; rfl; exact he
    have t : |u| * sign (e b) = c b := by
      rw [←a]
      by_cases n : c b < 0
      · simp [e,n,sign,abs_of_neg n]
      · simp [e,n,sign,abs_of_nonneg (le_of_not_gt n)]
    change point (|u| • (0:X)) b (|u| * sign (e b)) = _
    rw [fr.smul_zero,t]
  change q.gap _ (point 0 false (c false)) (point 0 true (c true)) = _
  rw [←eq,←eq,←Price.along_gap q _ (|u| • ·), hhom _ (abs_pos.mpr hu),
    scale_gap_trivial q (abs_pos.mpr hu),saturated hq h,mul_comm]

private theorem metric [CurvatureAPI] [ExtensionAPI]
    (fr : Frame X) (hhom : q.Homogeneous)
    (h : 2*Fintype.card E * Real.log 2 ≤ value q probe) :
    q.MetricLaw .trivial := by
  obtain ⟨Z,_,_,hg,p,hp,f,hf⟩ := hq.law.extension rfl
  let := cat hg hp rfl
  let g x b u := f (point x b u)
  have dist x y : dist (f x) (f y) = q.gap .trivial x y := by
    rw [←hf, Price.along_gap,hp.gap_eq]
  refine ⟨hq.law, fun x y => ?_⟩
  rw [←dist]
  refine rigidity g ?_ ?_ fr ?_ x.fst y.fst x.snd.which y.snd.which x.snd.coord y.snd.coord
  · intro x y b u v
    unfold g
    rw [dist,same hq (point x b u) (point y b v) rfl,box_sq, Page.dist_eq]
    change Dist.dist x y ^ 2 + (if b = b then |u-v| else _) ^ 2 = _
    simp
  · intro x b c
    unfold g
    rw [←dist_eq_zero,dist,bound hq]
  · intro u v hv
    unfold g
    rw [dist,axis hq fr hhom h _ _ hv]

omit hq

/-- Also inherit inequalities that hold under all twists with spectators. -/
public theorem step_extra [PlacementAPI] [GaugeAPI] [WidthAPI] [CurvatureAPI] [ExtensionAPI]
    (fr : Frame X) (old : ∀ j : J, ∃ p : Price (Y X j) K, Successful P p ∧ Q j p) :
    ∃ q : Price (Book X) K, Successful P q ∧
      ∀ t u, (∀ z (j : J) (d : Deck (Vertex j.val)) p, Q j p →
        p (d.twist (sendFold X j) (t * z)) ≤ p (d.twist (sendFold X j) (u * z))) →
        q t ≤ q u := by
  obtain ⟨q,hq,hhom,ha,hb⟩ := (conic (H:=old) fr).harvest probe
  refine ⟨q,⟨metric hq fr hhom (price_probe hq ha), hhom,?_⟩,?_⟩
  · exact fun R hR => hb R fun _ _ hp => hp.1.budget R hR
  · intro t u h
    suffices hp : (pool old).env.Increase u t 0 by
      simpa using (hq.inherits hp).eval
    intro z
    rw [add_zero]
    apply le_csInf
    · obtain ⟨r,hr⟩ := (pool old).exists_rate (u*z)
      exact ⟨_,r,hr,rfl⟩
    · rintro _ ⟨r,⟨C,hC,h'⟩,rfl⟩
      apply Reservoir.Rate.env_le
      exact ⟨C,hC, fun j d p hp => (h z j d p hp.2).trans (h' j d p hp)⟩

public theorem step [PlacementAPI] [GaugeAPI] [WidthAPI] [CurvatureAPI] [ExtensionAPI]
    (fr : Frame X) (old : ∀ n : ℕ, 0 < n →
      ∃ p : Price (Box X (Space n)) K, Successful P p) :
    ∃ p : Price (Book X) K, Successful P p := by
  have H (j : J) : ∃ p : Price (Y X j) K, Successful P p ∧ True := by
    simpa using old j j.2
  obtain ⟨p,hp,-⟩ := step_extra (Q := fun _ _ => True) fr H
  exact ⟨p,hp⟩

end Step

end OAI.NumberTheory.Langlands.Tensor.Branching
