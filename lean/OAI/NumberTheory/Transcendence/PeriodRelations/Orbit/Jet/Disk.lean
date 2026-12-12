module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.Jet.Voronoi
public import OAI.NumberTheory.Transcendence.Curves.Localization.Uniformization
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Reaching along polygonal paths from single disk

Uniformize a slightly enlarged core from an ordinary anchor. Disk
preimages realizing desired paths are not too near boundary. We lift
disk hops of a chain to the uniformizing disk, estimating their boundary
gaps via Schwarz.

For use composing multivalued functions with the uniformizer, we
provide the `mapValue` API.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.Jet.Lens

open Curves Kernel Disc Set Metric Filter
open scoped Topology ComplexConjugate

variable {Ω : Set ℂ} {x : ℂ} {f : ℂ → ℂ}
section

/-! ## Disk uniformizer is a covering map -/

private lemma cancel_near (cov : Cover Ω x D f)
    {X : Type*} {l : Filter X} {z : ℂ} (hz : z ∈ D)
    {u v : X → ℂ} (hu : Tendsto u l (𝓝 z)) (hv : Tendsto v l (𝓝 z))
    (eq : ∀ᶠ i in l, f (u i) = f (v i)) : u =ᶠ[l] v := by
  have ev := (cov.diff.analyticOnNhd open_D _ hz).hasStrictDerivAt.eventually_left_inverse
    (cov.deriv_ne_zero hz)
  filter_upwards [hu.eventually ev,hv.eventually ev,eq] with i left right he
  exact left.symm.trans ((congrArg _ he).trans right)

private lemma covering (cov : Cover Ω x D f) :
    IsCoveringMapOn (D.domRestrict f) Ω := by
  intro c hc
  obtain ⟨r,rp,sub⟩ := Metric.isOpen_iff.mp cov.open_target c hc
  obtain ⟨s,bs,-,hs⟩ := cov.branches rp sub
  let I := Fiber f c
  let : TopologicalSpace I := ⊥
  let : DiscreteTopology I := ⟨rfl⟩
  have cf := cov.diff.continuousOn.domRestrict
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := I)
    ⟨inferInstance,ball c r,mem_ball_self rp,isOpen_ball,isOpen_ball.preimage cf,?_⟩
  let B := ball c r
  let X := D.domRestrict f ⁻¹' B
  let t (z : X) : B := ⟨f z,z.prop⟩
  have ct : Continuous t := (cf.comp continuous_subtype_val).subtype_mk _
  have unique (z : X) : ∃! i : I, s i (t z) = z := by
    obtain ⟨e,he⟩ := hs (t z) (t z).prop
    let j : Fiber f (t z) := ⟨z,z.val.prop,rfl⟩
    refine ⟨e.symm j,?_,?_⟩
    · change s _ _ = _
      rw [← he,e.apply_symm_apply]
    · intro i h
      apply e.injective
      rw [e.apply_symm_apply]
      exact Fiber.ext ((he i).trans h)
  choose idx hidx using fun z => (unique z).exists
  have idx_uniq (z : X) (i : I) (h : s i (t z) = z) : i = idx z :=
    (unique z).unique h (hidx z)
  have cont (i : I) : Continuous (fun y : B => s i y) :=
    (bs i).diff.continuousOn.domRestrict
  have cidx : Continuous idx := by
    rw [continuous_iff_continuousAt]
    intro z
    refine continuousAt_const (y := idx z) |>.congr ?_
    let i := idx z
    have cv : Tendsto (fun w : X => (w:ℂ)) (𝓝 z) (𝓝 (z:ℂ)) :=
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt
    have cu : Tendsto (fun w => s i (t w)) (𝓝 z) (𝓝 (z:ℂ)) := by
      rw [← hidx z]
      exact ((cont i).comp ct).continuousAt
    filter_upwards [cancel_near cov z.val.prop cu cv
      (.of_forall fun w => (bs i).rightInv (t w).prop)] with w hw
    exact idx_uniq w i hw
  let g (p : B × I) : ℂ := s p.2 p.1
  have cg : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro p
    refine ((cont p.2).comp continuous_fst).continuousAt.congr ?_
    have ev : ∀ᶠ q : B × I in 𝓝 p, q.2 = p.2 :=
      continuous_snd.continuousAt ((isOpen_discrete {p.2}).mem_nhds rfl)
    filter_upwards [ev] with q eq
    change s p.2 q.1 = s q.2 q.1
    rw [eq]
  have right (p : B × I) : f (g p) = p.1 := (bs p.2).rightInv p.1.prop
  let inv (p : B × I) : X :=
    ⟨⟨g p,(bs p.2).maps p.1.prop⟩,show f (g p) ∈ B by rw [right]; exact p.1.prop⟩
  refine ⟨{
    toFun := fun z => (t z,idx z)
    invFun := inv
    left_inv := fun z => Subtype.ext (Subtype.ext (hidx z))
    right_inv := ?_
    continuous_toFun := ct.prodMk cidx
    continuous_invFun := (cg.subtype_mk _).subtype_mk _
  },fun _ => rfl⟩
  intro p
  have e : t (inv p) = p.1 := Subtype.ext (right p)
  have h : s p.2 (t (inv p)) = inv p := by rw [e]
  exact Prod.ext e (idx_uniq _ _ h).symm

private lemma lift_diff (cov : Cover Ω x D f)
    {c u z : ℂ} {r : ℝ} {g : ℂ → ℂ}
    (diff : DifferentiableOn ℂ g (ball c r)) (maps : MapsTo g (ball c r) Ω)
    (hu : u ∈ ball c r) (hz : z ∈ D) (eq : f z = g u) :
    ∃ h : ℂ → ℂ, h u = z ∧ DifferentiableOn ℂ h (ball c r) ∧
      MapsTo h (ball c r) D ∧ EqOn (f ∘ h) g (ball c r) := by
  let B := ball c r
  have : ContractibleSpace B := Convex.contractibleSpace (convex_ball ..) ⟨u,hu⟩
  have : LocallyPathConnectedSpace B := isOpen_ball.locallyPathConnectedSpace
  obtain ⟨H,⟨Hz,Heq⟩,-⟩ := (covering cov).existsUnique_continuousMap_lifts
    (A := B) ⟨_,diff.continuousOn.domRestrict⟩ (a₀ := ⟨u,hu⟩) (e₀ := ⟨z,hz⟩)
    eq (fun v => maps v.prop)
  classical
  let h (v : ℂ) := if hv : v ∈ B then (H ⟨v,hv⟩:ℂ) else z
  have he (v) (hv : v ∈ B) : h v = H ⟨v,hv⟩ := dite_eq_left hv
  have ch : ContinuousOn h B := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp H.continuous).congr (fun v => (he v v.prop).symm))
  have mh : MapsTo h B D := fun v hv => (he v hv).symm ▸ (H ⟨v,hv⟩).prop
  have eh (v) (hv : v ∈ B) : f (h v) = g v := by
    rw [he v hv]
    exact congrFun Heq ⟨v,hv⟩
  refine ⟨h,by rw [he u hu,Hz],?_,mh,fun v hv => eh v hv⟩
  intro v hv
  obtain ⟨r',rp,sub⟩ := Metric.isOpen_iff.mp cov.open_target (g v) (maps hv)
  have center := mem_ball_self (x := g v) rp
  obtain ⟨s,bs,sv⟩ := cov.branch_at sub center ⟨h v,mh hv,eh v hv⟩
  change s (g v) = h v at sv
  have nb := isOpen_ball.mem_nhds hv
  have dg := diff.differentiableAt nb
  have ds := (bs.diff.differentiableAt (isOpen_ball.mem_nhds center)).comp v dg
  have cont : Tendsto (s ∘ g) (𝓝 v) (𝓝 (h v)) := sv ▸ ds.continuousAt
  refine (ds.congr_of_eventuallyEq (cancel_near cov (mh hv)
    (ch.continuousAt nb) cont ?_)).differentiableWithinAt
  filter_upwards [nb,dg.continuousAt (isOpen_ball.mem_nhds center)] with w hw hw'
  exact (eh w hw).trans (bs.rightInv hw').symm

/-! ## Gap bounds -/

-- Pseudohyperbolic identity as in Curves.Localization.Uniformization.
private lemma den_id (a b : ℂ) :
    ‖1 - conj a * b‖^2 - ‖a - b‖^2 = (1 - ‖a‖^2)*(1 - ‖b‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_sub, map_one, map_mul,
    Complex.normSq_conj, starRingEnd_self_apply, one_mul]
  ring

private lemma den_pos {a b : ℂ} (ha : a ∈ D) (hb : b ∈ D) :
    ‖a - b‖ < ‖1 - conj a * b‖ := by
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (sub_pos.mp ?_)
  rw [den_id]
  exact mul_pos (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_D.mp ha) (by decide)))
    (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_D.mp hb) (by decide)))

private lemma harnack_real {a b n d t K : ℝ}
    (_ha : 0 ≤ a) (ha' : a < 1) (hb : 0 ≤ b) (hb' : b < 1)
    (hn : 0 ≤ n) (hd : 1-a ≤ d)
    (id : d^2 - n^2 = (1-a^2)*(1-b^2))
    (hz : n ≤ t*d) (lt : t < 1) (kp : 0 ≤ K) (mar : 1 ≤ K*(1-t)) :
    1-a ≤ (4*K)*(1-b) := by
  have ap := sub_pos.mpr ha'
  have bp := sub_pos.mpr hb'
  have dp := ap.trans_le hd
  have tpos := sub_pos.mpr lt
  have td : (1-t)*d ≤ d-n := by linarith
  have dn := (mul_pos tpos dp).trans_le td
  apply le_of_mul_le_mul_right _ ap
  calc
    _ ≤ (K*(1-t))*(d*d) := le_trans (by gcongr)
      (le_mul_of_one_le_left (mul_nonneg dp.le dp.le) mar)
    _ = K*(((1-t)*d)*d) := by ring
    _ ≤ K*((d-n)*(d+n)) := by gcongr; linarith
    _ = K*((1-a)*(1+a)*((1-b)*(1+b))) := by linear_combination K * id
    _ ≤ K*((1-a)*2*((1-b)*2)) := by gcongr <;> linarith
    _ = _ := by ring

private lemma harnack {g : ℂ → ℂ} {c z : ℂ} {r K : ℝ}
    (diff : DifferentiableOn ℂ g (ball c r)) (map : MapsTo g (ball c r) D)
    (hz : z ∈ ball c r) (kp : 0 ≤ K) (mar : r ≤ K * (r - dist z c)) :
    1 - ‖g c‖ ≤ (4*K)*(1 - ‖g z‖) ∧ 1 - ‖g z‖ ≤ (4*K)*(1 - ‖g c‖) := by
  have rp := dist_nonneg.trans_lt (mem_ball.mp hz)
  let a := g c
  have ha := map (mem_ball_self rp)
  have hb := map hz
  let m (w) := (a - g w) / (1 - conj a * g w)
  have center : m c = 0 := by simp [m,a]
  have pos {w} (hw : w ∈ ball c r) :=
    (norm_nonneg _).trans_lt (den_pos ha (map hw))
  have dm : DifferentiableOn ℂ m (ball c r) :=
    (diff.const_sub a).div ((diff.const_mul _).const_sub _) (fun _ hw =>
      norm_pos_iff.mp (pos hw))
  have mm : MapsTo m (ball c r) (closedBall (m c) 1) := by
    intro w hw
    rw [center, mem_closedBall, dist_zero_right, norm_div, div_le_one (pos hw)]
    exact (den_pos ha (map hw)).le
  have schwarz := Complex.dist_le_div_mul_dist_of_mapsTo_ball dm mm hz
  rw [center, dist_zero_right, norm_div, div_le_iff₀ (pos hz),
    show 1/r * dist z c = dist z c / r by ring] at schwarz
  have lo := norm_sub_norm_le (1:ℂ) (conj a * g z)
  rw [norm_one,norm_mul,RCLike.norm_conj] at lo
  have lt := (div_lt_one rp).mpr (mem_ball.mp hz)
  have mt : 1 ≤ K * (1 - dist z c / r) := by
    rw [one_sub_div rp.ne', ← mul_div_assoc,one_le_div rp]
    exact mar
  have a1 : ‖a‖ < 1 := mem_D.mp ha
  have b1 := mem_D.mp hb
  refine ⟨harnack_real (norm_nonneg _) a1 (norm_nonneg _) b1
    (norm_nonneg _) ?_ (den_id ..) schwarz lt kp mt,
    harnack_real (norm_nonneg _) b1 (norm_nonneg _) a1
    (norm_nonneg _) ?_ (by rw [den_id,mul_comm]) schwarz lt kp mt⟩
  · exact (sub_le_sub_left (mul_le_of_le_one_right (norm_nonneg _) b1.le) _).trans lo
  · exact (sub_le_sub_left (mul_le_of_le_one_left (norm_nonneg _) a1.le) _).trans lo
end

/-! ## Disk path API -/

@[expose] public section

variable {A : Finset ℂ} {Ω : Set ℂ}

/-- Disk projection from anchor. -/
structure Disk (a : U A) (Ω : Set ℂ) where
  f : ℂ → ℂ
  cov : Cover Ω (a:ℂ) D f
  sub : Ω ⊆ U A

namespace Disk

variable {a x y t : U A} (S : Disk a Ω) {u v w : ℂ}

/-- Disk preimage. -/
structure At (u : ℂ) (x : U A) : Prop where
  mem : u ∈ D
  eq : S.f u = x

lemma center : S.At 0 a := ⟨zero_D,S.cov.base⟩
lemma disk_convex : Convex ℝ D := convex_ball ..

lemma val_at (hu : u ∈ D) : S.At u (toU A (S.f u)) :=
  ⟨hu,(coe_toU (S.sub (S.cov.maps hu))).symm⟩

def proj : C(D, U A) :=
  ⟨fun u => ⟨S.f u, S.sub (S.cov.maps u.prop)⟩,
    S.cov.diff.continuousOn.domRestrict.subtype_mk _⟩

/-- Path between images of two disk points. -/
def route (hu : S.At u x) (hv : S.At v y) : πpath x y :=
  ((segPath (⟨u,hu.mem⟩ : D) ⟨v,hv.mem⟩
    (disk_convex.segment_subset hu.mem hv.mem)).map S.proj).cast
      (Subtype.ext hu.eq.symm) (Subtype.ext hv.eq.symm)

lemma route_trans (hu : S.At u x) (hv : S.At v y) (hw : S.At w t) :
    (S.route hu hv).trans (S.route hv hw) = S.route hu hw := by
  rw [route,route,route, ← πpath.cast_trans, ← πpath.map_trans,
    segPath_trans disk_convex (Subset.refl D)] <;> exact Subtype.prop _

lemma route_refl (hu : S.At u x) : S.route hu hu = .refl x :=
  πpath.trans_left_cancel _ (by rw [S.route_trans hu hu hu, Path.Homotopic.Quotient.trans_refl])

lemma route_direct_of_path (hu : S.At u x) (hv : S.At v y)
    {V : Set ℂ} (conv : Convex ℝ V) (sub : V ⊆ U A)
    (p : Path (⟨u,hu.mem⟩ : D) ⟨v,hv.mem⟩) (mem : ∀ t, S.f (p t) ∈ V) :
    S.route hu hv = direct x y := by
  rw [route, πpath.allEq_of_convex disk_convex (segPath ..) (.mk p)]
  change Path.Homotopic.Quotient.mk ((p.map S.proj.continuous).cast _ _) = _
  exact eq_direct conv sub mem

lemma route_direct (hu : S.At u x) (hv : S.At v y)
    {V : Set ℂ} (conv : Convex ℝ V) (sub : V ⊆ U A)
    (mem : MapsTo S.f (segment ℝ u v) V) :
    S.route hu hv = direct x y :=
  S.route_direct_of_path hu hv conv sub
    (segPathRep _ _ (disk_convex.segment_subset hu.mem hv.mem))
    (fun t => mem (segPathRep_mem (x := (⟨u,hu.mem⟩ : D)) (y := ⟨v,hv.mem⟩) _ t))

open Classical in
/-- Compose a multivalued function with projection, using disk paths
from center to continue. -/
def mapValue (q : ∀ y, πpath a y → ℂ) (u : ℂ) : ℂ :=
  if hu : u ∈ D then q _ (S.route S.center (S.val_at hu)) else 0

lemma mapValue_at (q : ∀ y, πpath a y → ℂ) (hu : S.At u x) :
    S.mapValue q u = q _ (S.route S.center hu) := by
  have hx : x = toU A (S.f u) := Subtype.ext
    (hu.eq.symm.trans (S.val_at hu.mem).eq)
  subst x
  exact dite_eq_left hu.mem

lemma mapValue_diff {q : ∀ y, πpath a y → ℂ}
    (analytic : ∀ y (p : πpath a y),
      AnalyticAt ℂ (fun z => q _ (p.trans (direct y (toU A z)))) (y:ℂ)) :
    DifferentiableOn ℂ (S.mapValue q) D := by
  intro u hu
  have at_u := S.val_at hu
  have aq := analytic _ (S.route S.center at_u)
  rw [← at_u.eq] at aq
  have df := S.cov.diff.differentiableAt (open_D.mem_nhds hu)
  refine ((aq.differentiableAt.comp u df).congr_of_eventuallyEq ?_).differentiableWithinAt
  obtain ⟨r,rp,sub⟩ := Metric.isOpen_iff.mp S.cov.open_target _ (S.cov.maps hu)
  obtain ⟨δ,δp,maps⟩ := Metric.mem_nhds_iff.mp
    (df.continuousAt (ball_mem_nhds _ rp))
  filter_upwards [open_D.mem_nhds hu, ball_mem_nhds u δp] with v hv near
  have at_v := S.val_at hv
  rw [Function.comp_apply, S.mapValue_at _ at_v,
    ← S.route_trans S.center at_u at_v, S.route_direct at_u at_v
      (convex_ball ..) (sub.trans S.sub) (fun _ h =>
        maps ((convex_ball u δ).segment_subset (mem_ball_self δp) near h))]

/-! ## Lift disk chain -/

variable {K : ℝ}

lemma hop (kp : 0 < K) (step : Hop Ω K x y) (hu : S.At u x) :
    ∃ (v : ℂ) (hv : S.At v y),
      S.route hu hv = direct x y ∧
      1 - ‖u‖ ≤ (4*K)^2 * (1 - ‖v‖) := by
  obtain ⟨c,r,g,i,j,V,rp,diff,maps,gi,gj,mi,mj,conv,sub,mem⟩ := step
  have hi : i ∈ ball c r := mem_ball.mpr (sub_pos.mp
    (pos_of_mul_pos_right (rp.trans_le mi) kp.le))
  have hj : j ∈ ball c r := mem_ball.mpr (sub_pos.mp
    (pos_of_mul_pos_right (rp.trans_le mj) kp.le))
  obtain ⟨h,eq,d,m,lift⟩ := lift_diff S.cov diff maps hi hu.mem (hu.eq.trans gi.symm)
  subst u
  refine ⟨h j,⟨m hj,(lift hj).trans gj⟩,?_,?_⟩
  · let a' : ball c r := ⟨i,hi⟩
    let b' : ball c r := ⟨j,hj⟩
    let p := segPathRep a' b' ((convex_ball ..).segment_subset hi hj)
    let H (z : ball c r) : D := ⟨h z,m z.prop⟩
    have cont : Continuous H := d.continuousOn.domRestrict.subtype_mk _
    refine S.route_direct_of_path _ _ conv sub (p.map cont) ?_
    intro t
    change (S.f ∘ h) (p t) ∈ V
    rw [lift (p t).prop]
    exact mem (segPathRep_mem (x := a') (y := b') _ t)
  · rw [sq,mul_assoc]
    exact (harnack d m hi kp.le mi).2.trans (mul_le_mul_of_nonneg_left
      (harnack d m hj kp.le mj).1 (by positivity))

/-- Realizing the path inside the disk. Cost inverse boundary gap. -/
def Reaches (C : ℝ) (p : πpath a y) : Prop :=
  ∃ (v : ℂ) (hv : S.At v y), S.route S.center hv = p ∧
    1 ≤ C * (1 - ‖v‖)

lemma Reaches.mono {C C' : ℝ} {p : πpath a y} {S : Disk a Ω}
    (h : S.Reaches C p) (le : C ≤ C') : S.Reaches C' p := by
  obtain ⟨v,hv,e,h⟩ := h
  exact ⟨v,hv,e,h.trans (mul_le_mul_of_nonneg_right le
    (sub_nonneg.mpr (mem_D.mp hv.mem).le))⟩

lemma reach {n : ℕ} {p : πpath a y} (k1 : 1 ≤ K) (hp : Chain Ω K n p) :
    S.Reaches (((4*K)^2)^n) p := by
  obtain ⟨m,le,h⟩ := hp
  refine Reaches.mono ?_ (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) le)
  clear le
  induction h with
  | refl => exact ⟨0,S.center,S.route_refl _,by simp⟩
  | step _ _ step ih =>
    obtain ⟨u,hu,e,h⟩ := ih
    obtain ⟨v,hv,e',h'⟩ := S.hop (by linarith) step hu
    exact ⟨v,hv,by rw [← e, ← e', S.route_trans],
      h.trans (by
        rw [pow_succ ((4*K)^2),mul_assoc]
        exact mul_le_mul_of_nonneg_left h' (by positivity))⟩

end Disk

/-- Single disk realization for all polygonal paths, with inverse
boundary-gap cost polynomial in log geometry (for bounded format
and number of segments). -/
theorem exists_disk (B : ℕ) : ∃ e : ℕ, ∀ {A : Finset ℂ} {R K : ℝ},
    Setup A R K → A.Nonempty → A.card ≤ B →
    ∀ {a : U A}, InCore R a →
      ∃ S : Disk a (fat A R),
        ∀ {y : U A} {n : ℕ} {p : πpath a y},
          InCore R y → Walk n p → S.Reaches ((K^e)^n) p := by
  obtain ⟨c,h⟩ := chains_of_walk B
  refine ⟨4*c,?_⟩
  intro A R K G ne card a ha
  have rp := G.geo.pos
  have ip := one_div_pos.mpr rp
  have mem : (a:ℂ) ∈ fat A R :=
    ⟨by linarith [ha.norm_le],fun z hz => by linarith [ha.le_dist hz]⟩
  let z : ℂ := (100 * R : ℝ)
  have nz : ‖z‖ = 100 * R := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have out : z ∉ fat A R := fun bad => bad.1.ne nz
  have out' : -z ∉ fat A R := fun bad => bad.1.ne ((norm_neg _).trans nz)
  have diff : z ≠ -z := fun bad => by
    have := congrArg Complex.re bad
    simp only [z,Complex.ofReal_re,Complex.neg_re] at this
    linarith
  obtain ⟨f,cov⟩ := exists_cover (open_fat A R) mem out out' diff
  let S : Disk a (fat A R) := ⟨f,cov,sub_fat rp⟩
  refine ⟨S,?_⟩
  intro y n p hy hp
  have k := G.largeK
  have kp : 0 < K := by linarith
  refine (S.reach (by linarith) (h G ne card ha hy hp)).mono ?_
  have : K ^ 4 = (K*K)^2 := by ring
  rw [mul_comm n,pow_mul _ c,pow_mul K,this]
  gcongr
  linarith

end

end OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.Jet.Lens
