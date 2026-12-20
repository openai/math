module

public import OAI.NumberTheory.RankCircuits.PF.Dilation
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Split

/-!
# Convexity along rays
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]


open OAI.NumberTheory.ExtendedRiemannHypothesis Set

def defect {A : Type} (d : A → A → ℝ) (t : ℝ) (x y z : A) :=
  √((1-t) * d x z ^ 2 + t * d y z ^ 2 - t*(1-t) * d x y ^ 2)


variable {v : AbsoluteValue K ℝ} {k t : ℝ}

section
variable [Price.Geometry] {A D X : Type} [Fintype D] [Finite X]

lemma approximate_between {W : Finset A → ℝ} (p : Price W v)
    (L : Layout D X) (T : X → K) (x y z : D → A) (ht : t ∈ Icc 0 1) :
    p.real (L.map z) T ≤ (1-t) * p.real (L.map x) T + t * p.real (L.map y) T +
      ∑ i, defect p.d t (x i) (y i) (z i) * log (Nat.card (L.Leg i)) := by
  classical
  let : DecidableEq (A ⊕ D) := Classical.typeDecidableEq _
  obtain ⟨_,q,hq,hb⟩ := Price.Geometry.insert_many p x y _ (fun _ => ht)
  have e (f : D → A) :
      p.real (L.map f) T = q.real (L.map (Sum.inl ∘ f)) T := by
    rw [Layout.map_comp]
    exact congrArg (WithBot.unbotD 0) (hq _ T).symm
  rw [e x,e y,e z]
  have hc := q.real_between L T (Sum.inl ∘ x) (Sum.inl ∘ y) Sum.inr ht (fun i _ => hb i)
  refine (sub_le_iff_le_add'.mp ((le_abs_self _).trans
    (q.move_on L T (Sum.inl ∘ z) Sum.inr Finset.univ (by simp)))).trans
    (add_le_add hc (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)))
  change q.d _ _ ≤ _
  rw [q.d_comm]
  refine Real.le_sqrt_of_sq_le ?_
  simpa only [Function.comp_apply,hq.d] using Price.Geometry.cat q ht (hb i) (.inl (z i))


lemma q_between (p : QPrice A v true k) (hv : IsNonarchimedean v) (hk : 0 ≤ k)
    (L : Layout D X) (T : X → K) (x y z : D → A) (ht : t ∈ Icc 0 1) :
    p.real (L.map z) T ≤ (1-t) * p.real (L.map x) T + t * p.real (L.map y) T +
      ∑ i, defect p.dist t (x i) (y i) (z i) * log (Nat.card (L.Leg i)) := by
  obtain ⟨_,h,e⟩ := QPrice.exists_target hv hk
  exact approximate_between (p.toPrice h e) L T x y z ht

end

lemma affine_defect {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (x y : A) (r : ℝ) :
    defect dist r x y ((1-r) • x + r • y) = 0 := by
  simp only [defect,dist_eq_norm]
  rw [show x - ((1-r) • x + r • y) = r • (x-y) by module,
    show y - ((1-r) • x + r • y) = (r-1) • (x-y) by module]
  simp only [norm_smul, Real.norm_eq_abs,mul_pow,sq_abs]
  apply (congrArg Real.sqrt ?_).trans Real.sqrt_zero
  ring

variable {b : Bool}

lemma Rep.small_defect (p : Rep S v b k) {x y z} (h : Scene.Mix t x y z) :
    Tendsto (fun i => defect i.price.dist t x y z) p.f (𝓝 0) := by
  cases h with
  | apt a u w =>
    have sq r s := (p.good.step (.apt a r s)).pow 2
    rw [← affine_defect u w t]
    exact ((((sq ..).const_mul _).add ((sq ..).const_mul _)).sub ((sq ..).const_mul _)).sqrt


lemma Rep.exact_defect (p : Rep S v true k) (x y z : ℝ) (hz : z = (1-t) • x + t • y) :
    ∀ᶠ i in p.f, defect i.price.dist t (S.core x) (S.core y) (S.core z) = 0 := by
  let R := |x|+|y|+|z|
  filter_upwards [p.good.core rfl R] with i hi
  have hx : x ∈ Icc (-R) R := by constructor <;> cash
  have hy : y ∈ Icc (-R) R := by constructor <;> cash
  have hz' : z ∈ Icc (-R) R := by constructor <;> cash
  rw [defect,hi _ hx _ hz',hi _ hy _ hz',hi _ hx _ hy,hz]
  exact affine_defect x y t

variable (C : Card S K) (σ : Arch K) (p : Cold S)

lemma ray_term (j : C.D) (ht : 0 < t) :
    Tendsto (fun i => defect i.price.dist t 0 (C.site j) (t • C.site j) *
      log (Nat.card ((C.round i.t).lay.Leg j))) p.f (𝓝 0) := by
  by_cases h : C.site j ∈ range S.core
  · obtain ⟨r,hr⟩ := h
    apply tendsto_const_nhds.congr'
    filter_upwards [p.exact_defect 0 r (t*r) (t:=t) (by simp)] with i hi
    rw [Scene.core_zero] at hi
    rw [← hr,Scene.smul_core ht.le,hi,zero_mul]
  obtain ⟨b,hb⟩ := C.leg j h
  have hm : Scene.Mix t 0 (C.site j) (t • C.site j) := by
    obtain ⟨a,x,e⟩ := Scene.exists_site (C.site j)
    rw [← e, ← a.site_smul ht.le]
    simpa using Scene.Mix.apt (t:=t) a 0 x

  have l := (p.small_defect hm).mul_const b
  rw [zero_mul] at l
  refine squeeze_zero' (.of_forall fun i =>
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_natCast_nonneg _))
    ((p.good.temp.eventually hb).mono fun i hi =>
      mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg _)) l


private lemma unbot_nonpos {x : WithBot ℝ} (h : x ≤ 0) : x.unbotD 0 ≤ 0 := by
  cases x with
  | bot => exact le_rfl
  | coe => exact WithBot.coe_le_coe.mp h

lemma origin_le {D X : Type} [Finite X]
    (i : State S (trivAV ℂ) true 0) (L : Layout D X) (T : X → ℂ) :
    i.price.real (L.map fun _ => 0) T ≤ 0 := by
  let := Fintype.ofFinite X
  rw [Layout.map_const]
  apply unbot_nonpos
  rw [QPrice.val_atom,QPrice.width_singleton_na,soft_zero]
  apply Finset.sup_le
  intro x _
  cases logBot _ <;> simp [scaleBot]

variable [Price.Geometry]

lemma ray_card (ht : 0 < t) (ht' : t ≤ 1) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in p.f, (C.scale t ht).play σ i ≤ C.play σ i + δ := by
  let := Fintype.ofFinite C.D
  have l := (tendsto_finsetSum Finset.univ (fun j _ => ray_term C p j ht)).const_mul (C.rate/t)
  rw [Finset.sum_const_zero,mul_zero] at l
  filter_upwards [l.eventually (ge_mem_nhds hd)] with i hi
  have h := q_between i.price (trivAV_ultra _) (by cash) (C.round i.t).lay
    (σ ∘ (C.round i.t).tensor) (fun _ => 0) C.site (fun j => t • C.site j) ⟨ht.le,ht'⟩
  simp only [Card.play,Card.scale,Round.cost]
  cash [origin_le i (C.round i.t).lay (σ ∘ (C.round i.t).tensor),C.pos,C.rate/t]



lemma ray_menu (m : Menu S K) (ht : 0 < t) (ht' : t ≤ 1) :
    (m.scale t ht).eval σ p ≤ m.eval σ p := by
  refine le_of_forall_pos_le_add fun δ hd => le_of_tendsto_of_tendsto
    ((m.scale t ht).tendsto σ p (.cold σ)) ((m.tendsto σ p (.cold σ)).add_const δ) ?_
  filter_upwards [eventually_all.mpr fun a => ray_card (m.card a) σ p ht ht' hd] with i hi
  exact (m.scale t ht).play_le σ i ((m.floor_le σ i).trans (by cash))
    fun a => (hi a).trans (add_le_add (m.card_le σ i a) le_rfl)

lemma ray_mono [NumberField K] (x : Bag S K) {r s : Factor} (h : r ≤ s)
    (q : (cold K).Rep S 0) :
    (cold K).profile q (x.scale r) ≤ (cold K).profile q (x.scale s) := by
  let a : Factor := ⟨r.val/s.val, Set.mem_Ioi.mpr (div_pos r.pos s.pos)⟩
  have ha : a.val ≤ 1 := (div_le_one s.pos).mpr h
  rw [show r = a.prod s from Subtype.ext (div_mul_cancel₀ _ s.pos.ne').symm,Bag.scale_prod]
  generalize x.scale s = y
  induction y using Multiset.induction_on with
  | empty => exact le_rfl
  | cons m y ih =>
    rw [← Multiset.singleton_add,Bag.scale_add,map_add,map_add]
    apply add_le_add _ ih
    simp only [Bag.scale,Multiset.map_singleton,Air.profile_one]
    exact ray_menu (arch0 K) q m a.pos ha

end OAI.NumberTheory.RankCircuits.PF
