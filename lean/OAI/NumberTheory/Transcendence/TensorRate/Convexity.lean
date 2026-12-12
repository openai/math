module

public import OAI.NumberTheory.Transcendence.TensorRate.Space
public import OAI.NumberTheory.Transcendence.TensorRate.Dilation
public import OAI.NumberTheory.Transcendence.TensorRate.Hull

/-!
# Spatial results

Passage between `Rates` and TensorPrice prices with optional modularity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate

open Tensor WireGeometry
open OAI.NumberTheory.Transcendence.Schanuel TensorPrice
open Filter Topology
open scoped Classical

variable {K F S T I : Type} [Field K] [Field F]

def back (σ : K →+* F) (p : Price F S) : Rates K S :=
  ⟨fun x => p (Obj.base σ x), (Full.rates p).base σ⟩

lemma back_obj (σ : K →+* F) (p : Price F S) (x : Obj K S) :
    back σ p x = p (Obj.base σ x) := rfl

lemma back_place (σ : K →+* F) (p : Price F S) (f : T → S) (x : Obj K T) :
    back σ p (Obj.map f x) = back σ (p.pull f) x := by
  rw [back_obj,back_obj,Price.pull_apply,Obj.map_base]

lemma back_d (σ : K →+* F) (p : Price F S) :
    (back σ p).d = p.d := by
  funext a b; rw [Rates.d,back_obj,← Raw.base_obj,Raw.base_edge]; rfl

lemma back_dist (σ : K →+* F) [MetricSpace S] (p : Price F S) (e : p.d = dist)
    (f : T → S) (a b : T) :
    dist (f a) (f b) = (back σ (p.pull f)).d a b := by rw [back_d,Price.d_pull,e]

lemma Rates.back (p : Rates K S) :
    ∃ (E : Type) (_ : Field E) (σ : K →+* E) (q : Price E S),
      p = OAI.NumberTheory.Transcendence.TensorRate.back σ q := by
  obtain ⟨E,_,σ,_,_,q,h⟩ := p.big
  exact ⟨E,_,σ,q,Subtype.ext (funext fun x => (h x).symm)⟩

/-- Select an extension allowing modularity where needed. -/
lemma service [ModularLaws] (K : Type) [Field K] (m : Prop) :
    ∃ (E : Type) (_ : Field E) (σ : K →+* E),
      (∀ {S : Type} (p : Rates K S), (m → IsModRates p) →
        ∃ q : Price E S, p = back σ q) ∧
      (∀ {S : Type} (q : Price E S), m → IsModRates (back σ q)) := by
  by_cases hm : m
  · refine ⟨K,_,RingHom.id _, ?_,?_⟩
    · intro S p h
      have a := (ModularLaws.system _).mpr (h hm)
      refine ⟨⟨_,a⟩,Subtype.ext (funext fun x => ?_)⟩
      exact congrArg (fun y => p y) (base_id x).symm
    · intro S q _
      rw [← ModularLaws.system]
      exact price_id ⟨q,fun _ => rfl⟩
  · obtain ⟨E,_,σ,nf,_⟩ := exists_big K
    refine ⟨E,_,σ,?_,fun _ e => (hm e).elim⟩
    intro S p _
    obtain ⟨q,g⟩ := p.2.lift σ nf
    exact ⟨q,Subtype.ext (funext fun x => (g x).symm)⟩

lemma serve [ModularLaws] (p : Rates K S) :
    ∃ (E : Type) (_ : Field E) (σ : K →+* E) (q : Price E S),
      p = back σ q ∧
      (∀ {T : Type} (r : Price E T), IsModRates p → IsModRates (back σ r)) := by
  obtain ⟨E,_,σ,g,h⟩ := service K (IsModRates p)
  obtain ⟨q,e⟩ := g p id
  exact ⟨E,_,σ,q,e,h⟩

theorem PriceHull.of_prerequisites : PriceHull where
  hull := Crossing.hull
  joint p x f g h _ ht a b := Crossing.joint p f g h ht (fun i => Crossing.between p (a i) (b i)) x

theorem JointConvexity.of_prerequisites [PriceHull] : JointConvexity := by
  intro K S T _ p x f g h t ht a b
  obtain ⟨E,_,σ,q,rfl⟩ := p.back
  rw [back_d] at a b
  simp only [back_obj,← Obj.map_base]
  exact PriceHull.joint q _ f g h t ht a b

attribute [local instance] Crossing.geometry

lemma cn (p : Price K S) (a b c z : S) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hac : p.d a c ≤ t*p.d a b) (hbc : p.d b c ≤ (1-t)*p.d a b) :
    p.d z c ^ 2 ≤ (1-t)*p.d z a^2 + t*p.d z b^2 - t*(1-t)*p.d a b^2 := by
  -- As in Cube.Geodesic.space_of_segments
  let f : Fin 4 → S := ![a,b,c,z]
  have g : (Cube.Geodesic.family K).good (fun i j => p.d (f i) (f j)) :=
    ⟨p.pull f,Cube.Geodesic.dist_pull p f⟩
  rw [p.d_symm z c,p.d_symm z a,p.d_symm z b]
  exact (Cube.Geodesic.family K).cat (x := 0) (y := 1) (o := 2) g ht
    (Crossing.between p hac (by rwa [p.d_symm])) 3

theorem SpatialCAT.of_prerequisites : SpatialCAT where
  cn p a b c z _ ht h k := by
    obtain ⟨_,_,_,q,rfl⟩ := p.back
    rw [back_d] at h k ⊢
    exact OAI.NumberTheory.Transcendence.TensorRate.cn q a b c z ht h k
  space p e h := by
    obtain ⟨_,_,_,q,rfl⟩ := p.back
    rw [back_d] at e
    rw [← e] at h
    apply Cube.Geodesic.space_of_segments q e
    intro a b t
    rw [← e]
    obtain ⟨c,hac,hbc⟩ := h a b t t.2
    exact ⟨c,Crossing.between q hac (by rwa [q.d_symm])⟩

theorem SpatialExtension.of_prerequisites [ModularLaws] [PriceHull] : SpatialExtension := by
  intro K S _ p
  obtain ⟨_,_,σ,q,rfl,h⟩ := serve p
  obtain ⟨T,_,_,_,r,f,d,rfl⟩ := PriceHull.hull q
  exact ⟨T,_,inferInstance,inferInstance,back σ r,f,(back_d ..).trans d,
    back_dist _ _ d f, back_place σ r f, h r⟩

open CAT in
theorem SpatialStability.of_prerequisites [ModularLaws] : SpatialStability where
  pull p f := by
    obtain ⟨_,_,σ,q,rfl,h⟩ := serve p
    exact ⟨back σ (q.pull f),fun x => (back_place ..).symm,h _⟩
  separate p := by
    obtain ⟨_,_,σ,q,rfl,h⟩ := serve p
    obtain ⟨T,_,f,r,d,surj,rfl⟩ := PlacementMetric.separate q
    exact ⟨T,_,back σ r,f,(back_d ..).trans d,surj,
      back_dist _ _ d f, back_place σ r f,h _⟩
  scale p r hr := by
    obtain ⟨_,_,σ,q,rfl,h⟩ := serve p
    exact ⟨back σ (q.scale r hr),fun _ => rfl,fun _ _ => rfl,h _⟩
  completion p e de d := by
    obtain ⟨_,_,σ,q,rfl,h⟩ := serve p
    rw [back_d] at d
    obtain ⟨r,dr,rfl⟩ := Crossing.extendDense q e de d
    refine ⟨back σ r,(back_d ..).trans dr,h _,back_place σ r e,?_⟩
    intro I J x l f g hg
    simp only [back_obj,← Obj.map_base,Price.pull_apply,Obj.map_map]
    exact Crossing.tendsto_place r (Obj.base σ x) (fun i => e ∘ f i) g
      (fun j => by rw [dr]; exact tendsto_iff_dist_tendsto_zero.mp (hg j))
  ultralimit {K I} _ u S _ o p hp := by
    obtain ⟨_,_,σ,g,h⟩ := service K (∀ i, IsModRates (p i))
    choose q eq using fun i => g (p i) (fun m => m i)
    obtain ⟨r,d,t⟩ := Crossing.ul u o q (fun i => by rw [← back_d σ,← eq,hp])
    let e (x : NearCenter u o) := UL.Near.pt x.prop
    have lim (x) : UL.Lim x.val (e x) := UL.Near.lim_pt x.prop
    refine ⟨_,inferInstance,e,back σ r,(back_d ..).trans d,h _,?_,
      fun a b => (lim a).dist (lim b),?_⟩
    · intro a
      obtain ⟨x,hx,g⟩ := UL.exists_lim a
      exact ⟨⟨x,hx⟩,g⟩
    · intro J x f
      simp only [eq,back_obj,← Obj.map_base]
      exact t (Obj.base σ x) (fun i j => (f j).val i) _ (fun j => lim (f j))

lemma widen [Finite S] (p : Price K S) (a b : S) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ q : Price K (Option S), q.pull some = p ∧
      Between q.d (some a) (some b) none t ∧ q.width id = p.width id := by
  obtain ⟨q,rfl,h,k⟩ := Crossing.span p some (·.getD a) (·.getD b)
    (fun _ => rfl) (fun _ => rfl) ht
  refine ⟨q,rfl,k none,le_antisymm ?_ ?_⟩
  · refine (h _).trans ?_
    let z := q.pull some
    change (1-t)*(z.pull (Option.getD · a)).width id + t*(z.pull (Option.getD · b)).width id ≤ z.width id
    rw [z.width_pull,z.width_pull]
    have bound (f : Option S → S) : z.width f ≤ z.width id := z.width_mono (by simp)
    refine (add_le_add (mul_le_mul_of_nonneg_left (bound _) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (bound _) ht.1)).trans_eq ?_
    ring
  · rw [Price.width_pull]; exact q.width_mono (by simp)

theorem SegmentInsertion.of_prerequisites [ModularLaws] : SegmentInsertion := by
  intro K S _ _ _ φ m a b t ht
  obtain ⟨p,w,e⟩ := (ModularLaws.normalized φ).mp m
  obtain ⟨q,rfl,g,wq⟩ := widen p a b ht
  let ψ : Point K (Option S) := ⟨q.ρ,Full.isPoint q (wq.trans w)⟩
  have d : ψ.d = q.d := funext fun a => funext fun b => Full.log q _
  have d' : φ.d a b = q.d (some a) (some b) := by
    rw [Point.d,← e,Full.log,← Price.d_pull]; rfl
  refine ⟨ψ,(ModularLaws.normalized ψ).mpr ⟨q,wq.trans w,fun _ => rfl⟩,?_,?_⟩
  · intro x
    rw [← e]
    change q.ρ _ = _
    simp [Price.ρ]
  · rw [d,d',q.d_symm (some b)]
    exact g

theorem ScalingLaws.of_prerequisites [ModularLaws] : ScalingLaws where
  nonneg p _ := by obtain ⟨_,_,_,q,rfl⟩ := p.back; exact q.nonneg _
  zero p := by obtain ⟨_,_,_,q,rfl⟩ := p.back; rw [back_obj,map_zero,q.zero]
  mul p x y hx hy := by
    obtain ⟨_,_,σ,q,rfl⟩ := p.back
    rw [back_obj,map_mul]
    exact q.mul (base_ne σ hx) (base_ne σ hy)
  res p _ _ h := by obtain ⟨_,_,σ,q,rfl⟩ := p.back; exact q.res (h.base σ)
  pure p _ L t h := by
    obtain ⟨_,_,σ,q,rfl⟩ := p.back
    exact q.pure_cost (Raw.of L (σ ∘ t)) (h.hom σ)
  scale φ a ha := by
    refine ⟨⟨_,φ.atWidth_rates ha⟩,fun _ => rfl,φ.bit_width a,fun h => ?_⟩
    rw [← ModularLaws.system,ModularLaws.finite]
    rcases ha.eq_or_lt with rfl|ha
    · exact Or.inl (fun _ => zero_mul _)
    exact Or.inr ⟨φ,h,a,ha,fun _ => rfl⟩
  normalize {K S I} _ _ _ p f := by
    let q := fun x => p (Obj.map f x)
    have h : (∀ x, q x = 0) ∨ ∃ (φ : Point K I) (a : ℝ), 0 < a ∧
        (∀ x, q x = a * Real.logb 2 (φ x)) ∧ (IsModRates p → φ.Modular) := by
      by_cases m : IsModRates p
      · let v : Price K S := ⟨_,(ModularLaws.system _).mpr m⟩
        rcases (ModularLaws.finite q).mp (v.pull f).spec with h|⟨φ,hφ,a,ha,h⟩
        · exact Or.inl h
        exact Or.inr ⟨φ,a,ha,h,fun _ => hφ⟩
      rcases (finite_rates q).mpr (p.is_pull f) with h|⟨φ,a,ha,h⟩
      · exact Or.inl h
      exact Or.inr ⟨φ,a,ha,h,fun e => (m e).elim⟩
    have w : p.width f = q (coin K I) := by
      unfold q coin
      rw [← Raw.map_obj,Raw.map_label]
      rfl
    rcases h with h | ⟨φ,a,ha,g,d⟩
    · exact Or.inl ⟨w.trans (h _),h⟩
    · rw [w,g,show a * Real.logb 2 (φ (coin K I)) = a from φ.bit_width a]
      exact Or.inr ⟨ha,φ,g,d⟩

end OAI.NumberTheory.Transcendence.TensorRate
