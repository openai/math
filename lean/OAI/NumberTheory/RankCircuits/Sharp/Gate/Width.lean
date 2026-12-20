module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Game
public import OAI.NumberTheory.RankCircuits.Sharp.Half

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Real NumberField Encoder

variable {K : Type} [Field K] {Ω : Type}

/-- A range bound with finite vocabulary. -/
structure Width (z : Zoom K) (w : ℝ) (x : Ω → K) : Prop where
  finite : (Set.range x).Finite
  integral i : z.integral (x i)
  norm i σ : z.active σ → ‖σ (x i)‖ ≤ exp w

namespace Encoder.Zoom

def ring (z : Zoom K) : Subring K :=
  match z with
  | .wide => (integralClosure ℤ K).toSubring
  | .focus _ => Half.ring K

lemma mem_ring {z : Zoom K} {x : K} : x ∈ z.ring ↔ z.integral x := by
  cases z with
  | wide =>
    exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.property⟩
  | focus => exact Iff.rfl

end Encoder.Zoom



namespace Width

variable {z : Zoom K} {x y : Ω → K} {a b c : ℝ}

def ring (z : Zoom K) (Ω : Type) : Subring (Ω → K) where
  carrier := {x | (Set.range x).Finite ∧ ∀ i, x i ∈ z.ring}
  zero_mem' := ⟨Set.finite_range_const, fun _ => z.ring.zero_mem⟩
  one_mem' := ⟨Set.finite_range_const, fun _ => z.ring.one_mem⟩
  add_mem' {x y} hx hy :=
    ⟨(hx.1.add hy.1).subset (by rintro _ ⟨i,rfl⟩; exact ⟨_,⟨i,rfl⟩,_,⟨i,rfl⟩,rfl⟩),
      fun i => z.ring.add_mem (hx.2 i) (hy.2 i)⟩
  mul_mem' {x y} hx hy :=
    ⟨(hx.1.mul hy.1).subset (by rintro _ ⟨i,rfl⟩; exact ⟨_,⟨i,rfl⟩,_,⟨i,rfl⟩,rfl⟩),
      fun i => z.ring.mul_mem (hx.2 i) (hy.2 i)⟩
  neg_mem' {x} hx :=
    ⟨(hx.1.image Neg.neg).subset (by rintro _ ⟨i,rfl⟩; exact ⟨_,⟨i,rfl⟩,rfl⟩),
      fun i => z.ring.neg_mem (hx.2 i)⟩

lemma mem (h : Width z a x) : x ∈ ring z Ω :=
  ⟨h.finite,fun i => Zoom.mem_ring.mpr (h.integral i)⟩


lemma build (h : x ∈ ring z Ω)
    (e : ∀ i σ, z.active σ → ‖σ (x i)‖ ≤ exp a) : Width z a x :=
  ⟨h.1,fun i => Zoom.mem_ring.mp (h.2 i),e⟩

lemma mono (h : Width z a x) (e : a ≤ b) : Width z b x :=
  build h.mem (fun i σ hσ => (h.norm i σ hσ).trans (exp_le_exp.mpr e))

lemma zero : Width z a (0 : Ω → K) :=
  build (ring _ _).zero_mem (fun i _ _ => by simpa using (exp_pos a).le)

lemma one : Width z 0 (1 : Ω → K) :=
  build (ring _ _).one_mem (by simp)

lemma neg (h : Width z a x) : Width z a (-x) :=
  build ((ring ..).neg_mem h.mem) (fun i σ hσ => by simpa using h.norm i σ hσ)

lemma mul (h : Width z a x) (g : Width z b y) : Width z (a+b) (x*y) := by
  refine build ((ring ..).mul_mem h.mem g.mem) ?_
  intro i σ hσ
  rw [Pi.mul_apply,map_mul,norm_mul,exp_add]
  exact mul_le_mul (h.norm i σ hσ) (g.norm i σ hσ) (norm_nonneg _) (exp_pos _).le

lemma plus (h : Width z a x) (g : Width z b y) (e : exp a + exp b ≤ exp c) :
    Width z c (x+y) := by
  refine build ((ring ..).add_mem h.mem g.mem) ?_
  intro i σ hσ
  rw [Pi.add_apply,map_add]
  exact (norm_add_le ..).trans ((add_le_add (h.norm i σ hσ) (g.norm i σ hσ)).trans e)


lemma add (h : Width z a x) (g : Width z a y) : Width z (a+1) (x+y) :=
  h.plus g (by rw [← two_mul]; lcash)

lemma sub (h : Width z a x) (g : Width z a y) : Width z (a+1) (x-y) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

lemma const_mem {c : K} (h : z.integral c) : (fun _ => c) ∈ ring z Ω :=
  ⟨Set.finite_range_const,fun _ => Zoom.mem_ring.mpr h⟩

lemma const {c : K} (h : z.Bound a c) : Width z a (fun _ : Ω => c) :=
  ⟨Set.finite_range_const,fun _ => h.integral,fun _ => h.norm⟩

lemma smul (h : Width z a x) {c : K} (hc : z.Bound b c) : Width z (b+a) (c • x) :=
  (const hc).mul h

lemma smul_mem (h : Width z a x) {c : K} (hc : z.integral c) :
    c • x ∈ ring z Ω :=
  (ring ..).mul_mem (const_mem hc) h.mem

lemma total {I : Type} {x : I → Ω → K} {s : Finset I}
    (h : ∀ i ∈ s, x i ∈ ring z Ω)
    (g : ∀ t σ, z.active σ → ∑ i ∈ s, ‖σ (x i t)‖ ≤ exp a) :
    Width z a (∑ i ∈ s, x i) := by
  refine build ((ring z Ω).sum_mem h) ?_
  intro t σ hσ
  rw [Finset.sum_apply,map_sum]
  exact (norm_sum_le ..).trans (g t σ hσ)

lemma sum {I : Type} {x : I → Ω → K} {s : Finset I}
    (h : ∀ i ∈ s, Width z a (x i)) (e : s.card ≤ exp (b-a)) :
    Width z b (∑ i ∈ s, x i) := by
  refine total (fun i hi => (h i hi).mem) ?_
  intro t σ hσ
  refine (Finset.sum_le_sum (fun i hi => (h i hi).norm t σ hσ)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  lcash only [e]

lemma pull (h : Width z a x) {Ω' : Type} (f : Ω' → Ω) :
    Width z a (x ∘ f) :=
  ⟨h.finite.subset (Set.range_comp_subset_range ..),fun _ => h.integral _,fun _ => h.norm _⟩

lemma bound (h : Width z a x) (i) : z.Bound a (x i) := ⟨h.integral i,h.norm i⟩

end Width

lemma Integer.finite {a : ℝ} {x : Ω → K} (hx : Integer a x) :
    (Set.range x).Finite := by
  refine ((Set.finite_Icc (-⌊exp a⌋) ⌊exp a⌋).image (Int.cast (R := K))).subset ?_
  rintro _ ⟨t,rfl⟩
  obtain ⟨k,h,e⟩ := hx t
  exact ⟨k, ⟨by cash,by cash⟩,h.symm⟩


lemma Integer.width {a : ℝ} {x : Ω → K} (hx : Integer a x) (z : Zoom K) : Width z a x where
  finite := hx.finite
  integral t := by
    obtain ⟨k,e,_⟩ := hx t
    rw [e]
    exact Zoom.mem_ring.mp (intCast_mem _ _)
  norm t σ _ := by
    obtain ⟨k,e,g⟩ := hx t
    simpa [e] using g

namespace Encoder.Digits

variable {z : Zoom K} {a D H : ℝ} {s : Finset K} (d : Digits z H D a s)

def chunk (x : Ω → K) (i : d.I) (t : Ω) : K :=
  d.bit i (x t)

lemma small (x : Ω → K) (i) : Integer 0 (d.chunk x i) := by
  intro t
  refine ⟨_,rfl,?_⟩
  rcases d.bits i (x t) with h|h <;> simp [h]

lemma combine {x : d.I → Ω → K} (b : ℝ)
    (h : ∀ i, Width z (b + H*d.cost i) (x i)) :
    Width z (D+a+b) (∑ i, d.coeff i • x i) := by
  refine Width.total (fun i _ => (h i).smul_mem (d.integral i)) ?_
  intro t σ hσ
  rw [exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (d.weighted σ hσ) (exp_pos _).le)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.smul_apply,smul_eq_mul,map_mul,norm_mul,mul_assoc,← exp_add,add_comm _ b]
  exact mul_le_mul_of_nonneg_left ((h i).norm t σ hσ) (norm_nonneg _)

end Encoder.Digits

lemma Width.digits {z : Zoom K} {a H D : ℝ} {x : Ω → K} (hx : Width z a x)
    (hd : Digitizes z H D) :
    ∃ s, ∃ d : Digits z H D a s, ∑ i, d.coeff i • d.chunk x i = x := by
  let s := hx.finite.toFinset
  obtain ⟨d⟩ := hd a s
  refine ⟨_, d, ?_⟩
  funext t
  rw [Finset.sum_apply]
  exact d.repr (x t) (hx.finite.mem_toFinset.mpr ⟨t,rfl⟩) (hx.bound t)

end OAI.NumberTheory.RankCircuits.Sharp
