module

public import Mathlib.Topology.LocallyConstant.Basic
public import OAI.AlgebraicGeometry.Langlands.Affinoid.Pushout
public import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints
public import OAI.AlgebraicGeometry.Langlands.Affinoid.Rational
public import OAI.AlgebraicGeometry.Langlands.Ban

/-!
# Working up to finite affinoid covers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Roam

open AlgebraicGeometry.Langlands

open Affinoid Set

variable (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

structure House where
  alg : AffinoidAlg K
  [ne : Nontrivial alg]

variable {K}

instance : CoeSort (House K) Type := ⟨fun A => A.alg⟩

attribute [instance] House.ne

structure Door (A : House K) where
  obj : House K
  res : A →ₐ[K] obj
  region : Set (Berk A)
  dom : IsDom region res

variable {A : House K}

def Door.id (A : House K) : Door A := ⟨A,_,_,.id⟩

def Door.more (i : Door A) (j : Door i.obj) : Door A :=
  ⟨_,_,_, j.dom.comp i.dom⟩

def Around (A : House K) (p : Door A → Prop) : Prop :=
  ∃ (I : Type) (_ : Finite I) (d : I → Door A),
    (∀ x, ∃ i, x ∈ (d i).region) ∧ ∀ i, p (d i)

namespace Around

variable {p q : Door A → Prop}

lemma single (h : p (.id _)) : Around A p :=
  ⟨Unit, inferInstance, fun _ => .id _, fun _ => ⟨(), trivial⟩, fun _ => h⟩

lemma mono (h : Around A p) (f : ∀ i, p i → q i) : Around A q := by
  obtain ⟨I,_,d,c,m⟩ := h
  exact ⟨I, inferInstance, d,c, fun i => f _ (m i)⟩

lemma bind (h : Around A p) (f : ∀ i, p i → Around i.obj (fun j => q (i.more j))) :
    Around A q := by
  obtain ⟨I,_,d,c,m⟩ := h
  choose J _ e l n using fun i => f (d i) (m i)
  refine ⟨Sigma J, inferInstance, fun a => (d a.1).more (e a.1 a.2), ?_, fun a => n _ _⟩
  intro x
  obtain ⟨i,u⟩ := c x
  obtain ⟨y,rfl⟩ := (d i).dom.surj u
  obtain ⟨j,v⟩ := l i y
  exact ⟨⟨i,j⟩,y,v,rfl⟩

lemma regions {I : Type} [Finite I] (U : I → Set (Berk A))
    (r : ∀ i, IsRegion K (U i)) (c : ∀ x, ∃ i, x ∈ U i)
    (m : ∀ i (d : Door A), d.region = U i → p d) : Around A p := by
  have ne (i : {i // (U i).Nonempty}) : Nontrivial (r i).alg :=
    let ⟨_,w⟩ := i.2
    let ⟨y,_⟩ := (r i).isDom.surj w
    y.nontrivial
  refine ⟨{i // (U i).Nonempty}, inferInstance,
    fun i => ⟨House.mk _ (ne := ne i),_,_, (r i).isDom⟩, ?_, fun i => m _ _ rfl⟩
  intro x
  obtain ⟨i,u⟩ := c x
  exact ⟨⟨i,x,u⟩,u⟩

end Around

variable [IsAlgClosed K] {D : Type*} [TopologicalSpace D]

/-- Joint conditioning needed on a label parameter D. -/
def Clear (A : House K) (f : D → (A →ₐ[K] K) → ℝ) : Prop :=
  IsLocallyConstant f ∧ ∀ x, ∃ g : Berk A → ℝ, Continuous g ∧ ∀ z, g (Berk.pt z) = f x z

lemma clear {f : D → (A →ₐ[K] K) → ℝ}
    (h : Around A fun d => Clear d.obj (fun x z => f x (z.comp d.res))) : Clear A f := by
  obtain ⟨I,_,d,c,m⟩ := h
  constructor
  · refine (IsLocallyConstant.iff_eventually_eq f).mpr fun x => ?_
    filter_upwards [Filter.eventually_all.mpr
      (fun i => (IsLocallyConstant.iff_eventually_eq _).mp (m i).1 x)] with y k
    funext z
    obtain ⟨i,t⟩ := c (Berk.pt z)
    obtain ⟨w,rfl⟩ := (d i).dom.surj_pt t
    exact congrFun (k i) w
  intro x
  choose g t n using fun i => (m i).2 x
  choose a u using fun z => c z
  choose b q using fun z => (d (a z)).dom.surj (u z)
  let v (z) := g (a z) (b z)
  have eq (i j) (l r) (e : Berk.map (d i).res l = Berk.map (d j).res r) : g i l = g j r := by
    obtain ⟨B,y,h⟩ := (d i).dom.isRegion.preimage (d j).res
    obtain ⟨s,p⟩ := (d i).dom.exists_pushout h
    have k : r ∈ Berk.map (d j).res ⁻¹' (d i).region := by
      rw [mem_preimage, ← e]; exact (d i).dom.mem _
    obtain ⟨w,rfl⟩ := h.surj k
    have : l = Berk.map s w := (d i).dom.injective (by rw [e, ← Berk.map_comp,
      ← p.eqn, Berk.map_comp])
    subst l
    refine (Berk.denseRange_pt (K := K)).induction_on w
      (isClosed_eq ((t i).comp (Berk.continuous_map s))
        ((t j).comp (Berk.continuous_map y))) ?_
    intro z
    simp only [Berk.map_pt, n, AlgHom.comp_assoc, p.eqn]
  have edge (i l) : v (Berk.map (d i).res l) = g i l := eq _ _ _ _ (q _)
  refine ⟨v, continuous_iff_isClosed.mpr (fun S hs => ?_), fun z => ?_⟩
  · have E : v ⁻¹' S = ⋃ i, Berk.map (d i).res '' (g i ⁻¹' S) := by
      ext l
      rw [mem_preimage, mem_iUnion]
      exact ⟨fun h => ⟨a l, b l, h, q l⟩, by rintro ⟨i,r,h,rfl⟩; rwa [edge]⟩
    rw [E]
    exact isClosed_iUnion_of_finite fun i =>
      (d i).dom.isClosedEmbedding.isClosedMap _ (hs.preimage (t i))
  · obtain ⟨i,k⟩ := c (Berk.pt z)
    obtain ⟨w,rfl⟩ := (d i).dom.surj_pt k
    rw [← Berk.map_pt, edge, n]

omit [CompleteSpace K] [IsAlgClosed K] in
private lemma same {x y : K} (h : dist x y < ‖x‖) : ‖x‖ = ‖y‖ := by
  rw [dist_comm, ← dist_zero_right x] at h
  rw [← dist_zero_right x, ← dist_zero_right y,
    IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ _ _ h.ne, max_eq_right h.le]

lemma ban_unit {f : Ban K A} {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c ≤ ‖Ban.eval x f‖) : IsUnit f := by
  have ac : Ban.Approx fun x => (Ban.eval x f)⁻¹ := by
    intro ε hε
    obtain ⟨δ,d,u⟩ := exists_between (lt_min hc (show 0 < ε*(c*c) by positivity))
    obtain ⟨n,a,g,r⟩ := Ban.approx f δ d
    have e (x) : ‖Ban.eval x f‖ = ‖g x‖ :=
      same ((r x).2.trans_lt ((lt_min_iff.mp u).1.trans_le (h x)))
    have b (x) := hc.trans_le (h x)
    have l (x) := norm_pos_iff.mp ((b x).trans_eq (e x))
    have t := (isUnit_iff K a).mpr (fun x => (r x).1 ▸ pow_ne_zero _ (l x))
    refine ⟨n, ↑t.unit⁻¹, fun x => (g x)⁻¹, fun x => ⟨?_,?_⟩⟩
    · rw [inv_pow, (r x).1]
      exact inv_eq_of_mul_eq_one_right (by rw [← map_mul, t.mul_val_inv, map_one])
    · rw [dist_inv_inv₀ (norm_pos_iff.mp (b x)) (l x), ← e x]
      exact (div_le_iff₀ (mul_pos (b x) (b x))).mpr <| (r x).2.trans <|
        (lt_min_iff.mp u).2.le.trans (by gcongr <;> apply h)
  obtain ⟨g,e⟩ := Ban.exists_of_approx ac
  exact isUnit_iff_exists_inv.mpr ⟨g, by
    ext x
    rw [map_mul, e, mul_inv_cancel₀ (norm_pos_iff.mp (hc.trans_le (h x))), map_one]⟩

lemma champion {I : Type} [Finite I] [Nonempty I]
    (f : I → Ban K A) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, ∃ i, c ≤ ‖Ban.eval x (f i)‖) :
    Around A fun d => ∃ i, ∀ y,
      c ≤ ‖Ban.eval y (Ban.map d.res (f i))‖ ∧
      ∀ j, ‖Ban.eval y (Ban.map d.res (f j))‖ ≤ ‖Ban.eval y (Ban.map d.res (f i))‖ := by
  choose n b g r using fun i => Ban.approx (f i) _ (half_pos hc)
  obtain ⟨k,m⟩ := Finite.exists_max n
  let q := ringExpChar K
  have p : 0 < q ^ n k := pow_pos (by unfold q; exact le_max_right (ringChar K) 1) _
  let a (i) := b i ^ (q ^ (n k - n i))
  have e (x : A →ₐ[K] K) (i) : Berk.pt x (a i) = ‖g i x‖ ^ (q ^ n k) := by
    change ‖x (_ ^ _)‖ = _
    rw [map_pow, ← (r i x).1, ← pow_mul, ← pow_add, Nat.add_sub_of_le (m i), norm_pow]
  have exact_ (x i) (l : c ≤ ‖Ban.eval x (f i)‖) : ‖Ban.eval x (f i)‖ = ‖g i x‖ :=
    same ((r i x).2.trans_lt ((half_lt_self hc).trans_le l))
  have lower (x : Berk A) : ∃ j, c ^ (q ^ n k) ≤ x (a j) := by
    refine (Berk.denseRange_pt (K := K)).induction_on x ?_ ?_
    · rw [ofPred_exists]
      exact isClosed_iUnion_of_finite fun _ => isClosed_le continuous_const (Berk.continuous_eval _)
    · intro z
      obtain ⟨j,l⟩ := h z
      exact ⟨j, by rw [e, ← exact_ _ _ l]; gcongr⟩
  refine Around.regions (fun i => rat a fun _ => a i) ?_ (fun x => Finite.exists_max (x ∘ a)) ?_
  · intro i
    refine isRegion_rat _ _ _ fun x z _ => ?_
    obtain ⟨j,l⟩ := lower x
    exact ((pow_pos hc _).trans_le (l.trans (z j))).ne'
  intro i d t
  refine ⟨i, fun y => ?_⟩
  simp only [Ban.eval_map]
  let z := y.comp d.res
  have v := d.dom.mem (Berk.pt y)
  rw [Berk.map_pt, t] at v
  obtain ⟨j,rj⟩ := lower (Berk.pt z)
  have hi : c ≤ ‖g i z‖ :=
    le_of_pow_le_pow_left₀ p.ne' (norm_nonneg _) (by rw [← e]; exact rj.trans (v j))
  rw [← same (x := g i z) (y := Ban.eval z (f i)) (by
    rw [dist_comm]; exact (r i z).2.trans_lt ((half_lt_self hc).trans_le hi))]
  refine ⟨hi,fun l => ?_⟩
  by_contra! hl
  exact (v l).not_gt (by rw [e, e, ← exact_ _ _ (hi.trans hl.le)]; gcongr)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Roam
