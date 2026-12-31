module

public import OAI.NumberTheory.Langlands.Reel.Stage.Swivel
public import OAI.NumberTheory.Langlands.Reel.Hidden

/-!
# Growing conjugacy classes from equivariant wings

No restriction to finite-index subgroups. Just add up
over the orbit modulo one word and use the original center.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel
open Filter _root_.Matrix Set _root_.MeasureTheory

def kin {L : Type} [Group L] (f : L) := {x | IsConj f x}

lemma kin_conj {L : Type} [Group L] (f a : L) : a * f * a⁻¹ ∈ kin f :=
  isConj_iff.mpr ⟨a,rfl⟩

def kinShift {L : Type} [Group L] (f a : L) : kin f ≃ kin f :=
  (MulAut.conj a).toEquiv.subtypeEquiv fun x =>
    let e : IsConj x ((MulAut.conj a).toEquiv x) := kin_conj x a
    ⟨fun h => IsConj.trans h e,fun h => IsConj.trans h e.symm⟩

namespace Stage

open ArithmeticGeometry.Langlands

variable {D : Hub} {n m : ℕ} {G : Type} [Group G]
    {b : Stage (integers D.K) G n m} {u : G} {l k : ℕ}

def Winging (b : Stage (integers D.K) G n m) {L : Type} [Group L]
    (φ : G →* L) (a : L) (w : L → Wing D n m k) : Prop :=
  ∀ x ∈ kin a, ∀ g,
    w (φ g * x * (φ g)⁻¹) = (b.V g).map (Word.mk k) * w x + (b.C g).map (Word.mk k)


lemma Centered.winging (h : b.Centered u)
    {L : Type} [Group L] {φ : G →* L} (s : Function.Surjective φ)
    {a z : L} (e : IsConj a z) {X} {w : L → Wing D n m k}
    (hw : ∀ g, w (φ g * z * (φ g)⁻¹) = (b.turn g X).map (Word.mk k)) :
    b.Winging φ a w := by
  intro x hx g
  obtain ⟨c,rfl⟩ := isConj_iff.mp (e.symm.trans hx)
  obtain ⟨g',rfl⟩ := s c
  rw [show φ g * (φ g' * z * _) * _ = φ (g*g') * z * (φ (g*g'))⁻¹ by rw [map_mul]; group,
    hw,hw,h.turn_mul,map_turn]

lemma Centered.count (h : b.Centered u) (t : Firm l (1 - b.V u))
    {L : Type} [Group L] [Finite L] {φ : G →* L} {a}
    {w : L → Wing D n m k} (r : b.Winging φ a w) (pos : 0 < m) :
    Word.mk k (((D.ℓ.val^l * Nat.card (kin a) : ℕ) : integers D.K)) = 0 := by
  let := Fintype.ofFinite (kin a)
  let X := ∑ i : kin a, w i
  have e g : X = (b.V g).map (Word.mk k) * X +
      Nat.card (kin a) • (b.C g).map (Word.mk k) := by
    unfold X
    conv => lhs; rw [← (kinShift a (φ g)).sum_comp]
    rw [Matrix.mul_sum,Nat.card_eq_fintype_card,← Finset.card_univ,
      ← Finset.sum_const,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => r _ i.property g
  have z : (D.ℓ.val^l : ℕ) • X = 0 := by
    apply t.kill
    rw [Matrix.map_sub _ (map_sub _),Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.sub_mul,Matrix.one_mul,sub_eq_zero]
    simpa [h.center] using e u
  let j : Fin m := ⟨_,pos⟩
  obtain ⟨g,i,d⟩ := h.detect j
  have e' := congrArg ((D.ℓ.val^l : ℕ) • ·) (e g)
  rw [z,smul_add,← Matrix.mul_smul,z,Matrix.mul_zero,zero_add,← mul_smul] at e'
  have eq := congrFun (congrFun e'.symm i) j
  -- keep nsmul on entries
  change (_ : ℕ) • Word.mk k (b.C g i j) = 0 at eq
  simpa [d,nsmul_eq_mul] using eq

lemma Centered.thinning (h : b.Centered u) (pos : 0 < m) (N : ℕ) :
    ∀ᶠ k in atTop, ∀ {L : Type} [Group L] [Finite L] {φ : G →* L} {a} {w : L → Wing D n m k},
      b.Winging φ a w → N < Nat.card (kin a) := by
  obtain ⟨l,t⟩ := exists_firm h.det
  have r : ∀ᶠ k in atTop, ∀ i : Set.Icc 1 N,
      Word.mk k (((D.ℓ.val^l * i.val : ℕ) : integers D.K)) ≠ 0 := by
    refine eventually_all.mpr fun i => survives (Nat.cast_ne_zero.mpr ?_)
    exact mul_ne_zero (pow_ne_zero _ D.ℓ.property.ne_zero) (Nat.ne_zero_of_lt i.property.1)
  filter_upwards [r] with k hk L _ _ φ a w hw
  have : Nonempty (kin a) := ⟨⟨a,IsConj.refl a⟩⟩
  exact lt_of_not_ge fun e => hk ⟨_,Nat.card_pos,e⟩ (h.count t hw pos)

end Stage

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    (C : Reel K) (k : ℕ) (p : Nat.Primes)

def initial : C.A k := (C.label k (C.phi k p))⁻¹

lemma geom_formula (g) : C.geom k p g = C.label k g * C.initial k p * (C.label k g)⁻¹ := by
  simp [geom,initial,mul_assoc]

def kinCell (x : C.A k) : Set (Phase (C.G k) p) :=
  {w | C.record k (C.flag k w) = x}

lemma kinCell_mass {x y : C.A k} (h : IsConj x y) :
    (phaseMeasure (C.G k) p) (C.kinCell k p x) = (phaseMeasure (C.G k) p) (C.kinCell k p y) := by
  obtain ⟨a,rfl⟩ := isConj_iff.mp h
  obtain ⟨g,rfl⟩ := C.label_surjective k a
  rw [phaseMeasure,(MeasurableEmbedding.subtype_coe (measurableSet_phaseSet ..)).comap_apply,
    (MeasurableEmbedding.subtype_coe (measurableSet_phaseSet ..)).comap_apply]
  let z : TimeGroup (C.G k) := (1,g)
  conv => rhs; rw [← measure_preimage_mul _ z]
  congr 1
  ext w
  have e (i) (v : TimeGroup (C.G k)) :
      v ∈ Subtype.val '' C.kinCell k p i ↔ v ∈ phaseSet _ p ∧ C.geom k p v.2 = i := by
    exact ⟨by rintro ⟨u,hu,rfl⟩; exact ⟨u.property,hu⟩,fun h => ⟨⟨v,h.1⟩,h.2,rfl⟩⟩
  have r : C.geom k p (z*w).2 = C.label k g * C.geom k p w.2 * (C.label k g)⁻¹ := by
    simp [geom_formula,z,mul_assoc]
  simp only [e,mem_preimage,r,mul_left_inj,mul_right_inj]
  simp [z,phaseSet]

lemma kinCell_bound (x : C.A k) :
    Nat.card (kin (C.initial k p)) * (phaseMeasure (C.G k) p).real (C.kinCell k p x) ≤
      logPrime p := by
  rcases (C.kinCell k p x).eq_empty_or_nonempty with e | ⟨w,r⟩
  · simpa [e] using (logPrime_pos p).le
  have h : IsConj (C.initial k p) x := by
    change C.geom k p w.val.2 = x at r
    rw [← r,geom_formula]
    exact kin_conj _ _
  let I := kin (C.initial k p)
  let := Fintype.ofFinite I
  rw [← phaseMeasure_real_univ (G := C.G k)]
  refine le_of_eq_of_le ?_ (measureReal_mono (subset_univ (⋃ i : I, C.kinCell k p i)))
  rw [measureReal_iUnion_fintype,Nat.card_eq_fintype_card,← nsmul_eq_mul,
    ← Finset.card_univ,← Finset.sum_const]
  · exact Finset.sum_congr rfl fun i _ => congrArg ENNReal.toReal (C.kinCell_mass k p (h.symm.trans i.property))
  · exact fun i j ne => disjoint_left.mpr fun _ a b => ne (Subtype.ext (Eq.trans (Eq.symm a) b))
  · exact fun i => (isClosed_eq ((C.continuous_record k).comp (C.continuous_flag k)) continuous_const).measurableSet

end OAI.NumberTheory.Langlands.Reel
