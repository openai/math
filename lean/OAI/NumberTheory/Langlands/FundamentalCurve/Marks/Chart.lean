module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Marks.Frac
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.FracDense
public import OAI.NumberTheory.Langlands.FundamentalCurve.Marks.Classification

/-! # Inverting positive profiles; positive factorization criterion -/

@[expose] public section
noncomputable section

/-! ### Chart -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Marks

open Sites Display TopologicalSpace CategoryTheory
open scoped CompactlySupported

variable {X : Type} [TopologicalSpace X] {k : Type} [CommRing k] {D : Display k}
variable {M : Marks X D} {T : D.Test} {s t : Compacts X} {a b : Pattern X}

theorem Regular.hasDense (c : M.Regular T) (s) : (M.patch s).HasDense T := by
  obtain ⟨d, hd, hr⟩ := c (.baseOn s)
  exact ⟨d, hr, basicOpen_le_affD hd⟩

theorem Regular.forall_dvd (c : M.Regular T) {d : T.base.unop}
    (hd : ∀ x ∈ (M.ord b).on T, d ∣ x) : IsRegular d := by
  obtain ⟨_, hx, hr⟩ := c b
  obtain ⟨_, rfl⟩ := hd _ hx
  exact hr.of_mul_left

namespace Chart

variable (c : M.Chart T)
include c

theorem le_iff {I J : D.Eqn} : I ≤ J ↔ I.on T ≤ J.on T := by
  refine ⟨fun h => h T, fun h Y => ?_⟩
  obtain ⟨f⟩ := c.reach Y
  rw [← I.map f, ← J.map f]
  exact Ideal.map_mono h

theorem frac_le_iff {U : D.Patch} {I J : Frac U} (i : I.GeneratedAt T) :
    I ≤ J ↔ I.on T ≤ J.on T :=
  ⟨fun h => h T, fun h Y => i.only h (c.reach Y).some⟩



theorem frac_le {U : D.Patch} {I : D.Eqn} {J : Frac U}
    (h : ∀ x ∈ I.on T, algebraMap _ _ x ∈ J.on T) : I.frac U ≤ J := by
  intro Y
  refine (I.frac_generated U T).only ?_ (c.reach Y).some
  intro _ hz
  obtain ⟨_, hx, rfl⟩ := Eqn.mem_raw.mp hz
  exact h _ hx

theorem reflects [IsSite D] (s) {I J : D.Eqn}
    (e : I.frac (M.patch s) ≤ J.frac (M.patch s)) : I ≤ J := by
  have hd := c.regular.hasDense s
  apply c.le_iff.mpr
  intro x hx
  have hx' := e T (Eqn.mem_frac_of_mem hx)
  rw [J.frac_on_dense hd] at hx'
  obtain ⟨_, hy, h⟩ := Eqn.mem_raw.mp hx'
  rwa [← hd.injective h]

variable [T2Space X]

theorem factor (h : M.Law) (ha : a.Profile s) {x} (hx : x ∈ (M.m s).on T) :
    ∃ d ∈ (M.ord a).on T, IsRegular d ∧ ∀ y ∈ (M.ord a).on T, d ∣ x * y := by
  obtain ⟨U, hU, hx⟩ := h.envelope hx
  have env : a.Envelope (U + a) := by
    refine ⟨⟨hU.cutoff.continuous.add ha.continuous, (U+a).tsupport_subset.antisymm ?_⟩, ?_⟩
    · rw [Pattern.carrier_add, ha.carrier, Set.union_eq_self_of_subset_right (show (s : Set X) ⊆ _ from hU.le.1),
        ← hU.cutoff.tsupport_eq]
      exact closure_mono fun y hy => (add_pos_of_pos_of_nonneg
        ((U.nonneg y).lt_of_ne' hy) (a.nonneg y)).ne'
    · exact fun y hy => lt_add_of_pos_left _ (hU.margin y (ha.carrier.subset hy))
  obtain ⟨d, hd, e⟩ := h.sandwich T env
  have hr := c.regular.forall_dvd e
  have hdvd : ∀ y ∈ (M.ord a).on T, d ∣ x * y := by
    intro y hy
    apply e
    rw [h.add]
    exact Ideal.mul_mem_mul hx hy
  exact ⟨d, hd, hr, hdvd⟩

private theorem divide (h : M.Law) (ha : a.Profile s) :
    M.m0 s ≤ M.pos s a * Frac.colon 1 (M.pos s a) := by
  apply c.frac_le
  intro x hx
  have hp : (M.patch s).on T ≤ affD ((M.ord a).on T) := by
    rw [← ha.foot, ← h.patch]
  obtain ⟨d, hd, hr, hdvd⟩ := c.factor h ha hx
  obtain ⟨z, hz⟩ := Reg.dvd_of_mul hr _ hdvd hp
  rw [hz]
  refine Frac.mul_mem_mul (Eqn.mem_frac_of_mem hd)
    (Frac.mem_colon.mpr (Eqn.frac_multiplies.mpr fun y hy => ?_))
  obtain ⟨w, hw⟩ := hdvd y hy
  suffices z * algebraMap _ _ y = algebraMap _ _ w from
    this.symm ▸ Frac.algebraMap_mem_one w
  apply (Reg.regular_algebraMap hr).left
  dsimp only
  rw [← mul_assoc, ← hz, ← map_mul, ← map_mul, hw]

theorem fracs (h : M.Law) : M.Fracs where
  toLaw := h
  inv {s a} ha := by
    refine ⟨h.clip_pos ha.foot.ge, M.m0 s * Frac.colon 1 (M.pos s a), ?_, ?_⟩
    · rw [mul_left_comm]
      refine le_antisymm ((mul_le_mul' le_rfl ?_).trans (mul_one _).le) ?_
      · rw [mul_comm]
        exact Frac.colon_mul_le _ _
      · exact (h.m0_idem s).ge.trans (mul_le_mul' le_rfl (c.divide h ha))
    · rw [← mul_assoc, h.m0_idem]

end Chart
end OAI.NumberTheory.Langlands.FundamentalCurve.Marks

/-! ### Positive -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Marks

open Sites Display TopologicalSpace CategoryTheory
open scoped CompactlySupported

variable {X : Type} [TopologicalSpace X] {k : Type} [CommRing k] {D : Display k}
variable {M : Marks X D} {T : D.Test} {s t : Compacts X} {a b : Pattern X}

/-- An ordinary ideal on the chart stable under chart row operations
(more precisely: all chart endomorphisms, into). -/
def Stable (T : D.Test) (P : Ideal T.base.unop) : Prop :=
  ∀ (f : T ⟶ T), ∀ x ∈ P, coeff (baseMap f) x ∈ P

/-- Positive factor criterion for classification. -/
structure Positive (M : Marks X D) (T : D.Test) : Prop extends M.Law, M.Chart T where
  reflects {a b : Pattern X} : M.ord b ≤ M.ord a → a ≤ b
  largest {s : Compacts X} {I} : Eqn.patch I ≤ M.patch s → I ≤ M.m s
  factorization {t : Compacts X} {a : Pattern X} (ha : a.Profile t)
    {P Q : Ideal T.base.unop} (hp : Stable T P) (hq : Stable T Q)
    (cp : (M.m t).on T * P = P) (cq : (M.m t).on T * Q = Q)
    (eq : P * Q = (M.ord a).on T) :
    ∃ b c : Pattern X, b.Profile t ∧ c.Profile t ∧ b+c=a ∧
      P ≤ (M.ord b).on T ∧ Q ≤ (M.ord c).on T

/-- Automatic generation needed on a chart. -/
def Auto (M : Marks X D) (T : D.Test) : Prop :=
  ∀ ⦃s I⦄, IsInvertible (M.m0 s) I → I.GeneratedAt T


/-- Ordinary elements of "I" on chart. -/
def intPart {U : D.Patch} (T : D.Test) (I : Frac U) : Ideal T.base.unop :=
  Submodule.comap (Algebra.linearMap _ _) (I.on T)

variable {U : D.Patch} {I J : Frac U}

theorem mem_int {x : T.base.unop} : x ∈ intPart T I ↔ algebraMap _ _ x ∈ I.on T := Iff.rfl

theorem stable_int (I : Frac U) : Stable T (intPart T I) := by
  intro f x hx
  rw [mem_int, ← U.pull_algebraMap]
  exact I.pull_mem f hx

variable [IsSite D]

theorem int_frac (d : U.HasDense T) (I : D.Eqn) :
    intPart T (I.frac U) = I.on T := by
  refine le_antisymm ?_ (fun _ hx => Eqn.mem_frac_of_mem hx)
  intro x hx
  rw [mem_int, I.frac_on_dense d] at hx
  obtain ⟨_, hy, h⟩ := Eqn.mem_raw.mp hx
  rwa [← d.injective h]

theorem exists_of_le_one (d : U.HasDense T) (e : I ≤ 1) {x} (hx : x ∈ I.on T) :
    ∃ a ∈ intPart T I, algebraMap _ _ a = x := by
  rw [← Eqn.frac_one] at e
  have hy := e T hx
  rw [Eqn.frac_on_dense _ d] at hy
  obtain ⟨a, _, rfl⟩ := Eqn.mem_raw.mp hy
  exact ⟨a, hx, rfl⟩

theorem int_le (c : M.Chart T) (d : U.HasDense T) (i : I.GeneratedAt T)
    (e : I ≤ 1) {J : D.Eqn} (le : intPart T I ≤ J.on T) : I ≤ J.frac U := by
  apply (c.frac_le_iff i).mpr
  intro x hx
  obtain ⟨_, hy, rfl⟩ := exists_of_le_one d e hx
  exact Eqn.mem_frac_of_mem (le hy)

theorem mul_on (d : U.HasDense T) (i : I.GeneratedAt T) (j : J.GeneratedAt T) :
    (I * J).on T = I.on T * J.on T :=
  (i.generated.mul j.generated).eq_dense d


theorem map_int (d : U.HasDense T) (e : I ≤ 1) :
    Submodule.map (Algebra.ofId _ _).toLinearMap (intPart T I) = I.on T :=
  le_antisymm (Submodule.map_le_iff_le_comap.mpr le_rfl)
    (fun _ hx => Submodule.mem_map.mpr (exists_of_le_one d e hx))

theorem mul_int (d : U.HasDense T) (i : I.GeneratedAt T) (j : J.GeneratedAt T)
    (e : I ≤ 1) (e' : J ≤ 1) :
    intPart T I * intPart T J = intPart T (I * J) := by
  refine Submodule.map_injective_of_injective
    (f := (Algebra.ofId T.base.unop (U.sections T)).toLinearMap) d.injective ?_
  rw [Submodule.map_mul, map_int d e, map_int d e',
    map_int d ((mul_le_mul' e e').trans (mul_one _).le), mul_on d i j]

theorem clip_int (d : U.HasDense T) (i : I.GeneratedAt T) (e : I ≤ 1)
    {J : D.Eqn} (clip : J.frac U * I = I) :
    J.on T * intPart T I = intPart T I := by
  rw [← int_frac d J, mul_int d (J.frac_generatedAt _ _) i (J.frac_le_one) e, clip]

theorem Positive.factor_frac (h : M.Positive T) {I J : Frac (M.patch s)}
    (ha : a.Profile t) (i : I.GeneratedAt T) (j : J.GeneratedAt T) (e : I ≤ 1) (e' : J ≤ 1)
    (clip : (M.m t).frac _ * I = I) (clip' : (M.m t).frac _ * J = J)
    (eq : I * J = M.pos s a) :
    ∃ b c : Pattern X, b.Profile t ∧ c.Profile t ∧ b+c=a ∧
      I ≤ M.pos s b ∧ J ≤ M.pos s c := by
  have hd := h.regular.hasDense s
  have p : intPart T I * intPart T J = (M.ord a).on T := by
    rw [mul_int hd i j e e', eq, pos, int_frac hd]
  obtain ⟨_,_, hb,hc,add,ip,iq⟩ := h.factorization ha (stable_int I) (stable_int J)
    (clip_int hd i e clip) (clip_int hd j e' clip') p
  exact ⟨_,_,hb,hc,add,int_le h.toChart hd i e ip, int_le h.toChart hd j e' iq⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Marks
