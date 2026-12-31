module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Marks.Chart

/-! # Classifying via clearing; `Bound` proves Positive.classifies -/

@[expose] public section
noncomputable section

/-! ### Clear -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Marks

open Sites Display TopologicalSpace PrimeSpectrum

section

variable {R : Type} [CommRing R] {U : SpecOpen R}
local notation "B" => Reg U
local notation "f" => algebraMap R B

private theorem exists_power {d : R} (hd : IsRegular d) (hu : basicOpen d ≤ U) (x : B) :
    ∃ n : ℕ, f (d ^ n) * x ∈ (1 : Submodule R B) := by
  obtain ⟨n,a,h⟩ := IsLocalization.Away.surj d (Reg.res hu x)
  refine ⟨n, Submodule.mem_one.mpr ⟨a, Reg.res_injective_basic hd hu ?_⟩⟩
  rw [mul_comm _ x, map_mul, AlgHom.commutes, AlgHom.commutes, map_pow, h]

private theorem clear_aux {d : R} (hd : IsRegular d) (hu : basicOpen d ≤ U)
    {I J : Submodule R B} (e : I * J ≤ 1) {z : B} (hz : z ∈ I * J) :
    ∃ n : ℕ, ∀ a, d ^ n ∣ a → ∀ x ∈ I, f a * z * x ∈ (1 : Submodule R B) := by
  refine Submodule.mul_induction_on
    (C := fun z => ∃ n : ℕ, ∀ a, d ^ n ∣ a → ∀ x ∈ I, f a * z * x ∈ (1 : Submodule R B))
    hz ?_ ?_
  swap
  · intro x y p q
    obtain ⟨n,p⟩ := p
    obtain ⟨m,q⟩ := q
    refine ⟨max n m, fun a ha w hw => ?_⟩
    rw [mul_add, add_mul]
    exact add_mem (p a ((pow_dvd_pow _ (le_max_left _ _)).trans ha) w hw)
      (q a ((pow_dvd_pow _ (le_max_right _ _)).trans ha) w hw)
  · intro x hx y hy
    obtain ⟨n,p⟩ := exists_power hd hu x
    refine ⟨n, ?_⟩
    rintro _ ⟨b,rfl⟩ w hw
    have q := Submodule.mul_mem_mul p (e (Submodule.mul_mem_mul hw hy))
    rw [mul_one] at q
    rw [mul_comm _ b, map_mul, mul_assoc, mul_assoc, ← Algebra.smul_def]
    apply Submodule.smul_mem
    rw [mul_assoc x, ← mul_assoc _ x, mul_comm y]
    exact q

theorem clear {d : R} (hd : IsRegular d) (hu : basicOpen d ≤ U)
    {I J : Submodule R B} (e : I * J ≤ 1) (hm : f d ∈ I * J) :
    ∃ n : ℕ, ∀ a, d ^ n ∣ a → ∀ x ∈ I, f a * x ∈ (1 : Submodule R B) := by
  obtain ⟨n,h⟩ := clear_aux hd hu e hm
  refine ⟨n+1, ?_⟩
  rintro _ ⟨b,rfl⟩
  rw [pow_succ, mul_right_comm, map_mul]
  exact h _ (dvd_mul_right _ _)

end

variable {X : Type} [TopologicalSpace X] {k : Type} [CommRing k] {D : Display k}
variable {M : Marks X D} {T : D.Test} {s t : Compacts X} {a b : Pattern X}
variable [IsSite D] {I J : Frac (M.patch s)}

omit [IsSite D] in
theorem Law.raise (h : M.Law) {d : T.base.unop} (ha : a.Profile s)
    (dvd : ∀ x ∈ (M.ord a).on T, d ∣ x) (n : ℕ) :
    ∃ b : Pattern X, b.Profile s ∧ ∀ x ∈ (M.ord b).on T, d ^ n ∣ x := by
  induction n with
  | zero => exact ⟨a, ha, by simp⟩
  | succ n ih =>
    obtain ⟨b,hb,p⟩ := ih
    refine ⟨_, hb.add ha, ?_⟩
    rw [h.add, pow_succ]
    have : (M.ord b).on T * (M.ord a).on T ≤ Ideal.span {d ^ n * d} :=
      Ideal.mul_le.mpr fun _ hx _ hy =>
        Ideal.mem_span_singleton.mpr (mul_dvd_mul (p _ hx) (dvd _ hy))
    exact fun _ hx => Ideal.mem_span_singleton.mp (this hx)


omit [IsSite D] in
theorem Chart.pos_mul_le {K : Frac (M.patch s)} (c : M.Chart T)
    (i : I.GeneratedAt T)
    (h : ∀ x ∈ (M.ord a).on T, ∀ y ∈ I.on T, algebraMap _ _ x * y ∈ K.on T) :
    M.pos s a * I ≤ K := by
  intro Y
  refine (((M.ord a).frac_generated _ T).mul i.generated).only
    (Submodule.mul_le.mpr ?_) (c.reach Y).some
  intro x hx
  obtain ⟨_,h',rfl⟩ := Eqn.mem_raw.mp hx
  exact h _ h'

/-- Clear one factor using any envelope support. -/
theorem Chart.clear (c : M.Chart T) (h : M.Law)
    (i : I.GeneratedAt T) (j : J.GeneratedAt T) (eq : I * J = M.m0 s)
    (ha : (Pattern.baseOn s).Envelope a) :
    ∃ b : Pattern X, b.Profile a.foot ∧ M.pos s b * I ≤ 1 := by
  have dense := c.regular.hasDense s
  have mul : I.on T * J.on T = (M.m0 s).on T := by rw [← mul_on dense i j, eq]
  obtain ⟨d,hd,dvd⟩ := h.sandwich T ha
  have u : basicOpen d ≤ (M.patch s).on T := basicOpen_le_affD hd
  have e : I.on T * J.on T ≤ 1 := by
    rw [mul, ← Frac.one_on_dense dense]
    exact Eqn.frac_le_one _ T
  have mem : algebraMap _ _ d ∈ I.on T * J.on T :=
    mul.symm ▸ Eqn.mem_frac_of_mem hd
  obtain ⟨n,p⟩ := Marks.clear (c.regular.forall_dvd dvd) u e mem
  obtain ⟨b,hb,dvd⟩ := h.raise ⟨rfl,ha.cutoff.continuous⟩ dvd n
  exact ⟨_,hb,c.pos_mul_le i fun x hx y hy =>
    Frac.one_le_on_one _ (p x (dvd _ hx) y hy)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Marks

/-! ### Bound -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Marks

open Sites Display TopologicalSpace CategoryTheory
open scoped CompactlySupported

variable {X : Type} [TopologicalSpace X] {k : Type} [CommRing k] {D : Display k}
variable {M : Marks X D} {T : D.Test} {s t : Compacts X} {a b : Pattern X}
variable {f g : C_c(X, ℝ)} {I J : Frac (M.patch s)}

/-- Lower bound for a fractional ideal, obtainable on the larger designation t. -/
def Bound (M : Marks X D) (t : Compacts X) {s} (I : Frac (M.patch s)) (f : C_c(X, ℝ)) : Prop :=
  s ≤ t ∧ ∃ a b : Pattern X, a.Profile t ∧ b.Profile t ∧
    (∀ x, f x = a x - b x) ∧ M.pos s b * I ≤ M.pos s a

theorem Signed.bound (p : M.Signed s f I) : M.Bound s I f := by
  obtain ⟨_,_,ha,hb,e,q⟩ := p.diff
  exact ⟨le_rfl,_,_,ha,hb,e,((mul_comm ..).trans q).le⟩

theorem Bound.add {u} (p : M.Bound t I f) (q : M.Bound u J g) (h : M.Law) :
    M.Bound (t ⊔ u) (I * J) (f + g) := by
  obtain ⟨st,_,_,ha,hb,e,i⟩ := p
  obtain ⟨-,_,_,hc,hd,e',j⟩ := q
  refine ⟨st.trans le_sup_left,_,_,ha.add' hc,hb.add' hd,fun x => ?_,?_⟩
  · rw [CompactlySupportedContinuousMap.add_apply, e, e']
    exact add_sub_add_comm .. |>.symm
  · rw [h.pos_add, h.pos_add, mul_mul_mul_comm]
    exact mul_le_mul' i j

variable [IsSite D]

theorem Positive.bound_m0 (h : M.Positive T) (p : M.Bound t (M.m0 s) f) : f ≤ 0 := by
  obtain ⟨st,a,b,ha,hb,e,i⟩ := p
  rw [mul_comm, h.clip_pos (st.trans hb.foot.ge)] at i
  have le := h.reflects (h.toChart.reflects s i)
  exact fun x => (e x).le.trans (sub_nonpos.mpr (le.2 x))

theorem Positive.bound_le {u} (h : M.Positive T) (eq : I * J = M.m0 s)
    (p : M.Bound t I f) (q : M.Bound u J (-g)) : f ≤ g := by
  have r := p.add q h.toLaw
  rw [eq] at r
  exact sub_nonpos.mp (h.bound_m0 r)

variable [T2Space X]

theorem Chart.of_bound_zero (c : M.Chart T) (h : M.Law)
    (p : M.Bound t I 0) {x y} (hx : x ∈ (M.m t).on T) (hy : y ∈ I.on T) :
    algebraMap _ _ x * y ∈ (1 : Frac (M.patch s)).on T := by
  obtain ⟨-,a,b,ha,hb,e,i⟩ := p
  obtain rfl : a=b := Pattern.ext' (ha.carrier.trans hb.carrier.symm)
    (fun x => sub_eq_zero.mp (e x).symm)
  obtain ⟨d,hd,hr,dvd⟩ := c.factor h ha hx
  have z := i T (Frac.mul_mem_mul (Eqn.mem_frac_of_mem hd) hy)
  rw [pos, Eqn.frac_on_dense _ (c.regular.hasDense s)] at z
  obtain ⟨v,hv,hv'⟩ := Eqn.mem_raw.mp z
  obtain ⟨w,hw⟩ := dvd v hv
  suffices algebraMap _ _ x * y = algebraMap _ _ w from
    this.symm ▸ Frac.algebraMap_mem_one w
  apply (Reg.regular_algebraMap hr).left
  dsimp only
  rw [mul_left_comm, ← hv', ← map_mul, hw, map_mul]

def BoundedBy (M : Marks X D) {s} (I : Frac (M.patch s)) (f : C_c(X, ℝ)) : Prop :=
  ∀ ⦃a⦄, (Pattern.baseOn s).Envelope a → M.Bound a.foot I f

theorem Chart.le_m0 (c : M.Chart T) (h : M.Law) (p : M.BoundedBy I 0)
    (i : I.GeneratedAt T) (clip : M.m0 s * I = I) :
    I ≤ M.m0 s := by
  have e : I ≤ 1 := by
    rw [← clip]
    refine c.pos_mul_le i fun x hx y hy => ?_
    obtain ⟨a,ha,hx⟩ := h.envelope hx
    exact c.of_bound_zero h (p ha) (h.ord_le_m a T hx) hy
  rw [← clip]
  exact (mul_le_mul' le_rfl e).trans (mul_one _).le


namespace Positive

variable (h : M.Positive T)
include h

omit [IsSite D] in
theorem support (p : M.BoundedBy I f) : tsupport f ⊆ (s : Set X) := by
  refine closure_minimal (fun x hx => ?_) s.isCompact.isClosed
  have le : M.m s ≤ M.m {x} := by
    intro Y y hy
    obtain ⟨a,ha,hy⟩ := h.envelope hy
    have xa : x ∈ a.carrier := by
      by_contra n
      obtain ⟨-,b,c,hb,hc,e,_⟩ := p ha
      have nb : x ∉ b.carrier := hb.carrier.symm ▸ (show x ∉ (a.foot : Set X) from n)
      have nc : x ∉ c.carrier := fun z => n (hc.carrier.subset z)
      exact hx (by rw [e, Pattern.of_notMem nb, Pattern.of_notMem nc, sub_self])
    exact h.m_anti (Set.singleton_subset_iff.mpr xa) Y (h.ord_le_m a Y hy)
  exact (h.reflects le).1 (Set.mem_singleton x)

theorem le_frac (u : M.Auto T) (p : M.BoundedBy I f) (i : IsInvertible (M.m0 s) I) :
    I ≤ M.frac s f := by
  have v := h.fracs h.toLaw
  have hf := h.support p
  have hn : tsupport ⇑(-f) ⊆ (s : Set X) := by
    change tsupport (-⇑f) ⊆ _
    simpa using hf
  have q := (v.pair hf).symm
  have j := q.isInvertible.mul i
  refine q.le_of_mul_le i.1 (h.le_m0 h.toLaw ?_ (u j) j.1)
  intro a ha
  have r := (v.signed hn).bound.add (p ha) h.toLaw
  rwa [neg_add_cancel, sup_eq_right.mpr (show s ≤ a.foot from ha.le.1)] at r

theorem eq_frac (u : M.Auto T) (p : M.BoundedBy I f) (q : M.BoundedBy J (-f))
    (i : InversePair (M.m0 s) I J) : I = M.frac s f :=
  le_antisymm (h.le_frac u p i.isInvertible) (i.symm.antitone
    ((h.fracs h.toLaw).pair (h.support p)).symm (h.le_frac u q i.symm.isInvertible))

theorem clear_bounds (i : I.GeneratedAt T) (j : J.GeneratedAt T)
    (eq : I * J = M.m0 s) (ha : (Pattern.baseOn s).Envelope a) :
    ∃ f, M.Bound a.foot I f ∧ M.Bound a.foot J (-f) := by
  obtain ⟨b,hb,ib⟩ := h.clear h.toLaw i j eq ha
  obtain ⟨c,hc,jc⟩ := h.clear h.toLaw j i ((mul_comm ..).trans eq) ha
  have clip {d} (hd : Pattern.Profile a.foot d) (K : Frac (M.patch s)) :
      (M.m a.foot).frac _ * (M.pos s d * K) = M.pos s d * K := by
    rw [← mul_assoc, pos, ← Eqn.frac_mul, h.m_mul _ hd.foot.ge]
  have le : s ≤ a.foot := ha.le.1
  have prod : M.pos s b * I * (M.pos s c * J) = M.pos s (b+c) := by
    rw [mul_mul_mul_comm, eq, ← h.pos_add, mul_comm,
      h.clip_pos (le.trans (hb.add hc).foot.ge)]
  obtain ⟨d,e,hd,he,add,p,q⟩ := h.factor_frac (hb.add hc)
    ((Eqn.frac_generatedAt _ _ _).mul i) ((Eqn.frac_generatedAt _ _ _).mul j)
    ib jc (clip hb I) (clip hc J) prod
  have pack (z : Pattern X) (hz : Pattern.Profile a.foot z) :
      ∃ f : C_c(X, ℝ), ∀ x, f x = z x :=
    ⟨⟨⟨_,hz.continuous⟩, z.isCompact.of_isClosed_subset (isClosed_tsupport _) z.tsupport_subset⟩,
      fun _ => rfl⟩
  obtain ⟨D,hD⟩ := pack d hd
  obtain ⟨B,hB⟩ := pack b hb
  refine ⟨D-B, ⟨le,_,_,hd,hb,fun x => by rw [←hD,←hB]; rfl, p⟩,
    le,_,_,he,hc,fun x => ?_, q⟩
  have z : d x + e x = b x + c x := congrArg (fun r : Pattern X => r x) add
  change -(D x - B x) = _
  rw [neg_sub, hD,hB, sub_eq_sub_iff_add_eq_add, ← z, add_comm]

theorem classify (u : M.Auto T) (hi : IsInvertible (M.m0 s) I) :
    ∃ f : C_c(X, ℝ), tsupport f ⊆ (s : Set X) ∧ M.frac s f = I := by
  obtain ⟨J,i⟩ := hi.exists_pair
  obtain ⟨_,ha,_⟩ := h.envelope (zero_mem ((M.m s).on T))
  obtain ⟨f,p,q⟩ := h.clear_bounds (u hi) (u i.symm.isInvertible) i.mul_eq ha
  have z {a} (ha : (Pattern.baseOn s).Envelope a) :
      M.Bound a.foot I f ∧ M.Bound a.foot J (-f) := by
    obtain ⟨g,r,l⟩ := h.clear_bounds (u hi) (u i.symm.isInvertible) i.mul_eq ha
    obtain rfl : f = g := le_antisymm (h.bound_le i.mul_eq p l) (h.bound_le i.mul_eq r q)
    exact ⟨r,l⟩
  have w : M.BoundedBy I f := fun _ ha => (z ha).1
  exact ⟨f, h.support w, (h.eq_frac u w (fun _ ha => (z ha).2) i).symm⟩

theorem classifies (u : M.Auto T) : M.Classifies where
  toFracs := h.fracs h.toLaw
  ord_le_iff := ⟨h.reflects, fun p => h.anti p⟩
  largest := h.largest
  reflects := h.toChart.reflects
  generated i := Frac.locallyGenerated_of_all fun Y => (u i).pull (h.reach Y).some
  classify := h.classify u

end Positive
end OAI.NumberTheory.Langlands.FundamentalCurve.Marks
