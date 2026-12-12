module

public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.FrobeniusProbes
public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.LinearExtension

/-!
# Scalar probes

We prove existence of bounded probes given a reduction with a suitable
transcendence basis (we only require that its lifts be algebraically
independent at each index).

Set A = k[T] for variables indexing that basis, K = k(T) a subfield of G,
B the internal polynomials of degree O(q), with A acting by q-powers.
First obtain probes with values in K by lifting our polynomial probes
for A → B. These are controlled on the B-span of a finite list of elements
of G spanning over K. We prove an expansion lemma: after clearing
denominators any internal box lies in that B-span, with controlled degrees.
Thus these probes send boxes to finite-dimensional k-vector spaces.

Finally pass from K to G by a finite-extension device.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth
open Filter MvPolynomial


section Expansion

variable {k G σ ι : Type} [Field k] [Field G] [Algebra k G] [Fintype ι]

/-- Combinations of e with coefficients of bounded polynomial degree. -/
def combos (ev : MvPolynomial σ k →ₐ[k] G) (e : ι → G) (n : ℕ) : Submodule k G where
  carrier := {x | ∃ b : ι → MvPolynomial σ k, (∀ l, (b l).totalDegree ≤ n) ∧
    x = ∑ l, ev (b l) * e l}
  zero_mem' := ⟨fun _ => 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
    exact ⟨fun l => b l + c l,
      fun l => (totalDegree_add ..).trans (max_le (hb l) (hc l)),
      by simp [add_mul, Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro a _ ⟨b, hb, rfl⟩
    exact ⟨fun l => a • b l, fun l => (totalDegree_smul_le ..).trans (hb l),
      by simp [Finset.smul_sum]⟩

variable {ev : MvPolynomial σ k →ₐ[k] G} {e : ι → G}

theorem combos_mul {n m : ℕ} {p : MvPolynomial σ k} (hp : p.totalDegree ≤ n)
    {x : G} (hx : x ∈ combos ev e m) :
    ev p * x ∈ combos ev e (n+m) := by
  obtain ⟨b, hb, rfl⟩ := hx
  exact ⟨fun l => p * b l,
    fun l => (totalDegree_mul ..).trans (add_le_add hp (hb l)),
    by simp [Finset.mul_sum, mul_assoc]⟩

theorem mem_combos_of_pow (s : Set G) (he : 1 ∈ Set.range e)
    {d : G} {C : ℕ}
    (h : ∀ t ∈ s, ∀ l, d * (t * e l) ∈ combos ev e C)
    {n : ℕ} {x : G} (hx : x ∈ Submodule.span k s ^ n) :
    d ^ n * x ∈ combos ev e (C*n) := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at hx
    rw [pow_zero, one_mul]
    suffices 1 ≤ combos ev e (C*0) from this hx
    rw [Submodule.one_le]
    obtain ⟨l, hl⟩ := he
    classical
    exact ⟨fun j => if j = l then 1 else 0,
      fun j => by dsimp; split <;> simp, by simp [apply_ite, hl]⟩
  | succ n ih =>
    rw [pow_succ] at hx
    rw [pow_succ, Nat.mul_succ]
    refine Submodule.mul_induction_on hx (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · have hy' (l) : d * (y * e l) ∈ combos ev e C := by
        induction hy using Submodule.span_induction with
        | mem _ hy => exact h _ hy l
        | zero => simp
        | add _ _ _ _ hy hz =>
          rw [add_mul, mul_add]
          exact Submodule.add_mem _ hy hz
        | smul a _ _ hy =>
          rw [smul_mul_assoc, mul_smul_comm]
          exact Submodule.smul_mem _ _ hy
      obtain ⟨b, hb, hb'⟩ := ih hx
      rw [show d ^ n * d * (x * y) = (d ^ n * x) * (d * y) by ac_rfl, hb', Finset.sum_mul]
      apply Submodule.sum_mem
      intro l _
      rw [mul_assoc, mul_comm (e l), mul_assoc d]
      exact combos_mul (hb l) (hy' l)
    · rw [mul_add]
      exact Submodule.add_mem _ hx hy

end Expansion

/-- Clear denominators simultaneously in a spanning family. -/
theorem clear_denoms (A : Type) {K G ι J : Type} [CommRing A] [IsDomain A]
    [Field K] [Field G] [Algebra A K] [IsFractionRing A K] [Algebra K G]
    [Fintype ι] [Finite J] {e : ι → G}
    (he : Submodule.span K (Set.range e) = ⊤) (x : J → G) :
    ∃ d : K, d ≠ 0 ∧ ∃ b : J → ι → A, ∀ j,
      algebraMap K G d * x j =
        ∑ l, algebraMap K G (algebraMap A K (b j l)) * e l := by
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun K).mp
    (show x j ∈ Submodule.span K (Set.range e) by rw [he]; trivial)
  obtain ⟨d, hd⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) (Function.uncurry c)
  have hb (j l) : ∃ p, algebraMap A K p = algebraMap A K d * c j l := by
    rw [← Algebra.smul_def]
    exact hd (j, l)
  choose b hb using hb
  refine ⟨algebraMap A K d, (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr
    (nonZeroDivisors.ne_zero d.property), b, fun j => ?_⟩
  rw [← hc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [Algebra.smul_def, hb, map_mul, mul_assoc]

variable {k G : Type} [Field k] [Field G] [Algebra k G]
  {U : UltraDatum k} {E : ExtensionDatum U G}
variable {σ : Type}

def evU (ev : ∀ i, MvPolynomial σ (U.k' i) →ₐ[U.k' i] E.G' i) :
    InternalPolynomial σ U.u U.k' →+* Ultrafield U.u E.G' :=
  Ultrafield.map (fun i => (ev i).toRingHom)

local notation "A" => MvPolynomial σ k

/-- Compatibility of internal evaluation with reduction and standard
polynomials. -/
def Compatible (K : Type) [Field K] [Algebra A K] [Algebra K G]
    (ev : ∀ i, MvPolynomial σ (U.k' i) →ₐ[U.k' i] E.G' i) : Prop :=
  ∀ p, E.incl (algebraMap K G (algebraMap A K p)) =
    evU ev (standard σ U.incl p)

variable {K : Type} [Field K] [Algebra (MvPolynomial σ k) K] [Algebra K G]
  {ev : ∀ i, MvPolynomial σ (U.k' i) →ₐ[U.k' i] E.G' i}

theorem Rep.evU_apply (ev : ∀ i, MvPolynomial σ (U.k' i) →ₐ[U.k' i] E.G' i)
    {p : InternalPolynomial σ U.u U.k'} {ps} (h : Rep p ps) :
    Rep (evU ev p) (fun i => ev i (ps i)) :=
  h.map _

theorem Compatible.twist_poly (hev : Compatible K ev) (m : ℕ) (p : A) :
    twist E.incl m (algebraMap K G (algebraMap A K p)) =
      evU ev (polyMap σ (twist U.incl m) (q U m) p).val := by
  have hp := Rep.rep (standard σ U.incl p)
  have h := hp.evU_apply ev
  rw [← hev] at h
  rw [(h.twisted m).eq_iff ((hp.polyMap_twist m).evU_apply ev)]
  simp

variable [IsFractionRing (MvPolynomial σ k) K] {ι : Type} [Fintype ι] {e : ι → G}

/-- Clear denominators and transfer to almost all indices. -/
theorem transfer {J : Type} [Finite J]
    (hev : Compatible K ev) (he : Submodule.span K (Set.range e) = ⊤)
    (x : J → G) (xs : ∀ i, J → E.G' i)
    (hx : ∀ j, Rep (E.incl (x j)) (fun i => xs i j)) :
    ∃ d : K, d ≠ 0 ∧ ∃ C : ℕ, ∀ᶠ i in U.u, ∀ j,
      E.red i (algebraMap K G d) * xs i j ∈ combos (ev i) (E.red i ∘ e) C := by
  obtain ⟨d, hd, b, hb⟩ := clear_denoms A he x
  let bs (j : J) (l : ι) := (standard σ U.incl (b j l)).rep
  choose c hc using fun j l => standard_deg U.incl (b j l)
  cases nonempty_fintype J
  let C := Finset.univ.sup (Function.uncurry c)
  refine ⟨d, hd, C, eventually_all.mpr fun j => ?_⟩
  have h := congrArg E.incl (hb j)
  unfold Compatible at hev
  simp only [map_mul, map_sum, hev] at h
  have hsum := Rep.sum Finset.univ fun l _ =>
    ((Rep.rep (standard σ U.incl (b j l))).evU_apply ev).mul (rep_red E (e l))
  rw [((rep_red E _).mul (hx j)).eq_iff hsum] at h
  filter_upwards [h, eventually_all.mpr (hc j)] with i hi hc
  exact ⟨fun l => bs j l i,
    fun l => (hc l).trans (Finset.le_sup (f := Function.uncurry c) (Finset.mem_univ (j, l))), hi⟩

variable (m : ℕ)
local notation "Q" => q U m
local notation "B" => bd σ U.u U.k' Q
local notation "jK" => RingHom.comp (twist E.incl m) (algebraMap K G)

/-- Expansion lemma for boxes. -/
theorem expansion (hev : Compatible K ev)
    (he : Submodule.span K (Set.range e) = ⊤) (he1 : 1 ∈ Set.range e)
    (s : Finset G) (n : ℕ) :
    ∃ d : K, d ≠ 0 ∧ ∃ C : ℕ, ∀ x, InBox E m s n x →
      ∃ b : ι → B, (∀ l, DegLe Q (b l).val C) ∧
        jK d * x = ∑ l, evU ev (b l).val * E.incl (e l) := by
  classical
  let s' := insert 1 s
  obtain ⟨d, hd, C, h⟩ := transfer hev he
    (fun p : s' × ι => (p.1 : G) * e p.2)
    (fun i p => E.red i p.1 * E.red i (e p.2))
    (fun p => by
      rw [map_mul]
      exact (rep_red E _).mul (rep_red E _))
  refine ⟨d ^ n, pow_ne_zero _ hd, C*n, fun x hx => ?_⟩
  have h1 : ∀ᶠ i in U.u, E.red i 1 = 1 := ((rep_red E 1).eq_iff Rep.one).mp (map_one _)
  have hmem : ∀ᶠ i in U.u,
      (E.red i (algebraMap K G d) ^ Q i) ^ n * x.rep i ∈
        combos (ev i) (E.red i ∘ e) (C*n*Q i) := by
    filter_upwards [hx, h, h1] with i hx hi h1
    rw [← pow_mul, mul_comm (Q i), mul_assoc]
    unfold ExtensionDatum.box at hx
    refine mem_combos_of_pow _ ?_ ?_ hx
    · obtain ⟨l, hl⟩ := he1
      exact ⟨l, by simp [hl, h1]⟩
    · rintro _ (rfl|⟨g, hg, rfl⟩) l
      · simpa [h1] using hi (⟨1, Finset.mem_insert_self ..⟩, l)
      · exact hi (⟨g, Finset.mem_insert_of_mem hg⟩, l)
  change ∀ᶠ i in U.u, ∃ b : ι → MvPolynomial σ (U.k' i), _ at hmem
  obtain ⟨bs, hbs⟩ := Filter.skolem.mp hmem
  have hb (l) : DegLe Q (u := U.u) (Ultrafield.mk (fun i => bs i l)) (C*n) :=
    (Rep.mk _).degLe.mpr (hbs.mono fun i hi => hi.1 l)
  refine ⟨fun l => ⟨_, _, hb l⟩, hb, ?_⟩
  rw [map_pow, RingHom.comp_apply]
  have hsum := Rep.sum Finset.univ fun l _ =>
    ((Rep.mk (fun i => bs i l)).evU_apply ev).mul (rep_red E (e l))
  exact (((((rep_red E _).twisted m).pow n).mul (Rep.rep x)).eq_iff hsum).mpr
    (hbs.mono fun i hi => hi.2)

variable [Algebra k K] [IsScalarTower k (MvPolynomial σ k) K]
variable [Fintype σ]

theorem bounded_probes_K (hev : Compatible K ev)
    (hinj : ∀ i, Function.Injective (ev i))
    (he : Submodule.span K (Set.range e) = ⊤) (he1 : 1 ∈ Set.range e) :
    ∃ P : Probes jK, ∀ s n, ∃ V : Submodule k K, V.FG ∧
      ∀ φ ∈ P.maps, ∀ x, InBox E m s n x → φ x ∈ V := by
  -- Start with probes for A → B.
  obtain ⟨P₀⟩ := probes_field _ _ (twist U.incl m)
  -- Lift to K → F.
  let j := (evU ev).comp (B).subtype
  have hj : Function.Injective j := by
    have : Function.Injective (evU ev) :=
      ultra_map_injective (g := fun i => (ev i).toRingHom) hinj
    exact fun _ _ h => Subtype.ext (this h)
  obtain ⟨P, S, hS, hP⟩ := lift_probes (P₀.poly σ (q_pos U m)) jK j hj
    (hev.twist_poly m) (E.incl ∘ e)
  have : Finite S := hS
  obtain ⟨r, hr⟩ : ∃ r, ∀ b ∈ S, DegLe Q b.val r := by
    cases nonempty_fintype S
    choose r hr using fun b : S => (show ∃ r, DegLe Q b.val.val r from b.val.property)
    exact ⟨Finset.univ.sup r, fun b hb =>
      (hr ⟨b, hb⟩).mono (Finset.le_sup (Finset.mem_univ _))⟩
  refine ⟨P, fun s n => ?_⟩
  obtain ⟨d, hd, c, h⟩ := expansion m hev he he1 s n
  -- Denominator d; numerator degree c + r.
  let V := (restrictTotalDegree σ k (c+r)).map (IsScalarTower.toAlgHom k A K).toLinearMap
  have hfg : V.FG := Submodule.FG.map _ (Module.Finite.iff_fg.mp inferInstance)
  refine ⟨V.map (LinearMap.mulLeft k d⁻¹), hfg.map _, fun φ hφ x hx => ?_⟩
  refine ⟨d * φ x, ?_, inv_mul_cancel_left₀ hd _⟩
  obtain ⟨b, hb, hbx⟩ := h x hx
  rw [← P.linear φ hφ, hbx, map_sum]
  apply V.sum_mem
  intro l _
  obtain ⟨b', hb', ψ, hψ, hψb⟩ := hP φ hφ l (b l)
  refine ⟨ψ (b l * b'), ?_, hψb.symm⟩
  apply (mem_restrictTotalDegree ..).mpr
  exact Probes.poly_deg hψ ((hb l).mul (hr _ hb'))

variable [IsScalarTower k K G] [Module.Finite K G]

theorem has_probes (hev : Compatible K ev)
    (hinj : ∀ i, Function.Injective (ev i)) : HasProbes E := by
  classical
  intro m
  let b := Module.finBasis K G
  let e : Option _ → G := fun i => Option.elim i 1 b
  have he : Submodule.span K (Set.range e) = ⊤ := by
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨some i, rfl⟩
  obtain ⟨P, hP⟩ := bounded_probes_K m hev hinj he ⟨none, rfl⟩
  obtain ⟨d, P', hP'⟩ := curry_probes b (twist E.incl m) P
  refine ⟨P', fun s n => ?_⟩
  obtain ⟨V, hfg, h⟩ := hP (s ∪ Finset.univ.image b) (1+n)
  let W (l) := V.map ((LinearMap.toSpanSingleton K G (d l)).restrictScalars k)
  refine ⟨⨆ l, W l, Submodule.fg_iSup _ (fun _ => hfg.map _), fun ψ hψ x hx => ?_⟩
  obtain ⟨φ, hφ, hψ⟩ := hP' ψ hψ
  rw [hψ]
  apply Submodule.sum_mem
  intro l _
  apply le_iSup W l
  exact ⟨_, h φ hφ _ (hx.twist_mul Finset.subset_union_left (by simp)), rfl⟩

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth
