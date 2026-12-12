module

public import OAI.NumberTheory.Transcendence.GeometricPeriods.Core.Bases
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.EtaleMap
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Shrinking
import OAI.NumberTheory.Transcendence.IteratedPeriods.HorizontalComparisonMaps
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.Algebra.Module.LocalizedModule.Int

/-!
# Gluing soundness

For a panel, it suffices for soundness to have soundness locally:
through each marking some principal localization. For the two
existences it is convenient to work "up to a scalar": then on
each such localization we can clear denominators and add the
resulting witnesses after scaling.

Reuses/adapts throughout, particularly the connection formulas for iterated periods (connection
gluing) and Museum Aureate JetCost (projectors with weights).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.GeometricPeriods.ProductSystems

open PeriodBounds.MarkedSystems Matrix Filter _root_.Topology

variable {p : ℕ} [Fact p.Prime] {H J : Hall} {n : Type}
variable [DecidableEq n] [Fintype n]

@[expose] public def Skinned (X : Panel p H n) : Prop :=
  ∀ s : H.Mark, ∃ (J : Hall) (f : Pass J H), f.Principal ∧ s ∈ Set.range f.lift ∧ (X.pull f).Sound

variable {X : Panel p H n}

private lemma skinned_cont (h : Skinned X) : Continuous X.P := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  obtain ⟨J, f, c, ⟨t,rfl⟩, d⟩ := h s
  rw [ContinuousAt, ← (f.localHomeo c.etale).map_nhds_eq t, tendsto_map'_iff]
  exact d.cont.continuousAt

private lemma plot_lift {f : Pass J H} (c : f.Principal)
    (g : Plot H) (hs : g.pt 0 ∈ Set.range f.lift) :
    ∃ u : Plot J, f.lift ∘ u.pt =ᶠ[𝓝 0] g.pt := by
  obtain ⟨t,ht⟩ := hs
  obtain ⟨u, hu, -, e⟩ := g.glass.exists_pass f c.etale t ht
  exact ⟨⟨u, hu.cont, hu.hol⟩, e⟩

private lemma skinned_griff (h : Skinned X) : X.Griff := by
  intro g i v v' hv hF
  obtain ⟨J, f, c, hs, d⟩ := h (g.pt 0)
  obtain ⟨u,e⟩ := plot_lift c g hs
  rw [← e.self_of_nhds]
  exact d.griff u i v v' hv (by
    filter_upwards [hF,e] with z hz ez
    rw [← ez] at hz
    exact hz)

-- Our existential problem is: find a witness of weight 1.
-- It is enough if on each principal piece as in Skinned we can
-- build a witness of weight r^k, r cutting out the complement;
-- such weights generate the unit ideal.
private lemma weighted [Tin] (h : Skinned X)
    {M : Type} [AddCommGroup M] [Module H.A M]
    (Q : H.A → M → Prop) (zero : Q 0 0)
    (add : ∀ a b x y, Q a x → Q b y → Q (a+b) (x+y))
    (scale : ∀ a b x, Q b x → Q (a*b) (a • x))
    (build : ∀ (J : Hall) (f : Pass J H) (r : H.A), f.Inlet r →
      (X.pull f).Sound → ∃ (k : ℕ) (x : M), Q (r^k) x) :
    ∃ x : M, Q 1 x := by
  let I : Ideal H.A :=
    { carrier := {a | ∃ x, Q a x}
      zero_mem' := ⟨_,zero⟩
      add_mem' := fun ⟨_,x⟩ ⟨_,y⟩ => ⟨_, add _ _ _ _ x y⟩
      smul_mem' := fun a _ ⟨_,x⟩ => ⟨_,scale a _ _ x⟩ }
  have w : Ideal.span (I : Set H.A) = ⊤ := by
    refine Tin.see_span H none _ fun s => ?_
    obtain ⟨J, f, ⟨r,c⟩, ⟨t,rfl⟩, d⟩ := h s
    obtain ⟨k,u⟩ := build J f r c d
    refine ⟨_,u, ?_⟩
    change H.eval (f.lift t) (r^k) ≠ 0
    rw [map_pow, f.eval_lift]
    exact pow_ne_zero _ (c.unit.map (J.eval t)).ne_zero
  have e : I = ⊤ := by simpa using w
  exact show 1 ∈ I by rw [e]; trivial

/-! ## Connections -/

open OAI.NumberTheory.Transcendence.IteratedPeriods

-- Scalar multiple of dP = PA; scalar tests at center
-- (constant when differentiating).
private def Horizontal (X : Panel p H n) (a : H.A) (A : Matrix n n Ω[H.A⁄ℚ]) : Prop :=
  ∀ g : Plot H, HasMatrixDerivAtZero (fun z => H.eval (g.pt 0) a • (X.P (g.pt z)).val)
    ((X.P (g.pt 0)).val * A.map g.hit)

omit [DecidableEq n] [Fintype n] in
private lemma hit_scale (g : Plot H) (r : H.A) (A : Matrix n n Ω[H.A⁄ℚ]) :
    (r • A).map g.hit = H.eval (g.pt 0) r • A.map g.hit := by
  ext
  simp [LinearMap.map_smulₛₗ]

private lemma hz_zero (X : Panel p H n) :
    Horizontal X 0 0 := by
  intro g
  rw [Matrix.map_zero _ (map_zero _)]
  simp only [map_zero, zero_smul, Matrix.mul_zero]
  exact HasMatrixDerivAtZero.const _

private lemma hz_add (a b) (A B) (h : Horizontal X a A) (k : Horizontal X b B) :
    Horizontal X (a+b) (A+B) := by
  intro g i j
  have : (A+B).map g.hit = A.map g.hit + B.map g.hit := by ext; simp
  rw [map_add, this, Matrix.mul_add]
  simp only [add_smul, Matrix.add_apply]
  exact (h g i j).add (k g i j)

private lemma hz_mul (a b) (A) (h : Horizontal X b A) :
    Horizontal X (a*b) (a • A) := by
  intro g i j
  rw [hit_scale, map_mul, Matrix.mul_smul]
  simp only [mul_smul, Matrix.smul_apply]
  exact (h g i j).const_mul _

-- On r≠0 we reach each marking by changing just the lift; hence
-- may use Offing to test horizontality there, once we know the
-- same connection matrix works with the changed lift (fits_slip).
private lemma reach [Tin] {f : Pass J H} {r : H.A} (c : f.Inlet r)
    (s : H.Mark) (hs : H.eval s r ≠ 0) :
    ∃ l : Pass J H, f.toHom = l.toHom ∧ s ∈ Set.range l.lift := by
  have hs' : H.loc s ∈ Set.range f.pt := by rw [c.range_pt]; exact hs
  obtain ⟨y,hy⟩ := hs'
  obtain ⟨t,rfl⟩ := Tin.surj J y
  obtain ⟨L,e,hL⟩ := Tin.lift f.toHom t s hy
  exact ⟨⟨_,L,hL⟩, rfl, t,e⟩

private lemma fits_slip (f l : Pass J H) (e : f.toHom = l.toHom)
    (A) (h : (X.pull f).Fits A) :
    (X.pull l).Fits A := by
  let B := (X.slipped f l e).val.map (algebraMap ℚ ℂ)
  have hp (t) : (X.P (l.lift t)).val = B * (X.P (f.lift t)).val := by
    dsimp only [B]
    rw [X.slipped_eq f l e t]
    exact congrArg Units.val (X.P_eq _ _ _)
  intro g
  change HasMatrixDerivAtZero (fun z => (X.P (l.lift (g.pt z))).val) _
  simp_rw [Panel.pull_P, hp, Matrix.mul_assoc]
  have k := (HasMatrixDerivAtZero.const B).mul (h g)
  rwa [Matrix.zero_mul, zero_add] at k

-- After clearing denominators, use one more factor r to
-- trivially extend the statement across r=0.
private lemma hz_local [Tin] (X : Panel p H n)
    (f : Pass J H) (r : H.A) (c : f.Inlet r) (d : (X.pull f).Sound) :
    ∃ (k : ℕ), ∃ A, Horizontal X (r^k) A := by
  let := f.ψ.toAlgebra
  have := c.away
  obtain ⟨B,h⟩ := d.fits
  let b := KaehlerDifferential.map ℚ ℚ H.A J.A
  obtain ⟨⟨-,m,rfl⟩,hm⟩ := IsLocalizedModule.exist_integer_multiples_of_finite
    (.powers r) b (fun i : n × n => B i.1 i.2)
  have hw (i j) : ∃ u, b u = r ^ m • B i j := hm (i,j)
  choose w hw using hw
  let A := Matrix.of w
  refine ⟨m+1,r • A,fun g => ?_⟩
  rw [pow_succ', map_mul, hit_scale]
  by_cases hr : H.eval (g.pt 0) r = 0
  · simp only [hr, zero_mul, zero_smul, Matrix.mul_zero]
    exact HasMatrixDerivAtZero.const _
  obtain ⟨l,e,s⟩ := reach c _ hr
  obtain ⟨u,eu⟩ := plot_lift (e ▸ c.principal) g s
  have a (r : H.A) :
      (fun z => H.eval (g.pt z) r) =ᶠ[𝓝 0] (fun z => J.eval (u.pt z) (f.ψ r)) := by
    rw [e]
    filter_upwards [eu] with z ez
    rw [← ez, Function.comp_apply, Pass.eval_lift]
    rfl
  have hd (v) : u.hit (b v) = g.hit v :=
    u.disk.contractDifferential_map (δ := g.disk) a v
  have ha : A.map g.hit = H.eval (g.pt 0) (r ^ m) • B.map u.hit := by
    ext i j
    rw [map_apply, ← hd, show A i j = w i j from rfl, hw,
      ← algebraMap_smul J.A (r ^ m), LinearMap.map_smulₛₗ]
    exact congrArg (· • u.hit (B i j)) (a _).self_of_nhds.symm
  rw [ha, smul_smul, Matrix.mul_smul]
  set q := H.eval (g.pt 0) r * _
  rw [← eu.self_of_nhds]
  intro i j
  rw [Matrix.smul_apply]
  refine ((fits_slip f l e B h u i j).const_mul _).congr_of_eventuallyEq ?_
  filter_upwards [eu] with z ez
  rw [← ez]
  rfl

private lemma skinned_fits [Tin] (h : Skinned X) : ∃ A, X.Fits A := by
  obtain ⟨A,q⟩ := weighted h (Horizontal X) (hz_zero X) hz_add hz_mul
    (fun _ => hz_local X)
  refine ⟨A, fun g => ?_⟩
  simpa only [map_one, one_smul, HasMatrixDerivAtZero] using q g

/-! ## Hodge flags -/

private def flag (X : Panel p H n) (i : ℤ) (s : H.Mark) : Submodule ℂ (n → ℂ) :=
  ((X.fiber s).F i).comap (X.P s).val.mulVecLin

private lemma mem_flag (X : Panel p H n) (i : ℤ) (s : H.Mark) (v) :
    v ∈ flag X i s ↔ (X.P s).val *ᵥ v ∈ (X.fiber s).F i :=
  .rfl

private lemma flag_change (X : Panel p H n) (i : ℤ) (s t : H.Mark) (e : H.loc s = H.loc t) :
    flag X i s = flag X i t := by
  suffices ∀ a b : H.Mark, H.loc a = H.loc b → flag X i a ≤ flag X i b from
    le_antisymm (this s t e) (this t s e.symm)
  intro a b q v hv
  rw [mem_flag, X.P_eq a b q, Units.val_mul, ← mulVec_mulVec]
  exact (X.morph a b q).map_F i ⟨_,hv,rfl⟩

-- cf. JetCost.Wins (essentially inlined the simple rules for cone cost)
private structure Good (S : Submodule ℂ (n → ℂ)) (a : ℂ) (M : Matrix n n ℂ) : Prop where
  image (v) : M *ᵥ v ∈ S
  fixes {v} : v ∈ S → M *ᵥ v = a • v

omit [DecidableEq n] in
private lemma good0 (S : Submodule ℂ (n → ℂ)) : Good S 0 0 :=
  ⟨by simp, by simp⟩

omit [DecidableEq n] in
private lemma good_scale {S : Submodule ℂ (n → ℂ)} {a M} (h : Good S a M) (b : ℂ) :
    Good S (b*a) (b • M) where
  image v := by rw [smul_mulVec]; exact S.smul_mem _ (h.image v)
  fixes hv := by rw [smul_mulVec, h.fixes hv, mul_smul]

private lemma good_of_projector {i M} (h : X.Projector i M) (s : H.Mark) :
    Good (flag X i s) 1 (M.map (H.eval s)) where
  image v := by
    rw [mem_flag, h.flag s, mulVec_mulVec]
    exact ⟨_,rfl⟩
  fixes {v} hv := by
    rw [mem_flag, h.flag s] at hv
    obtain ⟨u,e⟩ := hv
    have e : M.map (H.eval s) *ᵥ u = v := by
      apply mulVec_injective_of_isUnit (X.P s).isUnit
      rw [mulVec_mulVec]
      exact e
    have d : IsIdempotentElem (M.map (H.eval s)) :=
      h.idem.map (H.eval s).mapMatrix
    rw [← e, mulVec_mulVec, d.eq, one_smul]

private lemma projector_of_good [Tin] {i M}
    (h : ∀ s, Good (flag X i s) 1 (M.map (H.eval s))) : X.Projector i M where
  idem := by
    apply Matrix.ext
    intro a b
    refine Tin.see_ext H none fun s => ?_
    have u : (M * M).map (H.eval s) = M.map (H.eval s) := by
      rw [Matrix.map_mul]
      refine Matrix.ext_iff_mulVec.mpr fun v => ?_
      rw [← mulVec_mulVec, (h s).fixes ((h s).image v), one_smul]
    exact congrFun (congrFun u a) b
  flag s := by
    apply le_antisymm
    · intro v hv
      let u := ((X.P s)⁻¹).val *ᵥ v
      have e : (X.P s).val *ᵥ u = v := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
      have hu : u ∈ flag X i s := by rw [mem_flag, e]; exact hv
      refine ⟨u, ?_⟩
      rw [mulVecLin_apply, ← mulVec_mulVec, (h s).fixes hu, one_smul, e]
    · rintro _ ⟨v,rfl⟩
      rw [mulVecLin_apply, ← mulVec_mulVec, ← mem_flag]
      exact (h s).image v

-- Evaluates to a matrix taking values in the dR flag, acting as
-- the weight on the dR flag. At weight 1 exactly the projectors.
private def Projecting (X : Panel p H n) (i : ℤ) (a : H.A) (M : Matrix n n H.A) : Prop :=
  ∀ s, Good (flag X i s) (H.eval s a) (M.map (H.eval s))

private lemma proj_zero (X : Panel p H n) (i : ℤ) :
    Projecting X i 0 0 := by
  intro s
  simpa using good0 (flag X i s)

private lemma proj_add {i} (a b) (A B) (h : Projecting X i a A) (k : Projecting X i b B) :
    Projecting X i (a+b) (A+B) := by
  intro s
  rw [map_add, Matrix.map_add _ (map_add _)]
  constructor
  · intro v
    rw [add_mulVec]
    exact add_mem ((h s).image v) ((k s).image v)
  · intro v hv
    rw [add_mulVec, (h s).fixes hv, (k s).fixes hv, add_smul]

omit [DecidableEq n] [Fintype n] in
private lemma see_scale (s : H.Mark) (r : H.A) (A : Matrix n n H.A) :
    (r • A).map (H.eval s) = H.eval s r • A.map (H.eval s) := by
  ext
  simp

private lemma proj_mul {i} (a b) (A) (h : Projecting X i b A) :
    Projecting X i (a*b) (a • A) := by
  intro s
  rw [map_mul, see_scale]
  exact good_scale (h s) _

private lemma proj_local [Tin] (X : Panel p H n) (i : ℤ)
    (f : Pass J H) (r : H.A) (c : f.Inlet r) (d : (X.pull f).Sound) :
    ∃ k : ℕ, ∃ A, Projecting X i (r^k) A := by
  let := f.ψ.toAlgebra
  have := c.away
  obtain ⟨B,h⟩ := d.alg i
  obtain ⟨⟨-,m,rfl⟩,hm⟩ := IsLocalization.exist_integer_multiples_of_finite
    (.powers r) (fun i : n × n => B i.1 i.2)
  have hw (i j) : ∃ u, f.ψ u = f.ψ (r ^ m) * B i j := hm (i,j)
  choose w hw using hw
  let A := Matrix.of w
  refine ⟨m+1,r • A,fun s => ?_⟩
  rw [pow_succ', map_mul, see_scale]
  by_cases hr : H.eval s r = 0
  · rw [hr, zero_mul, zero_smul]
    exact good0 _
  apply good_scale
  obtain ⟨l,e,t,rfl⟩ := reach c s hr
  rw [flag_change X i _ _ (l.loc_slip f e.symm t), l.eval_lift, ← e]
  have ha : A.map f.ψ = f.ψ (r ^ m) • B := Matrix.ext hw
  change Good (flag (X.pull f) i t) (J.eval t (f.ψ (r^m))) ((A.map f.ψ).map (J.eval t))
  rw [ha, see_scale]
  simpa only [mul_one] using good_scale (good_of_projector h t) (J.eval t (f.ψ (r^m)))

public lemma Skinned.sound [Tin] (h : Skinned X) : X.Sound where
  cont := skinned_cont h
  griff := skinned_griff h
  fits := skinned_fits h
  alg i := by
    obtain ⟨A,q⟩ := weighted h (Projecting X i) (proj_zero X i) proj_add proj_mul
      (fun _ => proj_local X i)
    exact ⟨A, projector_of_good fun s => by simpa only [map_one] using q s⟩

end OAI.NumberTheory.Transcendence.GeometricPeriods.ProductSystems
