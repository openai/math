module

public import OAI.NumberTheory.Transcendence.Deep.RZ.Incidence
public import OAI.NumberTheory.Transcendence.Deep.RZ.Model
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Basic

/-!
# A curve lemma

For use with functors on fields and places. We give a constancy principle
for functions on places from a curve field, taking values in torsion
abelian groups. See `Test` and `vanish` below. It is akin to combining a
reciprocity law and divisibility for degree-zero divisor classes;
we argue directly with moving points on a plane model and an incidence trick
to make the torsion coefficients decisive.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.RZ.Curve

variable {k K Ω : Type} [Field k] [Field K] [Field Ω]
variable {G : Type*} [AddCommGroup G]

open Plane

/-- Function-field variable. -/
abbrev Line (Ω : Type) [Field Ω] := RatFunc Ω

/-- The structural map through the line. -/
abbrev via (Ω : Type) [Field Ω] (L : Type) [Field L] [Algebra (Line Ω) L] :=
  (algebraMap (Line Ω) L).comp (algebraMap Ω (Line Ω))

/-- Functions on places meeting two conditions:
* vanish on places over `k` factoring through `k`;
* constant trace along a line: given a place into a finite extension of the
  rational function field over `Ω`, applying all conjugations and then
  specializing along any place back to `Ω`, the sum of the function values is
  independent of the latter place.

All conditions use only values on places over `k`.
-/
structure Test (f : k →+* K) (i : k →+* Ω) (δ : Place K Ω → G) : Prop where
  base : ∀ p : Place K k, p.Over f (.id k) → δ ((Place.ofHom i).comp p) = 0
  trace :
    ∀ {B : Type} [Field B] [Algebra (Line Ω) B] [IsAlgClosed B]
      [Algebra.IsAlgebraic (Line Ω) B]
      {L : Type} [Field L] [Algebra (Line Ω) L] [FiniteDimensional (Line Ω) L]
      [Fintype (L →ₐ[Line Ω] B)]
      (p : Place K L), p.Over f ((via Ω L).comp i) →
      ∀ q q' : Place B Ω,
        q.Over (via Ω B) (.id Ω) → q'.Over (via Ω B) (.id Ω) →
          (∑ σ : L →ₐ[Line Ω] B, δ (q.comp ((Place.ofHom σ.toRingHom).comp p))) =
          (∑ σ : L →ₐ[Line Ω] B, δ (q'.comp ((Place.ofHom σ.toRingHom).comp p)))

open IntermediateField

private lemma orbit_sum (F B : Type) [Field F] [Field B] [Algebra F B] [Normal F B]
    (P : Pair B → Prop) [Fintype (Subtype P)]
    (stable : ∀ x, P x → ∀ σ : B ≃ₐ[F] B, P (σ ∘ x))
    (a b : Pair B → G)
    (agree : ∀ (L : IntermediateField F B) [FiniteDimensional F L]
      [Fintype (L →ₐ[F] B)] (x : Pair L), P (L.val ∘ x) →
      (∀ σ : L →ₐ[F] B, P (σ ∘ x)) →
      (∑ σ : L →ₐ[F] B, a (σ ∘ x)) = ∑ σ : L →ₐ[F] B, b (σ ∘ x)) :
    ∑ x : Subtype P, a x.1 = ∑ x : Subtype P, b x.1 := by
  classical
  let s : Setoid (Subtype P) := {
    r := fun x y => ∃ σ : B ≃ₐ[F] B, σ ∘ x.1 = y.1
    iseqv := {
      refl _ := ⟨.refl,rfl⟩
      symm := by
        rintro x y ⟨σ,e⟩
        exact ⟨σ.symm, by rw [← e]; ext; simp⟩
      trans := by
        rintro x y z ⟨σ,e⟩ ⟨τ,d⟩
        exact ⟨σ.trans τ, by rw [← d, ← e]; rfl⟩ } }
  let := Fintype.ofFinite (Quotient s)
  rw [← Fintype.sum_fiberwise (Quotient.mk s) (fun x => a x.1),
      ← Fintype.sum_fiberwise (Quotient.mk s) (fun x => b x.1)]
  apply Finset.sum_congr rfl
  rintro ⟨y⟩ -
  let L := adjoin F (Set.range y.1)
  have : FiniteDimensional F L := finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _)
  let := Fintype.ofFinite (L →ₐ[F] B)
  let x (i : Fin 2) : L := ⟨y.1 i, subset_adjoin _ _ (Set.mem_range_self _)⟩
  have lift (σ : L →ₐ[F] B) : ∃ τ : B ≃ₐ[F] B, τ ∘ y.1 = σ ∘ x :=
    ⟨AlgEquiv.ofBijective (σ.liftNormal B) (AlgHom.normal_bijective F B B _),
      funext fun i => σ.liftNormal_commutes B (x i)⟩
  have hp (σ : L →ₐ[F] B) : P (σ ∘ x) := by
    obtain ⟨τ,e⟩ := lift σ
    exact e ▸ stable _ y.prop τ
  let e (σ : L →ₐ[F] B) : {z // Quotient.mk s z = Quotient.mk s y} :=
    ⟨⟨_,hp σ⟩,(Quotient.sound (lift σ)).symm⟩
  have he : Function.Bijective e := by
    constructor
    · intro σ τ h
      apply adjoin_algHom_ext
      rintro _ ⟨i,rfl⟩
      exact congrArg (fun z => z.val.val i) h
    · rintro ⟨z,hz⟩
      obtain ⟨τ,h⟩ := Quotient.exact hz.symm
      exact ⟨τ.toAlgHom.comp L.val, Subtype.ext (Subtype.ext h)⟩
  let E := Equiv.ofBijective e he
  exact (E.sum_comp (fun z => a z.1.1)).symm.trans
    ((agree _ x y.prop hp).trans (E.sum_comp (fun z => b z.1.1)))

variable [IsAlgClosed k]
variable {f : k →+* K} {i : k →+* Ω} {δ : Place K Ω → G} {A : Model f}

private def Compatible (A : Model f) (i : k →+* Ω) (δ : Place K Ω → G) (v : Pair Ω → G) : Prop :=
  ∀ p x, A.Meets p i x → δ p = v x

private lemma exists_weight (T : Test f i δ) (A : Model f) : ∃ v, Compatible A i δ v := by
  classical
  refine ⟨fun x => if h : ∃ p, A.Meets p i x then δ h.choose else 0, ?_⟩
  intro p x hp
  have h : ∃ p, A.Meets p i x := ⟨p,hp⟩
  simp only [dite_eq_left h]
  by_cases hx : x 0 ∈ Set.range i
  · obtain ⟨p₀,h₀,e₀⟩ := hp.factors hx
    obtain ⟨p₁,h₁,e₁⟩ := h.choose_spec.factors hx
    rw [e₁,e₀,T.base p₀ h₀,T.base p₁ h₁]
  · exact congrArg δ (hp.unique h.choose_spec hx)

variable {v : Pair Ω → G}

private lemma weight_zero (T : Test f i δ) (V : Compatible A i δ v)
    (x : Pair k) (h : A.F.eval (.id k) x = 0) :
    v (i ∘ x) = 0 := by
  obtain ⟨p,hp⟩ := A.exists_meets_closed h
  exact (V _ _ (hp.post i)).symm.trans (T.base p hp.over)

variable {B : Type} [Field B] [Algebra (Line Ω) B] [IsAlgClosed B]
variable [Algebra.IsAlgebraic (Line Ω) B]

omit [IsAlgClosed k] in
private lemma via_comp
    {L L' : Type} [Field L] [Field L'] [Algebra (Line Ω) L] [Algebra (Line Ω) L']
    (i : k →+* Ω) (σ : L →ₐ[Line Ω] L') :
    σ.toRingHom.comp ((via Ω L).comp i) = (via Ω L').comp i :=
  RingHom.ext fun _ => σ.commutes _

private lemma trace_sum (T : Test f i δ) (V : Compatible A i δ v)
    (P : Pair B → Prop) [Fintype (Subtype P)]
    (stable : ∀ x, P x → ∀ σ : B ≃ₐ[Line Ω] B, P (σ ∘ x))
    (curve : ∀ x, P x → A.F.eval ((via Ω B).comp i) x = 0)
    (q q' : Place B Ω)
    (hq : q.Over (via Ω B) (.id Ω)) (hq' : q'.Over (via Ω B) (.id Ω))
    (maps : ∀ x, P x → ∀ t, q.Maps (x t) (q.eval (x t)))
    (maps' : ∀ x, P x → ∀ t, q'.Maps (x t) (q'.eval (x t))) :
    ∑ x : Subtype P, v (q.eval ∘ x.1) = ∑ x : Subtype P, v (q'.eval ∘ x.1) := by
  have : Normal (Line Ω) B := ⟨fun _ => IsAlgClosed.splits _⟩
  refine orbit_sum _ _ P stable (fun x => v (q.eval ∘ x)) (fun x => v (q'.eval ∘ x)) ?_
  intro L _ _ y hy hy'
  have he : A.F.eval ((via Ω L).comp i) y = 0 := by
    rw [← map_eq_zero L.val.toRingHom, A.F.map_eval, via_comp]
    exact curve _ hy
  obtain ⟨p,hp⟩ := A.exists_meets he
  have hp' (σ : L →ₐ[Line Ω] B) :
      A.Meets ((Place.ofHom σ.toRingHom).comp p) ((via Ω B).comp i) (σ ∘ y) := by
    rw [← via_comp i σ]
    exact hp.post _
  refine Eq.trans ?_ ((T.trace p hp.over q q' hq hq').trans ?_)
  · symm
    refine Finset.sum_congr rfl fun σ _ => V _ _ ?_
    exact (hp' σ).comp (fun _ => hq _) (maps _ (hy' σ))
  · refine Finset.sum_congr rfl fun σ _ => V _ _ ?_
    exact (hp' σ).comp (fun _ => hq' _) (maps' _ (hy' σ))

variable [IsAlgClosed Ω]

omit [IsAlgClosed k] [Algebra (Line Ω) B] [Algebra.IsAlgebraic (Line Ω) B] in
private lemma endpoint {ι : Type} [Fintype ι] {F : Plane k} (D : F.Batch ι) {m : ℕ}
    (hm : m + F.gap ≤ Fintype.card ι)
    (p : Place Ω k) (hp : p.Over i (.id k))
    (g : k →+* B) (s : F.Box m → B) (P : Pair B → Prop) [Fintype (Subtype P)]
    (hP : P = D.Solution g s)
    (q : Place B Ω) (hq : q.Over g i)
    (r : F.Box m → Ω) (hr : ∀ u, p.Maps (r u) 0) (hs : ∀ u, q.Maps (s u) (r u))
    (x : ι × Fin F.d → Pair Ω)
    (sol : ∀ j, D.Solution i r (x j))
    (spec : ∀ j t, p.Maps (x j t) (D.point j t))
    (v : Pair Ω → G) :
    (∀ y, P y → ∀ t, q.Maps (y t) (q.eval (y t))) ∧
      ∑ y : Subtype P, v (q.eval ∘ y.1) = ∑ j, v (x j) := by
  subst P
  obtain ⟨e,he⟩ := D.exists_unique hm (p.comp q) g (hp.comp hq) s
    (fun u => ⟨_,hs u,hr u⟩)
  obtain ⟨b,hb⟩ := D.exists_unique hm p i hp r hr
  have hqj (j) (t) : q.Maps ((e j).1 t) (x j t) := by
    choose z hz hz' using fun u =>
      (p.comp_maps q).mp (((he j _).mp rfl).2 u)
    have hzsol := (e j).prop.specialize hq hs hz
    rw [← (hb j _).mpr ⟨sol j,spec j⟩,(hb j _).mpr ⟨hzsol,hz'⟩]
    exact hz t
  constructor
  · intro y hy t
    obtain ⟨j,h⟩ := e.surjective ⟨y,hy⟩
    rw [← show (e j).val = y from congrArg Subtype.val h, (hqj j t).eval_eq]
    exact hqj j t
  · symm
    exact Fintype.sum_equiv e _ _ fun j =>
      congrArg v (funext fun t => (hqj j t).eval_eq.symm)

omit [IsAlgClosed B] [Algebra.IsAlgebraic (Line Ω) B] in
private lemma eval_place (a : Ω) :
    ∃ q : Place B Ω, q.Over (via Ω B) (.id Ω) ∧
      q.Maps (algebraMap (Line Ω) B (algebraMap (Polynomial Ω) (Line Ω) Polynomial.X)) a := by
  obtain ⟨q,h⟩ := Place.exists_maps_of_injective
    ((algebraMap (Line Ω) B).comp (algebraMap (Polynomial Ω) (Line Ω)))
    (Polynomial.evalRingHom a)
    ((algebraMap (Line Ω) B).injective.comp (IsFractionRing.injective _ _))
  refine ⟨q, fun b => ?_, ?_⟩
  · have hh := h (Polynomial.C b)
    simp at hh
    exact hh
  · simpa using h Polynomial.X

private lemma relations (T : Test f i δ) (V : Compatible A i δ v)
    (p : Place Ω k) (hp : p.Over i (.id k)) :
    Incidence.Relations A.F p i v := by
  intro ι _ D m hm r hr x sol spec
  let B := AlgebraicClosure (Line Ω)
  let z := algebraMap (Polynomial Ω) (Line Ω) Polynomial.X
  obtain ⟨q₀,o₀,h₀⟩ := eval_place (B := B) (0 : Ω)
  obtain ⟨q₁,o₁,h₁⟩ := eval_place (B := B) (1 : Ω)
  let g := (via Ω B).comp i
  let s u := via Ω B (r u) * algebraMap (Line Ω) B z
  let P := D.Solution g s
  have : Finite (Subtype P) := (D.finite_card_le hm g s).1
  let := Fintype.ofFinite (Subtype P)
  have a1 (u) : q₁.Maps (s u) (r u) := by simpa [s,z] using (o₁ (r u)).mul h₁
  obtain ⟨maps₁,sum₁⟩ := endpoint D hm p hp g s P rfl q₁
    (fun _ => o₁ _) r hr a1 x sol spec v
  let x₀ j := i ∘ D.point j
  have sol₀ (j) : D.Solution (m := m) i 0 (x₀ j) :=
    (D.solution_point m j).specialize (p := Place.ofHom i) (fun _ => rfl)
      (fun _ => (Place.ofHom i).zero) (fun _ => rfl)
  have a0 (u) : q₀.Maps (s u) 0 := by simpa [s,z] using (o₀ (r u)).mul h₀
  obtain ⟨maps₀,sum₀⟩ := endpoint D hm p hp g s P rfl q₀
    (fun _ => o₀ _) 0 (fun _ => p.zero) a0 x₀ sol₀ (fun _ _ => hp _) v
  have stable (y) (hy : P y) (σ : B ≃ₐ[Line Ω] B) : P (σ ∘ y) := by
    refine Batch.Solution.specialize (p := Place.ofHom σ.toAlgHom.toRingHom)
      hy (fun _ => σ.commutes _) (fun u => ?_) (fun _ => rfl)
    change σ (_ * _) = _ * _
    rw [map_mul]
    exact congrArg₂ (· * ·) (σ.commutes _) (σ.commutes _)
  rw [← sum₁, trace_sum T V P stable (fun _ h => h.1) q₁ q₀ o₁ o₀ maps₁ maps₀, sum₀]
  exact Finset.sum_eq_zero fun j _ => weight_zero T V _ (D.solution_point m j).1

open Plane.Incidence

theorem vanish (T : Test f i δ) (A : Model f) (n : ℕ) (hn : (n : k) ≠ 0)
    (kill : ∀ g : G, n • g = 0) (j : K →+* Ω) (hj : j.comp f = i) :
    δ (.ofHom j) = 0 := by
  subst i
  obtain ⟨c⟩ : Nonempty (Config A.F n) := by
    have := A.infinite.to_subtype
    let e : All A.F n ↪ (Set.range (fun D : A.F.Fiber => D.a)) :=
      ((Fintype.equivFin _).toEmbedding.trans ⟨_,Fin.val_injective⟩).trans
        (Infinite.natEmbedding _)
    choose d hd using fun t => (e t).prop
    exact ⟨d,fun _ _ h => e.injective (Subtype.ext ((hd _).symm.trans (h.trans (hd _))))⟩
  let s : Fin A.F.d := ⟨0,A.F.positive⟩
  obtain ⟨p',hm⟩ := A.exists_meets_closed (c.solution_point 0 (none,s)).1
  obtain ⟨p,rfl⟩ := p'.exists_extension j
  have hh {x y} (h : (p.comp (.ofHom j)).Maps x y) : p.Maps (j x) y := by
    obtain ⟨z,e,hz⟩ := h
    obtain rfl : j x = z := e
    exact hz
  obtain ⟨v,V⟩ := exists_weight T A
  have hp : p.Over (j.comp f) (.id k) := fun a => hh (hm.over a)
  have hc := constant c hn hp kill (relations T V p hp)
    (j ∘ A.x) s (A.meets_ofHom j).point (fun _ => hh (hm.maps _))
  exact (V _ _ (A.meets_ofHom j)).trans (hc.trans (weight_zero T V _ hm.point))

theorem Test.vanish [CharZero k] [Algebra (Line k) K] [FiniteDimensional (Line k) K]
    (T : Test (via k K) i δ) (n : ℕ) (hn : n ≠ 0)
    (kill : ∀ g : G, n • g = 0) (j : K →+* Ω) (hj : j.comp (via k K) = i) :
    δ (.ofHom j) = 0 :=
  Curve.vanish T (Plane.model_nonempty k K).some n (Nat.cast_ne_zero.mpr hn) kill j hj

end OAI.NumberTheory.Transcendence.RZ.Curve
