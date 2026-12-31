module

public import OAI.NumberTheory.Langlands.Tensor.TowerAPI
public import OAI.NumberTheory.Langlands.Tensor.PlacementAPI
import OAI.NumberTheory.Langlands.Mean.Invariant
import OAI.NumberTheory.Langlands.LocalFieldRealizations
import OAI.NumberTheory.Langlands.Tensor.Ultralimit
import OAI.NumberTheory.Langlands.PlacesRestrict
import OAI.NumberTheory.Langlands.Place.ExtendEmbedding
import OAI.NumberTheory.Langlands.Tensor.Minimax
import OAI.NumberTheory.Langlands.HeightInvariance
import OAI.NumberTheory.Langlands.WeightSum
import OAI.NumberTheory.Langlands.Tensor.ComparisonChange
import OAI.NumberTheory.Langlands.Tensor.Price.Translation

/-!
# Extending comparison along the field tower

Assembly of `TowerAPI`. After the approximation lemma for modeling
local scalars by a field tower, pass single-tensor witnesses along
the tower and finish by minimax.
-/

noncomputable section

section

/-!
## Approximating coefficients in local fields

In a system of number fields where each rational polynomial eventually
splits, extend given local embeddings to those fields at any places
above the given one. Local scalars can be approximated by such images:
algebraic numbers are dense, and are in the image eventually since the
minimal polynomial splits.
-/

namespace OAI.NumberTheory.Langlands.Tensor.Tariff
open Filter Topology Polynomial

variable {Ω : Type} [NontriviallyNormedField Ω] [CharZero Ω]

-- Approximate a polynomial and one of its roots.
private theorem inClosure (B : Type) [NormedField B] [CharZero B]
    [NormedAlgebra B Ω] [IsAlgClosed Ω]
    (hd : DenseRange (algebraMap ℚ B)) (x : Ω) (hx : IsIntegral B x) :
    x ∈ closure {x | IsAlgebraic ℚ x} := by
  let f := minpoly B x
  have fm := minpoly.monic hx
  have n : 0 < (f.natDegree : ℝ) := by exact_mod_cast minpoly.natDegree_pos hx
  let k (δ : ℝ) := (((f.natDegree:ℝ) + 1) * δ) ^ ((f.natDegree:ℝ)⁻¹) * max ‖x‖ 1
  have hk : Continuous k := by
    exact ((continuous_const.mul continuous_id).rpow_const
      (fun _ => .inr (inv_nonneg.mpr n.le))).mul continuous_const
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ,hδ,hkδ⟩ : ∃ δ > 0, k δ < ε := by
    have : k 0 < ε := by
      simpa [k, Real.zero_rpow (inv_pos.mpr n).ne'] using hε
    exact ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
      (((hk.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds this))).exists
  obtain ⟨g, gm, gd, gh⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hd fm hδ
  obtain ⟨y,hy,hy'⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt
    hδ (minpoly.aeval B x) fm (gm.map _) (by rw [natDegree_map, gd]) gh (IsAlgClosed.splits _)
  refine ⟨y, ⟨g, gm.ne_zero, ?_⟩, by rw [dist_eq_norm]; exact hy'.trans hkδ⟩
  rw [← aeval_map_algebraMap B]
  exact (mem_aroots.mp hy).2

private theorem denseC : Dense {x : ℂ | IsAlgebraic ℚ x} :=
  fun x => inClosure ℝ Rat.denseRange_cast x (Algebra.IsIntegral.isIntegral x)

private theorem denseP (p : ℕ) [Fact p.Prime] :
    Dense {x : ℂ_[p] | IsAlgebraic ℚ x} := by
  intro x
  refine UniformSpace.Completion.denseRange_coe.induction_on x isClosed_closure (fun y => ?_)
  apply inClosure ℚ_[p] (Padic.denseRange_ratCast p)
  exact (Algebra.IsIntegral.isIntegral y).map (IsScalarTower.toAlgHom ℚ_[p] _ ℂ_[p])

variable {ι K L : Type} [Field K] [NumberField K] [Field L]
  {E : ι → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)]

/-- Hypotheses on a cofinal system of number fields. -/
structure Exhausts (E : ι → Type) [∀ i, Field (E i)]
    [∀ i, CharZero (E i)] (l : Filter ι) : Prop where
  fine : ∃ ε : ι → ℝ, (∀ i, 0 < ε i) ∧ Tendsto ε l (𝓝 0)
  splits : ∀ p : ℚ[X], ∀ᶠ i in l, (p.map (algebraMap ℚ (E i))).Splits

variable {l : Filter ι} {v : Place K} {τ : Tariff L} {f : K →+* L}

private theorem Exhausts.approx (h : Exhausts E l) (hd : Dense {x : Ω | IsAlgebraic ℚ x})
    (g : ∀ i, E i →+* Ω) (x : Ω) :
    ∃ y : ∀ i, E i, Tendsto (fun i => g i (y i)) l (𝓝 x) := by
  obtain ⟨ε,hε,lim⟩ := h.fine
  have near (i) : ∃ b, ∀ c, dist (g i b) x < dist (g i c) x + ε i := by
    let d := fun b => dist (g i b) x
    have bdd : BddBelow (Set.range d) := ⟨0, Set.forall_mem_range.mpr (fun _ => dist_nonneg)⟩
    obtain ⟨b,hb⟩ := (ciInf_lt_iff bdd).mp (lt_add_of_pos_right _ (hε i))
    exact ⟨b,fun c => hb.trans_le (add_le_add_left (ciInf_le bdd c) _)⟩
  choose y hy using near
  refine ⟨y, Metric.tendsto_nhds.mpr (fun δ hδ => ?_)⟩
  obtain ⟨z, ⟨p, hp, he⟩, hz⟩ := Metric.mem_closure_iff.mp (hd x) (δ/2) (half_pos hδ)
  filter_upwards [h.splits p, lim.eventually (gt_mem_nhds (half_pos hδ))] with i hs hi
  obtain ⟨c,hc⟩ : z ∈ (g i).range :=
    hs.mem_range_of_isRoot (Polynomial.map_ne_zero hp) (by
      rw [Polynomial.map_map,
        show (g i).comp (algebraMap _ _) = algebraMap ℚ Ω from Subsingleton.elim ..]
      exact (eval_map_algebraMap ..).trans he)
  refine (hy i c).trans ?_
  rw [hc, dist_comm]
  exact (add_lt_add hz hi).trans_eq (add_halves _)

omit [CharZero Ω] in
private theorem charge_small (ν : Tariff Ω) (hν : ∀ y, ν.abs y = ‖y‖)
    {x : Ω} {z : ι → Ω} (hz : Tendsto z l (𝓝 x)) :
    Tendsto (fun i => ν.charge (z i - x)) l (𝓝 ⊥) := by
  have h : Tendsto (fun i => ‖z i - x‖) l (𝓝 0) := by simpa using (hz.sub_const x).norm
  have h' := tendsto_mul_price (tendsto_const_nhds (x := ν.scale))
    ((continuous_wlog.tendsto _).comp h) (.inr ν.scale_pos)
  simpa only [charge, hν, Function.comp_apply, wlog_zero, coe_mul_bot ν.scale_ne] using h'


private theorem Realizes.local_field (h : τ.Realizes v f) :
    ∃ (Ω : Type) (_ : NontriviallyNormedField Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω)
      (_ : CompleteSpace Ω) (ν : Tariff Ω) (σ : L →+* Ω),
      Dense {x : Ω | IsAlgebraic ℚ x} ∧ (∀ y, ν.abs y = ‖y‖) ∧ ν.scale = τ.scale ∧
        ∀ x, ‖σ x‖ = τ.abs x := by
  cases v with
  | finite v =>
      obtain ⟨σ,hσ⟩ := h.2 v rfl
      exact ⟨ℂ_[v.p.val], inferInstance, inferInstance, inferInstance, inferInstance,
        ultra _ τ.scale τ.scale_pos, σ, denseP _,fun _ => rfl,rfl, fun x => (hσ x).symm⟩
  | infinite v =>
      cases τ with
      | finite _ _ _ hc => exact ((half_pos hc).ne h.compatible.side).elim
      | infinite σ c hc =>
        exact ⟨ℂ, inferInstance, inferInstance, inferInstance, inferInstance,
          .infinite (.id _) c hc, σ, denseC,fun _ => rfl,rfl, fun _ => rfl⟩

theorem Realizes.approx (h : τ.Realizes v f) (hs : Exhausts E l)
    (j : ∀ i, K →+* E i) (w : ∀ i, Place (E i)) (hw : ∀ i, (w i).restrict (j i) = v) :
    ∃ R, Approx τ (fun i => (w i).tariffAt τ.scale τ.scale_pos) l R ∧
      ∀ x, R (f x) (fun i => j i x) := by
  obtain ⟨F,_,_,_,_,ν,σ,hd,hν,hc,hσ⟩ := h.local_field
  choose g hg he using fun i => Place.exists_extend_embedding (j i) (hw i) (σ.comp f)
    (fun x => (hσ (f x)).trans (h.1 x))
  have hs' : Compatible τ ν σ := compatible_of_abs' hc (fun x => (hν _).trans (hσ x))
  have hi i : Compatible ((w i).tariffAt τ.scale τ.scale_pos) ν (g i) :=
    compatible_of_abs' (by simpa using hc) (fun x => by rw [hν, hg, Place.tariffAt_abs])
  refine ⟨fun x y => Tendsto (fun i => g i (y i)) l (𝓝 (σ x)),
    ⟨⟨fun x => hs.approx hd g (σ x), ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [map_zero]
    exact tendsto_const_nhds
  · simp only [map_one]
    exact tendsto_const_nhds
  · intro a b x y hx hy
    simp only [map_sub]
    exact hx.sub hy
  · intro a b x y hx hy
    simp only [map_mul]
    exact hx.mul hy
  · intro a x hx
    simp_rw [← hs'.charge, ← (hi _).charge]
    exact ν.tendsto_charge (charge_small ν hν hx)
  · exact tendsto_const_nhds.congr fun i => hs'.side.symm.trans (hi i).side
  · intro α β _ _ M N hN
    simp_rw [← hs'.op, ← (hi _).op]
    exact ν.tendsto_op (fun a b => charge_small ν hν (hN a b))
  · exact fun x => tendsto_const_nhds.congr fun i => (he i x).symm

end OAI.NumberTheory.Langlands.Tensor.Tariff

end

section

/-!
## Passing single witnesses through a field tower

Fix a number field K and a tensor to test. Up in each larger field,
obtain witnesses at the places over those of interest, and choose one
over each to minimize the deficit. These local witnesses then have
ultralimits over the requested ambient local fields, and the budget
passes to the limit.
-/

open Filter Topology

namespace OAI.NumberTheory.Langlands.Tensor.Price

variable {X K : Type} [PseudoMetricSpace X] [Field K] {H : Price X K}

section Limit
variable {L ι : Type} [Field L] {E : ι → Type} [∀ i, Field (E i)]
  {l : Filter ι} [NeBot l] {τ : Tariff L} {v : ∀ i, Tariff (E i)}
  {f : K →+* L} {j : ∀ i, K →+* E i} {R : L → (∀ i, E i) → Prop}
  {H' : ι → Price X K} {q : Price X L} {p : ∀ i, Price X (E i)}

private theorem compares_limit (hH : H.MetricLaw .trivial) (ht : Tendsto H' l (𝓝 H))
    (hp : ∀ i, (p i).Compares (H' i) (j i) (v i))
    (hq : q.LimitOf p l R) (hr : τ.Approx v l R)
    (hf : ∀ x, R (f x) (fun i => j i x)) :
    q.Compares H f τ := by
  have w := hq.width hr.toApproxScalars (fun i => (hp i).toWeakLaw)
  have law := hq.law hr (fun i => (hp i).toLaw)
  refine ⟨⟨law, fun x y => tendsto_nhds_unique_of_eventuallyEq (w _) tendsto_const_nhds
    (Eventually.of_forall (fun i => (hp i).gap_eq x y))⟩,
    .of_inherit law.toWeakLaw ?_, ?_⟩
  · intro α β _ _ A B M
    let N := fun i => M.map (j i)
    have hM : ∀ a b, R (M.map f a b) (fun i => N i a b) := fun a b => hf (M a b)
    exact hq.cost hr.toApproxScalars hM ((tendsto_eval ht _ _).add (hr.op hM))
      (fun i => (hp i).inherit_cost A B M)
  · intro ha s
    exact tendsto_nhds_unique_of_eventuallyEq (w s) (tendsto_width ht hH.toWeakLaw s)
      ((hr.side.eventually (lt_mem_nhds ha)).mono fun i hi => (hp i).width_infinite hi s)

omit [NeBot l] in
private theorem deficit_limit (hH : H.MetricLaw .trivial) (ht : Tendsto H' l (𝓝 H))
    (law : q.Law τ)
    (hq : q.LimitOf p l R) (hr : τ.Approx v l R)
    (hf : ∀ x, R (f x) (fun i => j i x))
    (hc : Tendsto (fun i => (v i).scale) l (𝓝 τ.scale))
    {α} [Finite α] (A : Format X α) {t : α → K} (hn : t ≠ 0) :
    Tendsto (fun i => (p i).deficit (H' i) (j i) (v i) A t) l
      (𝓝 (q.deficit H f τ A t)) := by
  have hm : f ∘ t ≠ 0 := fun h => hn (funext fun a =>
    f.injective ((congrFun h a).trans (map_zero f).symm))
  have ht' : ∀ a, R ((f ∘ t) a) (fun i => (j i ∘ t) a) := fun a => hf (t a)
  unfold deficit
  exact ((((continuousAt_unbotD 0 (hH.bot_iff.not.mpr hn)).tendsto.comp
    (tendsto_eval ht A t)).add
      ((continuousAt_unbotD 0 (τ.vec_eq_bot.not.mpr hm)).tendsto.comp (hr.vec ht'))).sub
    ((continuousAt_unbotD 0 (law.bot_iff.not.mpr hm)).tendsto.comp (hq A ht'))).div hc τ.scale_ne

end Limit

variable [NumberField K] {s : Scope} {I : Type} [Fintype I]

private theorem select {F : Type} [Field F] [NumberField F]
    (j : K →+* F) {G : Price X F} (hg : G.SingleWitness s)
    (v : I → Place K) (hv : Function.Injective v) (hs : ∀ i, s.includes (v i))
    (c : I → ℝ) (hc : ∀ i, 0 < c i)
    {α} [Finite α] (A : Format X α) (t : α → K) (ht : t ≠ 0) :
    ∃ (w : I → Place F) (p : I → Price X F),
      (∀ i, (w i).restrict j = v i) ∧
      (∀ i, (p i).Compares (G.over j) j ((w i).tariffAt (c i) (hc i))) ∧
      ∑ i, (v i).weight *
        (p i).deficit (G.over j) j ((w i).tariffAt (c i) (hc i)) A t ≤ height t := by
  let J (i : I) := {w // w ∈ (v i).over j}
  let over : Sigma J → Place F := fun z => z.2.val
  have rest (i) (w : J i) : w.val.restrict j = v i := (w.val.mem_over ..).mp w.property
  have inj : Function.Injective over := by
    rintro ⟨i,w⟩ ⟨i',w'⟩ (h : w.val = w'.val)
    have h' : i = i' := hv (by rw [← rest i w, ← rest i' w', h])
    subst i'
    rw [show w = w' from Subtype.ext h]
  have incl : ∀ z, s.includes (over z) := by
    have sub (w : Place F) : s.includes (w.restrict j) → s.includes w := by
      cases w <;> cases s <;> exact id
    rintro ⟨i,w⟩
    exact sub w.val ((rest i w).symm ▸ hs i)
  have hn : j ∘ t ≠ 0 := fun h => ht (funext fun a =>
    j.injective ((congrFun h a).trans (map_zero j).symm))
  obtain ⟨p, hp, budget⟩ := hg over inj incl (fun z => c z.1) (fun z => hc _) A _ hn
  rw [height_comp, Fintype.sum_sigma] at budget
  have we (i) : ∑ w : J i, w.val.weight = (v i).weight := by
    have h := (v i).sum_weight_over j
    rw [← Finset.sum_attach] at h
    simpa [J] using h
  have ne (i) : Nonempty (J i) := by
    by_contra h
    have : IsEmpty (J i) := not_nonempty_iff.mp h
    exact (v i).weight_pos.ne (by rw [← we]; simp)
  let δ i (w : J i) :=
    (p ⟨i,w⟩).deficit G (.id _) (w.val.tariffAt (c i) (hc i)) A (j ∘ t)
  choose w hw using fun i => Finite.exists_min (δ i)
  refine ⟨fun i => (w i).val, fun i => p ⟨i,w i⟩, fun i => rest i (w i), ?_, ?_⟩
  · intro i
    dsimp only
    rw [← over_id (p _)]
    exact (hp ⟨i,w i⟩).over j j (.id _) (fun _ => rfl)
      (Tariff.compatible_of_abs' rfl (fun _ => rfl))
  · refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) budget
    rw [← we, Finset.sum_mul]
    simp only [deficit, over_eval]
    exact Finset.sum_le_sum (fun a _ =>
      mul_le_mul_of_nonneg_left (hw i a) a.val.weight_pos.le)

/-- Through an exhausting system of number fields, single witnesses
give witnesses over arbitrary realizing fields. -/
theorem witnesses_limit {ι : Type} {u : Ultrafilter ι}
    {E : ι → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)]
    (hH : H.MetricLaw .trivial)
    (he : Tariff.Exhausts E u)
    (j : ∀ i, K →+* E i)
    {G : ∀ i, Price X (E i)} (hg : ∀ i, (G i).SingleWitness s)
    (hl : Tendsto (fun i => (G i).over (j i)) u (𝓝 H))
    {κ : Type} (v : κ → Place K) (hv : Function.Injective v) (hs : ∀ i, s.includes (v i))
    {L : κ → Type} [∀ i, Field (L i)] (f : ∀ i, K →+* L i)
    (τ : ∀ i, Tariff (L i)) (hr : ∀ i, (τ i).Realizes (v i) (f i)) :
    Witnesses H v f τ := by
  intro z α _ A t ht
  choose w p hw hp hb using fun i => select (j i) (hg i)
    (fun a : z => v a) (hv.comp Subtype.val_injective) (fun _ => hs _)
    (fun a => (τ a).scale) (fun a => (τ a).scale_pos) A t ht
  let tff := fun i a => (w i a).tariffAt (τ a).scale (τ a).scale_pos
  have aux (a : z) : ∃ q, Compares q H (f a) (τ a) ∧
      Tendsto (fun i => (p i a).deficit ((G i).over (j i)) (j i) (tff i a) A t)
        u (𝓝 (q.deficit H (f a) (τ a) A t)) := by
    obtain ⟨R, hR, hf⟩ := (hr a).approx he j (fun i => w i a) (fun i => hw i a)
    obtain ⟨q, hq, qlaw, _⟩ := exists_limitOf hR (fun i => (hp i a).toLaw)
      (d := dist) (fun x y => tendsto_const_nhds.congr
        (fun i => ((hp i a).gap_eq x y).symm))
    exact ⟨q, compares_limit hH hl (fun i => hp i a) hq hR hf,
      deficit_limit hH hl qlaw hq hR hf (tendsto_const_nhds.congr
        (fun i => (Place.tariffAt_scale ..).symm)) A ht⟩
  choose q hq hd using aux
  exact ⟨q, hq, le_of_tendsto' (tendsto_finsetSum _
    (fun a _ => tendsto_const_nhds.mul (hd a))) hb⟩

end OAI.NumberTheory.Langlands.Tensor.Price

end

section

/-!
## Finishing the tower argument

Take the ultralimit of geometric prices over a cofinal system of
totally complex number fields. Restriction to a fixed number field
gives a limit as in `witnesses_limit`, and we finish by minimax.
-/

open Filter Topology NumberField

namespace OAI.NumberTheory.Langlands.Tensor

namespace Tower

variable {A : Type} [Field A] [CharZero A]

private theorem family [IsAlgClosure ℚ A] :
    ∃ (ι : Type) (u : Ultrafilter ι) (E : ι → IntermediateField ℚ A),
      (∀ i, NumberField (E i)) ∧ (∀ i, IsTotallyComplex (E i)) ∧
      (∀ x, ∀ᶠ i in (u : Filter ι), x ∈ E i) ∧
      ∃ ε : ι → ℝ, (∀ i, 0 < ε i) ∧ Tendsto ε u (𝓝 0) := by
  classical
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨j, hj⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : A) (by decide : 0 < 2)
  let ι := Finset A × ℕ
  let S (i : ι) := insert j i.1
  let E (i : ι) := IntermediateField.adjoin ℚ (S i : Set A)
  let u : Ultrafilter ι := Ultrafilter.of atTop
  have hu : (u : Filter ι) ≤ atTop := Ultrafilter.of_le _
  refine ⟨ι,u,E,?_,?_,?_,?_⟩
  · intro i
    have : FiniteDimensional ℚ (E i) :=
      IntermediateField.finiteDimensional_adjoin
        (S := (S i : Set A)) (fun x _ => Algebra.IsIntegral.isIntegral x)
    exact {}
  · intro i
    let b : E i := ⟨j, IntermediateField.subset_adjoin ℚ _
      (Finset.mem_insert_self ..)⟩
    have hb : b^2 = -1 := Subtype.ext hj
    constructor
    intro v
    rw [← InfinitePlace.not_isReal_iff_isComplex]
    intro h
    have := congrArg (InfinitePlace.embedding_of_isReal h) hb
    rw [map_pow, map_neg, map_one] at this
    nlinarith
  · exact fun x => ((eventually_ge_atTop (({x},0) : ι)).filter_mono hu).mono
      (fun i hi => IntermediateField.subset_adjoin ℚ _
        (Finset.mem_insert_of_mem (hi.1 (Finset.mem_singleton_self x))))
  · refine ⟨fun i => 1 / ((i.2 : ℝ) + 1), fun _ => by positivity, ?_⟩
    have h : Tendsto (fun i : ι => i.2) u atTop := by
      rw [tendsto_atTop]
      exact (fun n => ((eventually_ge_atTop ((∅,n) : ι)).filter_mono hu).mono
        (fun i hi => hi.2))
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp h

variable {ι : Type} {E : ι → IntermediateField ℚ A} {l : Filter ι}

open Polynomial in
private theorem exhausts [IsAlgClosed A] (hc : ∀ x, ∀ᶠ i in l, x ∈ E i)
    (hf : ∃ ε : ι → ℝ, (∀ i, 0 < ε i) ∧ Tendsto ε l (𝓝 0)) :
    Tariff.Exhausts (fun i => E i) l := by
  classical
  refine ⟨hf,fun p => ?_⟩
  let S := (p.map (algebraMap ℚ A)).roots.toFinset
  filter_upwards [eventually_all.mpr (fun x : S => hc x)] with i hi
  let j := (E i).val.toRingHom
  have e : ((p.map (algebraMap ℚ (E i))).map j) = p.map (algebraMap ℚ A) := by
    rw [Polynomial.map_map]
    exact congrArg (fun f => p.map f) (Subsingleton.elim _ _)
  refine Splits.of_splits_map j (IsAlgClosed.splits _) ?_
  rw [e]
  exact fun a ha => ⟨⟨a,hi ⟨a,Multiset.mem_toFinset.mpr ha⟩⟩, rfl⟩

private def Rel (E : ι → IntermediateField ℚ A) (l : Filter ι)
    (x : A) (y : ∀ i, E i) : Prop :=
  ∀ᶠ i in l, (y i : A) = x

private theorem approx (hc : ∀ x, ∀ᶠ i in l, x ∈ E i) :
    Tariff.Approx .trivial (fun _ => .trivial) l (Rel E l) := by
  classical
  refine Tariff.ApproxScalars.nonarch ?_ rfl (fun _ => rfl)
  constructor
  · intro a
    refine ⟨fun i => if h : a ∈ E i then ⟨a,h⟩ else 0,
      (hc a).mono fun i hi => ?_⟩
    simp [hi]
  · exact Eventually.of_forall (fun _ => rfl)
  · exact Eventually.of_forall (fun _ => rfl)
  · exact fun hx hy => (hx.and hy).mono
      (fun i hi => congrArg₂ (· - ·) hi.1 hi.2)
  · exact fun hx hy => (hx.and hy).mono
      (fun i hi => congrArg₂ (· * ·) hi.1 hi.2)
  · intro a x hx
    exact tendsto_const_nhds.congr' (hx.mono fun i hi =>
      (congrArg Tariff.trivial.charge hi.symm).trans
        ((Tariff.compatible_trivial (E i).val.toRingHom).charge _))
  · exact tendsto_const_nhds

-- After changing index on an exceptional set, have embeddings everywhere.
private theorem reindex (hc : ∀ x, ∀ᶠ i in l, x ∈ E i) [l.NeBot]
    {K : Type} [Field K] [NumberField K] (j : K →+* A) :
    ∃ b : ι → ι, Tendsto b l l ∧ ∀ i x, j x ∈ E (b i) := by
  classical
  obtain ⟨x,hx⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨i₀,hi₀⟩ := (hc (j x)).exists
  refine ⟨fun i => if j x ∈ E i then i else i₀,
    tendsto_id.congr' ((hc (j x)).mono fun i h => (ite_eq_left h).symm), ?_⟩
  intro i y
  let b := if j x ∈ E i then i else i₀
  have he : j x ∈ E b := by dsimp [b]; split <;> assumption
  have : ⊤ ≤ (E b).comap j.toRatAlgHom := by
    rw [← hx, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact he
  exact this (show y ∈ (⊤ : IntermediateField ℚ K) from trivial)

open Price

variable {X : Type} [PseudoMetricSpace X] {H : Price X A}
    {G : ∀ i, Price X (E i)}

private def Testable (H : Price X A) (s : Scope) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (j : K →+* A),
    ∀ {κ : Type} (v : κ → Place K), Function.Injective v → (∀ i, s.includes (v i)) →
    ∀ {L : κ → Type} [∀ i, Field (L i)] (f : ∀ i, K →+* L i) (τ : ∀ i, Tariff (L i)),
      (∀ i, (τ i).Realizes (v i) (f i)) →
      Witnesses (H.over j) v f τ

private theorem testable [IsAlgClosed A] {u : Ultrafilter ι}
    (hc : ∀ x, ∀ᶠ i in (u : Filter ι), x ∈ E i)
    (hf : ∃ ε : ι → ℝ, (∀ i, 0 < ε i) ∧ Tendsto ε u (𝓝 0))
    [∀ i, NumberField (E i)]
    (hH : H.MetricLaw .trivial) (h : H.LimitOf G u (Rel E u))
    {s} (hg : ∀ i, (G i).SingleWitness s) :
    Testable H s := by
  intro K _ _ j κ v hv hs L _ f τ hr
  obtain ⟨b,hb,hj⟩ := reindex hc j
  have he : Tariff.Exhausts (fun i => E (b i)) u :=
    exhausts (fun x => hb.eventually (hc x)) hf
  let j' := fun i => j.codRestrict _ (hj i)
  refine witnesses_limit (hH.over (Tariff.compatible_trivial j)) he j'
    (fun i => hg (b i)) ?_ v hv hs f τ hr
  rw [Price.tendsto_iff]
  intro α _ B t
  obtain ⟨r,_,hr⟩ := (approx hc).selector
  let y := fun i => r i ∘ (j ∘ t)
  simp only [over_eval]
  refine ((h B (u := y) (fun a => hr _)).comp hb).congr' ?_
  filter_upwards [hb.eventually (eventually_all.mpr fun a => hr (j (t a)))] with i hi
  have eq : y (b i) = j' i ∘ t := funext fun a => Subtype.ext (hi a)
  simp only [Function.comp_apply, eq]

private theorem build [Nonempty X] [SMul ℝ X] [IsAlgClosure ℚ A]
    {s} (base : BasicAdelic X s) :
    ∃ H : Price X A, H.MetricLaw .trivial ∧ H.Homogeneous ∧ Testable H s := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨ι,u,E,hn,hc,hcov,hf⟩ := family (A := A)
  choose G hl hh hw using fun i => base (E i)
  let : SingleWitnessAPI := singleWitnessAPI
  have hg i : (G i).SingleWitness s := (hl i).singleWitness_iff.mpr (hw i)
  obtain ⟨H,h,hHl,hHd⟩ := exists_limitOf (approx hcov)
    (fun i => (hl i).toLaw) (d := dist)
    (fun x y => tendsto_const_nhds.congr (fun i => ((hl i).gap_eq x y).symm))
  refine ⟨H,⟨hHl,hHd⟩,?_,testable hcov hf ⟨hHl,hHd⟩ h hg⟩
  intro r hr
  refine Price.ext fun B t => ?_
  rw [along_eval, scale_eval]
  obtain ⟨σ,_,hσ⟩ := (approx hcov).selector
  let y := fun i => σ i ∘ t
  exact tendsto_nhds_unique_of_eventuallyEq
    (h _ (u := y) (fun a => hσ _))
    (tendsto_mul_price tendsto_const_nhds (h _ (u := y) (fun a => hσ _)) (.inr hr))
    (Eventually.of_forall fun i => by
      simpa only [along_eval, scale_eval] using congrArg (fun p => eval p B (y i)) (hh i r hr))

private theorem adelic [Nonempty X] [SMul ℝ X] {s} (base : BasicAdelic X s) :
    Adelic X s ∅ := by
  intro A _ _ _
  obtain ⟨H,h,hh,hw⟩ := build (A := A) base
  refine ⟨H,h,hh,fun _ h => h.elim, ?_⟩
  intro K _ _ j κ v hv hs L _ f τ hr
  exact (hw j v hv hs f τ hr).laws (h.over (Tariff.compatible_trivial j))

end Tower

public theorem proveTowerAPI [PlacementAPI] : TowerAPI where
  adelic := Tower.adelic
  euclidean := by
    intro base X _ _ _ A _ _ _
    obtain ⟨H,h,hh,hw⟩ := Tower.build (A := A) (base X)
    have hf : H.FlatGap .trivial := by
      constructor
      · intro z x y
        rw [h.gap_eq, h.gap_eq, dist_add_left]
      · intro a x y
        rw [h.gap_eq, h.gap_eq, dist_smul₀, Real.norm_eq_abs]
    let g (a x : X) := x + a
    have hi (a) : H.along (g a) = H := by
      refine Price.ext fun B t => ?_
      rw [Price.along_eval, show g a = (a + ·) from funext (fun x => add_comm x a)]
      exact h.eval_shift rfl hf a B t
    refine ⟨H,h,hh,?_,?_⟩
    · rintro _ ⟨a,rfl⟩; exact hi a
    · intro K _ _ j κ v hv hs L _ f τ hr
      obtain ⟨μ,hμ⟩ := Mean.exists_invariant X
      exact (hw j v hv hs f τ hr).stationary_laws (h.over (Tariff.compatible_trivial j))
        g (fun a => isometry_add_right a)
        (fun a => by rw [Price.over_along, hi])
        (fun a b => funext fun x => (add_assoc x a b).symm)
        μ hμ

end OAI.NumberTheory.Langlands.Tensor

end
