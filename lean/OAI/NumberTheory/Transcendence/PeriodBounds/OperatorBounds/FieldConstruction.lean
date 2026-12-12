module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.LocalExtension
import Mathlib.SetTheory.Cardinal.Subfield
import Mathlib.FieldTheory.AlgebraicClosure
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.Scale
import all OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.ValueGroupExtension
import OAI.NumberTheory.Transcendence.Schanuel.CAT.PointedLimit

-- Reuse (small) LocalWeights.ValueGroup.quotient_exists. Also brings in classification, cardinal,
-- Cp density etc dependencies used here, just like LocalWeights.ValueGroup.to_complex.

/-!
# LocalUltralimit existence

Adaptation of OAI.NumberTheory.Transcendence.PadicSchanuel LocalWeights.ValueGroup: direct port below to general index set
(argument on the ultrapower relabeled); quotient→field construction unchanged save indexing;
also reworked lift step.
See PadicSchanuel.LocalWeights.ValueGroupExtension
and LocalUltralimit. For completeness reuse Schanuel.CAT.PointedLimit
(metric pointed ultralimits). For charts, compare the earlier p-adic domain rescaling argument
(smaller field), PeriodRelations Dcr HubLogic (closure), Deep Fontaine Embed (extension,
not here needing room to spare); see also applicable credits.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue OAI.NumberTheory.Transcendence.Schanuel.CAT OAI.NumberTheory.Transcendence.PadicSchanuel LocalWeights.ValueGroup
open Filter Topology

variable {p : ℕ} [Fact p.Prime]

private lemma completed {J : Type} (u : Ultrafilter J) [UL.Free u] [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue ℂ]
    (m : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltralimitPriceModel ℂ (fun _ => ℂ_[p]) u)
    (h : ∀ x : J → ℂ_[p], (∃ r, ∀ᶠ i in u, ‖x i‖ ≤ r) → ∃ a, m.R a x) :
    CompleteSpace (WithAbs (ν : AbsoluteValue ℂ ℝ)) := by
  let L := UL u (0 : J → ℂ_[p])
  let F := WithAbs (ν : AbsoluteValue ℂ ℝ)
  have near (a : F) : UL.Near u (m.rep (WithAbs.ofAbs a)) 0 :=
    UL.Near.of_tendsto (a := ν (WithAbs.ofAbs a)) (by
      simp only [Pi.zero_apply, dist_zero_right]
      exact m.norm (m.represents _))
  have pull {a b : F} {x y} (hx : m.R (WithAbs.ofAbs a) x) (hy : m.R (WithAbs.ofAbs b) y) :
      Tendsto (fun i => dist (x i) (y i)) u (𝓝 (dist a b)) := by
    rw [dist_eq_norm_sub a b]
    simp only [dist_eq_norm_sub]
    exact m.norm (m.sub hx hy)
  choose f hf using fun a : F => (near a).lim
  have iso : Isometry f := Isometry.of_dist_eq fun a b =>
    tendsto_nhds_unique ((hf a).dist (hf b)) (pull (m.represents _) (m.represents _))
  have onto : Function.Surjective f := by
    intro b
    obtain ⟨a, ha⟩ := h b.rep (by simpa [UL.Near] using b.lim_rep.bounded)
    let c : F := WithAbs.toAbs _ a
    exact ⟨c, ((hf c).eq_iff b.lim_rep).mpr (by
      simpa using pull (a := c) (b := c) (m.represents _) ha)⟩
  let e : F ≃ᵢ L := ⟨.ofBijective f ⟨iso.injective, onto⟩, iso⟩
  exact e.completeSpace_iff.mpr (inferInstanceAs (CompleteSpace (UL _ _)))

namespace Outpour

variable {J : Type}

open scoped Classical

variable (F : Type) [NormedField F] (u : Ultrafilter J)

open scoped NNReal

def B : Subring (J → F) where
  carrier := {x | ∃ r : ℝ≥0, ∀ᶠ n in u, ‖x n‖₊ ≤ r}
  zero_mem' := ⟨‖(0:F)‖₊, .of_forall fun _ => le_rfl⟩
  one_mem' := ⟨‖(1:F)‖₊, .of_forall fun _ => le_rfl⟩
  neg_mem' := by
    rintro x ⟨_,h⟩
    exact ⟨_,h.mono fun n hn => (nnnorm_neg (x n)).trans_le hn⟩
  add_mem' := by
    rintro x y ⟨_,h⟩ ⟨_,k⟩
    exact ⟨_,(h.and k).mono fun n e => (nnnorm_add_le (x n) (y n)).trans (add_le_add e.1 e.2)⟩
  mul_mem' := by
    rintro x y ⟨_,h⟩ ⟨_,k⟩
    exact ⟨_,(h.and k).mono fun n e => (nnnorm_mul (x n) (y n)).trans_le (mul_le_mul' e.1 e.2)⟩

def const : F →+* B F u :=
  (Pi.constRingHom J F).codRestrict (B F u) (fun x => ⟨‖x‖₊,.of_forall fun _ => le_rfl⟩)

variable {F u}

lemma mem_B {x : J → F} {r} (h : Tendsto (fun n => ‖x n‖) u (𝓝 r)) : x ∈ B F u := by
  obtain ⟨b,hb⟩ := h.isBoundedUnder_le.eventually_le
  exact ⟨b.toNNReal,hb.mono fun n hn => show ‖x n‖ ≤ _ from hn.trans (Real.le_coe_toNNReal b)⟩

def value (x : B F u) : ℝ := limUnder u fun n => ‖x.val n‖

lemma limit (x : B F u) : Tendsto (fun n => ‖x.val n‖) u (𝓝 (value x)) := by
  obtain ⟨r,h⟩ := x.property
  have k : UL.Near u x.val 0 := ⟨r, by simp only [Pi.zero_apply,dist_zero_right]; exact h⟩
  simpa [value] using k.tendsto

lemma value_mul (x y : B F u) : value (x*y) = value x * value y :=
  tendsto_nhds_unique_of_eventuallyEq (limit _) ((limit x).mul (limit y))
    (.of_forall fun n => norm_mul (x.val n) (y.val n))

variable (F u)
def semi : RingSeminorm (B F u) where
  toFun := value
  map_zero' := tendsto_nhds_unique_of_eventuallyEq (limit _) tendsto_const_nhds
    (.of_forall fun _ => norm_zero (E := F))
  add_le' x y := le_of_tendsto_of_tendsto' (limit _) ((limit x).add (limit y))
    fun n => norm_add_le (x.val n) (y.val n)
  neg' x := tendsto_nhds_unique_of_eventuallyEq (limit _) (limit x)
    (.of_forall fun n => norm_neg (x.val n))
  mul_le' x y := (value_mul x y).le

variable [IsUltrametricDist F]

lemma field_exists :
    ∃ (S : Type) (_ : Field S) (_ : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue S) (q : B F u →+* S), Function.Surjective q ∧
      ∀ x : B F u, Tendsto (fun n => ‖x.val n‖) u (𝓝 (ν (q x))) := by
  obtain ⟨S,_,q,surj,h⟩ := quotient_exists (semi F u)
  change ∀ x, ‖q x‖ = value x at h
  have l (x : B F u) : Tendsto (fun n => ‖x.val n‖) u (𝓝 ‖q x‖) := h x ▸ limit x
  have one : ‖(1:S)‖ = 1 := by
    rw [← map_one q]
    exact tendsto_nhds_unique_of_eventuallyEq (l _) tendsto_const_nhds
      (.of_forall fun _ => (norm_one : ‖(1:F)‖ = 1))
  have field : IsField S := by
    refine ⟨⟨1,0,fun e => by simp [e] at one⟩,mul_comm,?_⟩
    intro a ha
    obtain ⟨x,rfl⟩ := surj a
    have p := norm_pos_iff.mpr ha
    let y : B F u := ⟨fun n => (x.val n)⁻¹,
      mem_B (by simpa using (l x).inv₀ p.ne')⟩
    refine ⟨q y, ?_⟩
    rw [← map_mul, ← map_one q, ← sub_eq_zero, ← map_sub, ← norm_eq_zero]
    apply tendsto_nhds_unique_of_eventuallyEq (l _) tendsto_const_nhds
    filter_upwards [(l x).eventually (lt_mem_nhds p)] with n hn
    change ‖x.val n * (x.val n)⁻¹ - 1‖ = 0
    rw [mul_inv_cancel₀ (norm_pos_iff.mp hn),sub_self,norm_zero]
  let w : AbsoluteValue S ℝ := {
    toFun := norm
    nonneg' := norm_nonneg
    eq_zero' := fun _ => norm_eq_zero
    add_le' := norm_add_le
    map_mul' := by
      intro a b
      obtain ⟨x,rfl⟩ := surj a
      obtain ⟨y,rfl⟩ := surj b
      rw [← map_mul,h,h,h,value_mul] }
  have ultra : IsNonarchimedean w := by
    intro a b
    obtain ⟨x,rfl⟩ := surj a
    obtain ⟨y,rfl⟩ := surj b
    rw [← map_add]
    exact le_of_tendsto_of_tendsto' (l _) ((l x).max (l y))
      fun n => IsUltrametricDist.norm_add_le_max (x.val n) (y.val n)
  let := field.toField
  exact ⟨S,inferInstance,⟨w,ultra⟩,q,surj,l⟩

variable {F u}

open Polynomial in
omit [IsUltrametricDist F] in
lemma algClosed [IsAlgClosed F] {S : Type} [Field S] (q : B F u →+* S)
    (h : Function.Surjective q) : IsAlgClosed S := by
  apply IsAlgClosed.of_exists_root
  intro g mg ig
  obtain ⟨p,rfl,d,m⟩ := lifts_and_degree_eq_and_monic (Polynomial.map_surjective q h g) mg
  let π (n : J) : B F u →+* F := (Pi.evalRingHom _ n).comp (B F u).subtype
  choose x hx using fun n => IsAlgClosed.exists_root (p.map (π n))
    (by rw [m.degree_map,d]; exact ig.degree_pos.ne')
  have b : x ∈ B F u := by
    choose r hr using fun i => (p.coeff i).property
    let s := Finset.range p.natDegree
    refine ⟨s.sup r + 1, ?_⟩
    filter_upwards [(eventually_all_finset s).mpr fun i _ => hr i] with n hn
    refine ((hx n).norm_lt_cauchyBound (m.map _).ne_zero).le.trans ?_
    rw [cauchyBound,m.natDegree_map,(m.map _).leadingCoeff,nnnorm_one,div_one]
    refine add_le_add (Finset.sup_le fun i hi => ?_) le_rfl
    rw [coeff_map]
    exact (hn i hi).trans (Finset.le_sup (f := r) hi)
  let y : B F u := ⟨x,b⟩
  have e : p.eval y = 0 := by
    ext n
    change π n _ = 0
    rw [← eval_map_apply]
    exact hx n
  exact ⟨q y, by rw [eval_map_apply,e,map_zero]⟩

end Outpour

open Cardinal
open scoped Classical

variable {J F : Type} {u : Ultrafilter J} [Field F] [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue F]

-- Adapted from LocalUltralimit.
private lemma inund (m : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltralimitPriceModel F (fun _ => ℂ_[p]) u) (ι : ℂ_[p] →+* F)
    (c : ∀ z, m.R (ι z) (fun _ => z))
    (d : ∀ x, (∃ r, ∀ᶠ j in u, ‖x j‖ ≤ r) → ∃ a, m.R a x) :
    BoundedUltralimit m ι := by
  have eq_iff {a b x y} (hx : m.R a x) (hy : m.R b y) :
      a = b ↔ Tendsto (fun j => ‖x j - y j‖) u (𝓝 0) := by
    have t := m.norm (m.sub hx hy)
    constructor
    · rintro rfl; rw [sub_self,map_zero] at t; exact t
    · intro s; simpa [sub_eq_zero] using tendsto_nhds_unique t s
  refine ⟨c, fun z => tendsto_nhds_unique (m.norm (c z)) tendsto_const_nhds,
    ?_, ?_, eq_iff, ?_, fun P _ _ _ L _ _ h => m.price_lim (fun _ => P) L h,
    fun _ _ _ _ _ _ _ => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.lower ..⟩
  · intro x
    exact ⟨fun ⟨_,h⟩ => (m.norm h).isBoundedUnder_le, d x⟩
  · intro a
    obtain ⟨x,h⟩ := m.total a
    let y j := if ‖x j‖ ≤ ν a + 1 then x j else 0
    have hb j : ‖y j‖ ≤ ν a + 1 := by
      unfold y
      split
      · assumption
      · exact norm_zero.trans_le (add_nonneg (ν.nonneg _) zero_le_one)
    obtain ⟨b,g⟩ := d y ⟨_,.of_forall hb⟩
    refine ⟨y, ?_, hb⟩
    have e : a = b := (eq_iff h g).mpr (tendsto_const_nhds.congr' (by
      filter_upwards [(m.norm h).eventually (ge_mem_nhds (lt_add_one (ν a)))]
        with j (hj : ‖x j‖ ≤ ν a + 1)
      simp [y,hj]))
    rwa [e]
  · intro a x ha hx
    have n := m.norm hx
    change Tendsto (fun j => ‖x j‖) _ _ at n
    have ne : ν a ≠ 0 := by simpa
    have e : ∀ᶠ j in u, x j ≠ 0 := by
      filter_upwards [n.eventually (isOpen_ne.mem_nhds ne)] with _ h
      exact norm_ne_zero_iff.mp h
    obtain ⟨b,g⟩ := d (fun j => (x j)⁻¹)
      (show ∃ _, _ from
        (show Tendsto (fun j => ‖(x j)⁻¹‖) _ _ by simpa using n.inv₀ ne).isBoundedUnder_le)
    have eq : a * b = 1 := (eq_iff (m.mul hx g) m.one).mpr (tendsto_const_nhds.congr'
      (e.mono fun _ hj => by simp [hj]))
    exact ⟨inv_eq_of_mul_eq_one_right eq ▸ g, e⟩

private lemma worlds (p : ℕ) [Fact p.Prime] (u : Ultrafilter J) :
    ∃ (F : Type) (_ : Field F) (_ : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue F)
      (m : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltralimitPriceModel F (fun _ => ℂ_[p]) u) (ι : ℂ_[p] →+* F)
      (_ : IsAlgClosed F), BoundedUltralimit m ι ∧ (Countable J → #F ≤ 𝔠) := by
  obtain ⟨E,_,_,q,h,g⟩ := Outpour.field_exists ℂ_[p] u
  let m : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltralimitPriceModel E (fun _ => ℂ_[p]) u := {
    R a x := ∃ y : Outpour.B ℂ_[p] u, q y = a ∧ y.val = x
    total a := (h a).elim fun y e => ⟨_,y,e,rfl⟩
    zero := ⟨_,map_zero q,rfl⟩
    one := ⟨_,map_one q,rfl⟩
    neg := by rintro _ _ ⟨y,rfl,rfl⟩; exact ⟨_,map_neg q y,rfl⟩
    add := by rintro _ _ _ _ ⟨y,rfl,rfl⟩ ⟨z,rfl,rfl⟩; exact ⟨_,map_add q y z,rfl⟩
    mul := by rintro _ _ _ _ ⟨y,rfl,rfl⟩ ⟨z,rfl,rfl⟩; exact ⟨_,map_mul q y z,rfl⟩
    norm := by rintro _ _ ⟨y,rfl,rfl⟩; exact g y}
  refine ⟨E, inferInstance, inferInstance, m, q.comp (Outpour.const _ u),
    Outpour.algClosed q h, inund _ _ (fun z => ⟨Outpour.const _ u z,rfl,rfl⟩) ?_, fun _ => ?_⟩
  · rintro x ⟨r,hr⟩
    exact ⟨_,⟨x,r.toNNReal,hr.mono fun _ hj =>
      hj.trans (Real.le_coe_toNNReal r)⟩, rfl,rfl⟩
  · refine (mk_le_of_surjective h).trans ((mk_subtype_le _).trans ?_)
    rw [mk_arrow, Deep.Leading.cp_card p,lift_id,lift_id]
    exact (power_le_power_left continuum_ne_zero mk_le_aleph0).trans_eq continuum_power_aleph0

omit [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue F] in
private lemma embed_small [IsAlgClosed F] (ι : ℂ_[p] →+* F)
    (s : Set F) (hs : #s ≤ 𝔠) :
    ∃ χ : ℂ →+* F, s ∪ Set.range ι ⊆ Set.range χ := by
  have : CharZero F := charZero_of_injective_ringHom ι.injective
  let t := s ∪ Set.range ι
  have hi : #(Set.range ι) = 𝔠 := (mk_range_eq _ ι.injective).trans (Deep.Leading.cp_card p)
  have ht : #t ≤ 𝔠 := (mk_union_le ..).trans (add_le_of_le aleph0_lt_continuum.le hs hi.le)
  let K := Subfield.closure t
  have hK : #K ≤ 𝔠 :=
    (Subfield.cardinalMk_closure_le_max t).trans (max_le ht aleph0_lt_continuum.le)
  let E := algebraicClosure K F
  have inc {x} (hx : x ∈ t) : x ∈ E :=
    E.algebraMap_mem (⟨x,Subfield.subset_closure hx⟩ : K)
  have le : #E ≤ 𝔠 :=
    (Algebra.IsAlgebraic.cardinalMk_le_max K E).trans (max_le hK aleph0_lt_continuum.le)
  have ge : 𝔠 ≤ #E :=
    hi.symm.trans_le (mk_subtype_mono fun _ h => inc (Or.inr h))
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed K
  obtain ⟨e⟩ : Nonempty (ℂ ≃+* E) := IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (by rw [mk_complex]; exact aleph0_lt_continuum)
    (Cardinal.eq.mp (by rw [mk_complex]; exact le_antisymm ge le))
  refine ⟨E.val.toRingHom.comp e.toRingHom, ?_⟩
  intro x hx
  obtain ⟨a,h⟩ := e.surjective ⟨x,inc hx⟩
  exact ⟨a, congr_arg Subtype.val h⟩

private lemma embed_norm [IsAlgClosed F] [UL.Free u]
    (m : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltralimitPriceModel F (fun _ => ℂ_[p]) u) (ι : ℂ_[p] →+* F)
    (d : BoundedUltralimit m ι) (s : Set F) (hs : #s ≤ 𝔠) :
    ∃ (_ : HasFullValueGroup) (χ : ℂ →+* F), (s ∪ Set.range ι ⊆ Set.range χ) ∧
      ∀ z, ν (χ z) = ν z := by
  -- As LocalWeights.ValueGroup.lift, along any escaping sequence.
  obtain ⟨n,hn⟩ := UL.Free.exists_tendsto (U := u)
  have radius (t : ℝ) : ∃ z : F, ν z = Real.exp t := by
    have c : Real.exp t ∈ closure (Set.range (norm : ℂ_[p] → ℝ)) :=
      mem_closure_iff_frequently.mpr
        ((Curves.DiskEstimates.frequently_norm ℂ_[p] (Real.exp_pos t)).mono fun _ ht => ht.2.2)
    obtain ⟨a,ha,la⟩ := mem_closure_iff_seq_limit.mp c
    choose x e using ha
    have l : Tendsto (fun j => ‖x (n j)‖) u (𝓝 (Real.exp t)) := by
      simp only [e]
      exact la.comp hn
    obtain ⟨b,h⟩ := (d.domain (x := fun j => x (n j))).mpr l.isBoundedUnder_le
    exact ⟨_,tendsto_nhds_unique (m.norm h) l⟩
  choose f hf using radius
  have hf' := (mk_range_le (f:=f)).trans_eq mk_real
  obtain ⟨χ,h⟩ := embed_small ι (s ∪ Set.range f)
    ((mk_union_le ..).trans (add_le_of_le aleph0_lt_continuum.le hs hf'))
  let : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue ℂ := {
    ν := ν.comp χ.injective
    ultrametric := by
      intro a b
      change ν (χ (a+b)) ≤ _
      rw [map_add]
      exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ultrametric .. }
  have r (t : ℝ) : ∃ z : ℂ, ν z = Real.exp t := by
    obtain ⟨z,hz⟩ := h (Or.inl (Or.inr (Set.mem_range_self t)))
    exact ⟨z,(congr_arg ν hz).trans (hf t)⟩
  exact ⟨⟨r⟩, χ, (Set.union_subset_union Set.subset_union_left Set.Subset.rfl).trans h,
    fun _ => rfl⟩

private lemma rain : SamplingBound := by
  constructor
  intro p hp J _ u hu
  have : UL.Free u := by
    obtain ⟨n,hn⟩ := Countable.exists_injective_nat J
    exact ⟨n, Nat.cofinite_eq_atTop ▸ hn.tendsto_cofinite.mono_left hu⟩
  obtain ⟨F,_,_,m,ι,_,d,h⟩ := worlds p u
  obtain ⟨_,χ,s,r⟩ := embed_norm m ι d Set.univ ((mk_set_le _).trans (h ‹_›))
  let e := RingEquiv.ofBijective χ ⟨χ.injective,fun x => s (Or.inl trivial)⟩
  let m' : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltralimitPriceModel ℂ (fun _ => ℂ_[p]) u :=
    { R := fun a => m.R (e a)
      total := fun a => m.total _
      zero := by rw [map_zero]; exact m.zero
      one := by rw [map_one]; exact m.one
      neg := by intros a x h; rw [map_neg]; exact m.neg h
      add := by intros a b x y h g; rw [map_add]; exact m.add h g
      mul := by intros a b x y h g; rw [map_mul]; exact m.mul h g
      norm := by intros a x h; rw [← r]; exact m.norm h }
  have of_bounded (x) (h : ∃ r, ∀ᶠ j in u, ‖x j‖ ≤ r) : ∃ a, m'.R a x := by
    obtain ⟨a,ha⟩ := d.domain.mpr h
    obtain ⟨b,rfl⟩ := e.surjective a
    exact ⟨b,ha⟩
  exact ⟨_,⟨{ toUltralimitPriceModel := m'
              ι := e.symm.toRingHom.comp ι
              const := by
                intro z
                change m.R (e (e.symm (ι z))) _
                rw [e.apply_symm_apply]
                exact d.const z
              of_bounded := of_bounded _
              complete := completed u m' of_bounded }⟩⟩

private lemma constant (hu : ¬UL.Free u) (x : J → ℂ_[p]) :
    ∃ a, ∀ᶠ j in u, x j = a := by
  obtain ⟨e⟩ : Nonempty (ℂ_[p] ≃ Set ℕ) :=
    Cardinal.eq.mp (by rw [Deep.Leading.cp_card p, mk_set, mk_nat]; rfl)
  let s : Set ℕ := {n | ∀ᶠ j in u, n ∈ e (x j)}
  have bit (n : ℕ) : ∀ᶠ j in u, n ∈ e (x j) ↔ n ∈ s := by
    by_cases h : n ∈ s
    · simp only [h, iff_true]; exact h
    · simp only [h, iff_false]
      exact Ultrafilter.compl_mem_iff_notMem.mpr h
  refine ⟨e.symm s, ?_⟩
  by_contra bad
  have : ∀ᶠ j in u, x j ≠ e.symm s := Ultrafilter.compl_mem_iff_notMem.mpr bad
  have chooseN (j) (h : x j ≠ e.symm s) : ∃ i, ¬(i ∈ e (x j) ↔ i ∈ s) :=
    not_forall.mp fun H => h (e.eq_symm_apply.mpr (Set.ext H))
  choose! n d using chooseN
  have d := this.mono d
  apply hu
  refine ⟨n,tendsto_atTop.2 fun i => ?_⟩
  filter_upwards [d,(eventually_all_finset (Finset.range i)).mpr fun k _ => bit k] with j d h
  exact not_lt.mp fun lt => d (h _ (Finset.mem_range.mpr lt))

private lemma raft [IsAlgClosed F]
    (m : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltralimitPriceModel F (fun _ => ℂ_[p]) u) (ι : ℂ_[p] →+* F)
    (d : BoundedUltralimit m ι) (s : Set F) (hs : #s ≤ 𝔠) : RealizableSubset ι s := by
  by_cases free : UL.Free u
  · obtain ⟨_,χ,h,r⟩ := embed_norm m ι d s hs
    let K := DenseValueField.full.K
    have i : s ∪ Set.range ι ⊆ Set.range (χ.comp K.subtype) := by
      intro x hx
      obtain ⟨z,rfl⟩ := h hx
      exact ⟨⟨z,trivial⟩,rfl⟩
    exact ⟨_,DenseValueField.full,_, Set.subset_union_left.trans i,
      Set.subset_union_right.trans i, fun _ => r _,
      fun P => ⟨OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.restrict χ r P, fun _ _ => rfl⟩⟩
  · have hi : Function.Surjective ι := by
      intro a
      obtain ⟨x,h⟩ := m.total a
      obtain ⟨z,hz⟩ := constant free x
      exact ⟨z,(d.eq_iff (d.const z) h).mpr (tendsto_const_nhds.congr'
        (hz.mono fun _ hj => by simp only [hj,sub_self,norm_zero]))⟩
    obtain ⟨_,⟨D⟩⟩ := @SamplingBound.deluge rain p _ ℕ _ _ (Ultrafilter.of_le cofinite)
    let L := D.lift
    let e : L.box.K ≃+* ℂ_[p] := L.ι.rangeRestrictFieldEquiv.symm
    let j := ι.comp e.toRingHom
    have hj : Function.Surjective j := hi.comp e.surjective
    have k (x) : L.ι (e x) = x.val :=
      RingHom.rangeRestrictFieldEquiv_apply_symm_apply L.ι x
    have n := d.value
    refine ⟨_, L.box, j, fun _ _ => hj _, fun _ _ => hj _, ?_, ?_⟩
    · intro x
      exact (n _).trans ((L.norm _).symm.trans (congr_arg ν (k x)))
    · intro t P
      let P' := OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.restrict ι n P
      refine ⟨L.up P', ?_⟩
      intro X _ _ A x
      have : L.ι ∘ (e ∘ x) = Subtype.val ∘ x := funext fun _ => k _
      exact this ▸ L.eq P' A (e ∘ x)

private lemma flood (p : ℕ) [Fact p.Prime] (u : Ultrafilter J) :
    LocalExtensionProperty p u := by
  obtain ⟨F,_,_,m,ι,_,d,h⟩ := worlds p u
  refine ⟨_,_,_,m,ι,d,raft m ι d, ?_,
    fun c => raft m ι d _ ((mk_set_le _).trans (h c))⟩
  intro I hI s hs
  refine raft m ι d _ ((mk_iUnion_le _).trans
    (mul_le_of_le aleph0_lt_continuum.le hI (ciSup_le' ?_)))
  intro i
  obtain ⟨_,b,j,l,-⟩ := hs i
  exact (mk_le_mk_of_subset l).trans (mk_range_le.trans
    ((mk_subtype_le _).trans_eq mk_complex))

public theorem delugeClaim : LocalUltralimitTheory :=
  ⟨rain, fun D => inund _ _ D.const (fun _ => D.of_bounded),
    fun p _ _ u => flood p u⟩

public theorem SamplingBound.of_prerequisites : SamplingBound := rain

end OAI.NumberTheory.Transcendence.PeriodBounds
