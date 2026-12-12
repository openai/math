module

public import Mathlib.Topology.Instances.ZMod
public import OAI.NumberTheory.Transcendence.Modularity.Def.SelmerRay
public import OAI.NumberTheory.Transcendence.Arith.CFT.Link
import OAI.NumberTheory.Transcendence.Arith.Place.BaseField
import OAI.NumberTheory.Transcendence.Arith.Cyclo.Rat
import OAI.NumberTheory.Transcendence.Arith.Adele.Norm
import Mathlib.Algebra.Module.ZMod

/-!
# Counting global characters

The idèle quotient studied in `Ray` counts mod p characters subject to the
prescribed local conditions, by reciprocity + existence.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def.Selmer

open Arith Local NumberField CFT

variable (p : Nat.Primes) (S Q : Finset Nat.Primes)
  (E : IntermediateField ℚ ℂ)

structure CharGoal (z : GK E → ZMod p) : Prop where
  continuous : Continuous z
  add (g h) : z (g * h) = z g + z h
  split (q) : q ∈ S → ∀ ι : qbar →+* Qpbar q, ∀ g ∈ decompAt E ι, z g = 0
  unram (q) : q ∉ Q → ∀ ι : qbar →+* Qpbar q, ∀ g ∈ inertiaAt E ι, z g = 0

def Ch : Submodule (ZMod p) (GK E → ZMod p) where
  carrier := Set.ofPred (CharGoal p S Q E)
  zero_mem' := ⟨continuous_const, by simp, by simp, by simp⟩
  add_mem' ha hb := ⟨ha.continuous.add hb.continuous,
    fun g h => by simp [ha.add, hb.add, add_add_add_comm],
    fun q h ι g hg => by rw [Pi.add_apply, ha.split q h ι g hg, hb.split q h ι g hg, add_zero],
    fun q h ι g hg => by rw [Pi.add_apply, ha.unram q h ι g hg, hb.unram q h ι g hg, add_zero]⟩
  smul_mem' x _ h := ⟨h.continuous.const_smul x,
    fun _ _ => by simp [h.add, mul_add],
    fun q hq ι g hg => by rw [Pi.smul_apply, h.split q hq ι g hg, smul_zero],
    fun q hq ι g hg => by rw [Pi.smul_apply, h.unram q hq ι g hg, smul_zero]⟩

variable {p S Q E}

lemma mem_Ch {z} : z ∈ Ch p S Q E ↔ CharGoal p S Q E z := Iff.rfl

open Multiplicative

def chHom (z : Ch p S Q E) : GK E →ₜ* Multiplicative (ZMod p) where
  toFun g := ofAdd (z.val g)
  map_one' := congrArg ofAdd (by simpa using ((mem_Ch.mp z.prop).add 1 1).symm)
  map_mul' g h := congrArg ofAdd ((mem_Ch.mp z.prop).add g h)
  continuous_toFun := (mem_Ch.mp z.prop).continuous

variable [NumberField E]

namespace Window

variable (W : Window p E)

lemma ch_iff [Reciprocity] {F : GK E →ₜ* Multiplicative (ZMod p)}
    {f} (h : Compatible F f) :
    (fun g => (F g).toAdd) ∈ Ch p W.S W.Q E ↔ W.ray ≤ f.ker := by
  rw [mem_Ch]
  constructor
  · intro hF
    refine sup_le (inf_le_left.trans (Idele.box_le
      (isClosed_eq f.continuous continuous_const) ?_)) (by rintro _ ⟨_, rfl⟩; exact h.diag _)
    intro v
    have hp : power p _ ≤ f.ker.comap (Idele.single v) := by
      rintro _ ⟨x, rfl⟩
      change f (Idele.single v (x ^ p.val)) = 1
      rw [map_pow, map_pow]
      exact ZModModule.char_nsmul_eq_zero (n := p.val) (f (Idele.single v x)).toAdd
    cases v with
    | inf v =>
      refine fun x _ => hp ((Place.Infinity.exists_pow_iff p.prop.ne_zero x).mpr (fun he => ?_))
      have := W.imaginary (p.prop.even_iff.mp he)
      exact Place.Infinity.sign_complex (IsTotallyComplex.isComplex _) x
    | fin v =>
      rw [boundary]
      split; exact hp
      next hv =>
        split
        · next hs =>
          have hk : (decompGroup v).map (F : GK E →* Multiplicative (ZMod p)) ≤ ⊥ :=
            by rintro _ ⟨g, hg, rfl⟩; exact hF.split _ hs (pointAt v) g hg
          rw [h.decompGroup_map] at hk
          exact fun x _ => hk (Subgroup.le_topologicalClosure _ ⟨x, rfl⟩)
        · have hk : (inertiaGroup v).map (F : GK E →* Multiplicative (ZMod p)) ≤ ⊥ :=
            by rintro _ ⟨g, hg, rfl⟩; exact hF.unram _ hv (pointAt v) g hg
          rw [h.inertiaGroup_map] at hk
          exact sup_le hp (fun x hx => hk ⟨x, hx, rfl⟩)
  · intro hf
    refine ⟨F.continuous, fun _ _ => congrArg toAdd (map_mul F _ _), ?_, ?_⟩
    · intro q hq ι
      have hk : (decompAt E ι).map (F : GK E →* Multiplicative (ZMod p)) ≤ ⊥ := by
        rw [h.decompAt_map]
        refine Subgroup.topologicalClosure_minimal _ ?_ isClosed_singleton
        rintro _ ⟨x, rfl⟩
        exact hf (W.ray_single_S _ ((Subtype.ext (pPlace E ι).prop :
          (finPlace E ι).resPrime = q).symm ▸ hq) _)
      exact fun _ hg => hk ⟨_, hg, rfl⟩
    · intro q hq ι
      have hk : (inertiaAt E ι).map (F : GK E →* Multiplicative (ZMod p)) ≤ ⊥ := by
        rw [h.inertiaAt_map]
        rintro _ ⟨x, hx, rfl⟩
        exact hf (W.ray_single_unit _ ((Subtype.ext (pPlace E ι).prop :
          (finPlace E ι).resPrime = q).symm ▸ hq) _ hx)
      exact fun _ hg => hk ⟨_, hg, rfl⟩

lemma dual_count {A : Type*} [CommGroup A] [Finite A] (hp : ∀ a : A, a^p.val = 1) :
    Nat.card (A →* Multiplicative (ZMod p)) = Nat.card A ∧
    ∀ a : A, a ≠ 1 → ∃ f : A →* Multiplicative (ZMod p), f a ≠ 1 := by
  classical
  suffices [Module (ZMod p) (Additive A)] → _ from
    @this (AddCommGroup.zmodModule fun a => hp a)
  intro m
  let e : (A →* Multiplicative (ZMod p)) ≃ Module.Dual (ZMod p) (Additive A) :=
    MonoidHom.toAdditiveLeft.trans (AddMonoidHom.toZModLinearMapEquiv _).toEquiv
  constructor
  · exact Nat.card_congr (e.trans ((Module.Free.chooseBasis (ZMod p) (Additive A)).toDualEquiv.symm.toEquiv.trans
      Additive.toMul))
  · intro a ha
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero (ZMod p) (show Additive.ofMul a ≠ 0 from ha)
    exact ⟨e.symm φ, hφ⟩

abbrev Dual := (Idele E ⧸ W.ray) →* Multiplicative (ZMod p)

lemma card_dual :
    Nat.card W.Dual = W.ray.index ∧
    ∀ a : Idele E ⧸ W.ray, a ≠ 1 → ∃ f : W.Dual, f a ≠ 1 := by
  have : W.ray.FiniteIndex := ⟨W.ray_index_ne⟩
  refine dual_count (p := p) (A := Idele E ⧸ W.ray) fun a => ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ a
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (W.pow_ray x)

def lift (f : W.Dual) : Idele E →ₜ* Multiplicative (ZMod p) :=
  ⟨f.comp (QuotientGroup.mk' _), by
    have := QuotientGroup.discreteTopology W.ray_open
    exact (continuous_of_discreteTopology (f := f)).comp QuotientGroup.continuous_mk⟩

variable [Reciprocity] [Existence]

lemma lift_compatible (f : W.Dual) :
    ∃ z : Ch p W.S W.Q E, Compatible (chHom z) (W.lift f) := by
  have hk : W.ray ≤ (W.lift f).ker := by
    intro x hx
    change f (QuotientGroup.mk x) = 1
    rw [(QuotientGroup.eq_one_iff _).mpr hx, map_one]
  obtain ⟨F, hF⟩ := exists_compatible_left (W.lift f)
    (fun x => hk (Subgroup.mem_sup_right ⟨x, rfl⟩))
  exact ⟨⟨_, (W.ch_iff hF).mpr hk⟩, hF⟩

lemma card_ch : Nat.card (Ch p W.S W.Q E) = W.ray.index := by
  choose z hz using W.lift_compatible
  refine (Nat.card_congr (Equiv.ofBijective z ⟨?_, ?_⟩).symm).trans W.card_dual.1
  · intro f g e
    have he := (hz f).unique_right (e.symm ▸ hz g)
    ext x
    exact DFunLike.congr_fun he x
  · intro y
    obtain ⟨f, hf⟩ := exists_compatible_right (chHom y)
    let g := QuotientGroup.lift _ f.toMonoidHom ((W.ch_iff hf).mp y.prop)
    exact ⟨g, Subtype.ext (funext (fun x =>
      congrArg toAdd (DFunLike.congr_fun ((hz g).unique_left hf) x)))⟩

lemma finite_ch : Finite (Ch p W.S W.Q E) :=
  (Nat.card_pos_iff.mp (by rw [W.card_ch]; exact Nat.pos_of_ne_zero W.ray_index_ne)).2

lemma visible {x : Idele E} (hx : x ∉ W.ray) :
    ∃ z : Ch p W.S W.Q E, ∃ f, Compatible (chHom z) f ∧ f x ≠ 1 := by
  obtain ⟨g, hg⟩ := W.card_dual.2 ↑x ((QuotientGroup.eq_one_iff _).not.mpr hx)
  obtain ⟨z, hz⟩ := W.lift_compatible g
  exact ⟨z, _, hz, hg⟩

end Window

open Idele

lemma rat_window_data (e : E ≃+* ℚ) :
    Clears E ∅ ∧ ∀ q : Nat.Primes, Nat.card (PPlace E q) = 1 := by
  let i : E →+* ℚ := e
  let j : ℚ →+* E := e.symm
  have hj : j.comp i = .id E := RingHom.ext fun _ => e.symm_apply_apply _
  constructor
  · refine top_unique (fun x _ => ?_)
    obtain ⟨y, hy, z, he⟩ := clears_rat_empty.factor (map i x)
    rw [← show (map j) (map i x) = x from by
      rw [← MonoidHom.comp_apply, ← map_comp, hj, map_id]; rfl, he, map_mul, map_diag]
    exact Subgroup.mem_sup.mpr ⟨_, (map_mem_restricted ..).mpr hy, _, ⟨_, rfl⟩, rfl⟩
  · intro q
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun v w => ?_⟩, inferInstance⟩
    rw [← PPlace.comap_id v, ← PPlace.comap_id w, ← hj, PPlace.comap_comp, PPlace.comap_comp]
    exact congrArg _ (Subsingleton.elim ..)

lemma card_ch_bot [Reciprocity] [Existence] (hp : p.val ≠ 2)
    (hs : ∀ q ∈ Q, Split p q) :
    Finite (Ch p ∅ Q ⊥) ∧ Nat.card (Ch p ∅ Q ⊥) ≤ p.val ^ Q.card := by
  obtain ⟨hc, hn⟩ := rat_window_data (IntermediateField.botEquiv ℚ ℂ).toRingEquiv
  let W : Window p (⊥ : IntermediateField ℚ ℂ) :=
    ⟨∅, Q, ∅, le_rfl, by simp, hs, by simpa, fun he => (hp he).elim⟩
  refine ⟨W.finite_ch, ?_⟩
  rw [show Nat.card (Ch p ∅ Q ⊥) = _ from W.card_ch]
  apply Nat.le_of_dvd (pow_pos p.prop.pos _)
  have e : W.constraint.index * W.ray.index = p.val ^ Q.card := by
    rw [W.count]
    simp [nP, W, hn, -Nat.card_eq_fintype_card]
  rw [← e]
  exact dvd_mul_left _ _


end OAI.NumberTheory.Transcendence.Modularity.Def.Selmer
