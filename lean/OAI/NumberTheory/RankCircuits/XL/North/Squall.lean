module
public import OAI.NumberTheory.RankCircuits.XL.North.Tide
public import Mathlib.GroupTheory.PGroup

/-! # Periods in the wild and in a tame lift -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

section krull
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]

lemma gal_small_normal {S : Set Gal(L/K)} (h : S ∈ 𝓝 1) :
    ∃ H : OpenNormalSubgroup Gal(L/K), (H : Set Gal(L/K)) ⊆ S := by
  obtain ⟨E,hf,hn,he⟩ := (krullTopology_mem_nhds_one_iff_of_normal _ _ _).mp h
  have : IsGalois K E := ⟨⟩
  exact ⟨⟨⟨E.fixingSubgroup,E.fixingSubgroup_isOpen⟩,inferInstanceAs E.fixingSubgroup.Normal⟩,he⟩

lemma gal_one_test [IsAlgClosed L] {S : Set Gal(L/K)} (h : S ∈ 𝓝 1) :
    ∃ x : L, ∀ g : Gal(L/K), g x = x → g ∈ S := by
  obtain ⟨E,hf,hn,he⟩ := (krullTopology_mem_nhds_one_iff_of_normal _ _ _).mp h
  obtain ⟨x,hx⟩ := Field.exists_primitive_element K E
  refine ⟨x, fun g hg => he ((E.mem_fixingSubgroup_iff g).mpr fun y hy => ?_)⟩
  have e := (Field.primitive_element_iff_algHom_eq_of_eval K L (fun _ => IsAlgClosed.splits _)
    x (g.toAlgHom.comp E.val)).mp hx E.val hg
  exact DFunLike.congr_fun e ⟨y,hy⟩

omit [IsGalois K L] in
lemma gal_pow_all {g : Gal(L/K)} {x : L} (h : g x = x) (n : ℕ) : (g^n) x = x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',AlgEquiv.mul_apply, ih,h]

end krull

variable {p} {g : GLoc p} {x : QL p}

lemma wild_fix (hg : g ∈ wild p) {n : ℕ} (hn : ¬(p : ℕ) ∣ n) (hx : (g^n) x = x) : g x = x := by
  by_contra h
  let y := g x - x
  have het : ∑ i ∈ Finset.range n, (g^i) y = 0 := by
    simp only [y, map_sub, ← AlgEquiv.mul_apply, ← pow_succ]
    rw [Finset.sum_range_sub (fun i => (g^i) x),hx,pow_zero,AlgEquiv.one_apply,sub_self]
  obtain ⟨i,_,hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (Finset.nonempty_range_iff.mpr (level_ne_zero hn)) (fun i => (g^i) y - y)
  rw [Finset.sum_sub_distrib, het, zero_sub, norm_neg, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, norm_mul, norm_nat_unit p hn, one_mul] at hi
  exact hi.not_gt ((mem_wild_iff p).mp ((wild p).pow_mem hg i) y (sub_ne_zero.mpr h))

lemma wild_period (hg : g ∈ wild p) (x : QL p) : ∃ k : ℕ, (g ^ (p : ℕ)^k) x = x := by
  obtain ⟨d,hd,e⟩ := gal_period _ g x
  obtain ⟨k,n,hn,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' p p.2.ne_one
  rw [pow_mul] at e
  exact ⟨k,wild_fix ((wild p).pow_mem hg _) hn e⟩

lemma wild_tendsto (hg : g ∈ wild p) : Tendsto (fun k : ℕ => g ^ (p : ℕ)^k) atTop (𝓝 1) := by
  intro S hS
  obtain ⟨x,hx⟩ := gal_one_test hS
  obtain ⟨k,hk⟩ := wild_period hg x
  change ∀ᶠ m : ℕ in atTop, g ^ (p : ℕ)^m ∈ S
  filter_upwards [eventually_ge_atTop k] with m hm
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact hx _ (by rw [pow_add,pow_mul]; exact gal_pow_all hk _)

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

lemma wild_image_period (ρ : GLoc p →* G) (hc : Continuous ρ) (hg : g ∈ wild p) :
    ∃ k : ℕ, (ρ g) ^ (p : ℕ)^k = 1 := by
  obtain ⟨k,hk⟩ := ((hc.continuousAt.tendsto.comp (wild_tendsto hg)).eventually
    (show ∀ᶠ x in 𝓝 (ρ 1), x = ρ 1 by simp [nhds_discrete])).exists
  exact ⟨k, by simpa using hk⟩

lemma wild_image_pro_p (ρ : GLoc p →* G) (hc : Continuous ρ) :
    IsPGroup p ((wild p).map ρ) := by
  rintro ⟨_,g,hg,rfl⟩
  obtain ⟨k,hk⟩ := wild_image_period ρ hc hg
  exact ⟨k, Subtype.ext hk⟩

@[expose] def Gentle (t : GLoc p) : Prop :=
  ∀ x : QL p, ∃ n : ℕ, ¬(p : ℕ) ∣ n ∧ (t ^ n) x = x

lemma Gentle.hit (hg : Gentle g) {S : Set (GLoc p)} (hS : S ∈ 𝓝 1) :
    ∃ n : ℕ, ¬(p : ℕ) ∣ n ∧ g ^ n ∈ S := by
  obtain ⟨x,hx⟩ := gal_one_test hS
  obtain ⟨n,hn,e⟩ := hg x
  exact ⟨n,hn,hx _ e⟩

lemma Gentle.image (hg : Gentle g) (ρ : GLoc p →* G) (hc : Continuous ρ) :
    ∃ n : ℕ, ¬(p : ℕ) ∣ n ∧ ρ g ^ n = 1 := by
  obtain ⟨n,hn,e⟩ := hg.hit (S := {h | ρ h = 1}) (hc.continuousAt.preimage_mem_nhds (show {1} ∈ 𝓝 (ρ 1) by simp))
  exact ⟨n,hn, by rw [← map_pow]; exact e⟩

lemma gentle_of_divisible (h : ∀ k : ℕ, ∃ t : GLoc p, t ^ (p : ℕ)^k = g) : Gentle g := by
  intro x
  obtain ⟨H,hH⟩ := gal_small_normal (S := {a : GLoc p | a x = x}) (eventually_eval _ 1 x)
  let Q := GLoc p ⧸ H.toSubgroup
  obtain ⟨k,n,hn,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := Q)).ne' p p.2.ne_one
  obtain ⟨t,rfl⟩ := h k
  refine ⟨n,hn,hH ((QuotientGroup.eq_one_iff (N := H.toSubgroup) _).mp ?_)⟩
  change QuotientGroup.mk' H.toSubgroup _ = 1
  rw [← pow_mul, ← e, map_pow, pow_card_eq_one']

lemma gentle_tide (p : Nat.Primes) :
    ∃ t ∈ inertia p, Gentle t ∧ ∀ n, ¬(p : ℕ) ∣ n → tame p n t = 1 := by
  let R (k : ℕ) := Set.range fun g : GLoc p => g ^ (p : ℕ)^k
  let T (k) := {g : inertia p | g.val ∈ R k ∧ ∀ n, ¬(p : ℕ) ∣ n → tame p n g = 1}
  have hr (k) : IsClosed (R k) := (isCompact_range (continuous_pow _)).isClosed
  have hc (k) : IsClosed (T k) := by
    unfold T; rw [Set.ofPred_and]
    refine ((hr k).preimage continuous_subtype_val).inter ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_eq
      (locally_tame p n).continuous continuous_const

  have hne (k) : (T k).Nonempty := by
    have h (n : ℕ) (hn : ¬(p : ℕ) ∣ n) :
        ∃ g ∈ inertia p, g ∈ R k ∧ tame p n g = 1 := by
      let u : (ZMod n)ˣ := ZMod.unitOfCoprime ((p : ℕ)^k)
        ((p.2.coprime_iff_not_dvd.mpr hn).pow_left k)
      obtain ⟨g,hg,he⟩ := tame_onto hn (u⁻¹ : (ZMod n)ˣ)
      refine ⟨g^((p : ℕ)^k), (inertia p).pow_mem hg _, ⟨g,rfl⟩, ?_⟩
      rw [tame_pow hg, he]
      exact u.mul_inv
    obtain ⟨g,hg,hg'⟩ := joint_tame (hr k) (fun _ => 1) (fun _ _ _ _ => map_one _) h
    exact ⟨⟨g,hg⟩,hg'⟩
  have hm (i) : T (i+1) ⊆ T i := by
    rintro t ⟨⟨g,hg⟩,h⟩
    exact ⟨⟨g ^ (p : ℕ), by dsimp only; rw [← pow_mul, ← pow_succ']; exact hg⟩, h⟩
  obtain ⟨t,ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T hm hne (hc 0).isCompact hc
  rw [Set.mem_iInter] at ht
  exact ⟨t,t.2,gentle_of_divisible (fun k => (ht k).1), (ht 0).2⟩
