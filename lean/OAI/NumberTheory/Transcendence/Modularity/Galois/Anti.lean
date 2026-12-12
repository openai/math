module

public import OAI.NumberTheory.Transcendence.Modularity.Galois.Art
public import OAI.NumberTheory.Transcendence.Arith.CFT.Spec
import OAI.NumberTheory.Transcendence.Arith.CFT.LocalLink
import OAI.NumberTheory.Transcendence.Arith.CFT.Globalize
import OAI.NumberTheory.Transcendence.Arith.CFT.Compactness
import OAI.NumberTheory.Transcendence.Arith.Place.Log
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-! # A rank-one density statement for the quadratic local group

Let H have index two in the local Galois group. We bound the image
in abelian quotients of H of
`J := H ∩ inertia ∩ ker(cyc)` by one generator up to torsion.
Any finite character extends to a number field, keeping the local
field unchanged (`CFT.globalize`). Now on J it factors through
norm-one local units by the explicit cyclotomic component of global
reciprocity. The rank bound follows by the p-adic logarithm; we pass
to a simultaneous generator by compactness.

If a fixed power kills squares (in our quotient) of all elements
outside H, this also controls powers of all y ∈ H, since for s ∉ H
the commutator of y and s lies in J.
-/

public section

namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local Arith.CFT

namespace Anti
open PadicComplex PadicComplex.LogTheory

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]

private def Small (H : Subgroup (GQp p)) (m : ℕ) : Prop :=
  ∀ x : IntermediateField.fixedField H, ‖x‖ = 1 → ‖x ^ m - 1‖ < expRadius p

private def SmallAt (v : PPlace K p) (m : ℕ) : Prop :=
  ∀ x ∈ v.place.subgroup, ‖(x ^ m).val - 1‖ < expRadius p

private lemma small_iff (ι : qbar →+* Qpbar p) (m : ℕ) :
    Small (localGal K ι) m ↔ SmallAt (pPlace K ι) m := by
  unfold Small
  rw [fixedField_localGal, (completionEquiv K ι).surjective.forall]
  simp only [← map_pow, ← map_one (completionEquiv K ι), ← map_sub, norm_completionEquiv]
  unfold SmallAt
  refine ⟨fun h x hx => h _ ((Place.mem_subgroup_fin ..).mp hx), fun h x hx => ?_⟩
  have hne : x ≠ 0 := norm_ne_zero_iff.mp (hx ▸ one_ne_zero)
  exact h (Units.mk0 x hne) ((Place.mem_subgroup_fin ..).mpr hx)

private lemma exists_smallAt (v : PPlace K p) : ∃ m : ℕ, 0 < m ∧ SmallAt v m := by
  have : CompactSpace v.place.subgroup := isCompact_iff_compactSpace.mp
    (v.place.isCompact_subgroup (by simp [PPlace.place]))
  have : TotallyDisconnectedSpace v.place.Completionˣ :=
    ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn (fun _ _ => Units.ext)
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  have ho : IsOpen {x : v.place.subgroup | ‖x.val.val - 1‖ < expRadius p} :=
    isOpen_lt ((Units.continuous_val.comp continuous_subtype_val).sub
      continuous_const).norm continuous_const
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho
    (by simpa using expRadius_pos p)
  exact ⟨N.toSubgroup.index, Nat.card_pos, fun x hx =>
    hN (N.toSubgroup.pow_index_mem ⟨x, hx⟩)⟩

private lemma exists_small (ι : qbar →+* Qpbar p)
    (H : Subgroup (GQp p)) (hH : IsOpen (H : Set (GQp p))) :
    ∃ m : ℕ, 0 < m ∧ Small H m := by
  obtain ⟨K, hK, e, _⟩ := globalize ι hH (1 : H →* Unit) (by simp)
  obtain ⟨m, hm, hs⟩ := exists_smallAt (pPlace K ι)
  exact ⟨m, hm, e.symm ▸ (small_iff ι m).mpr hs⟩

private lemma proportional (v : PPlace K p) (hd : v.val.deg = 2)
    (a b : v.place.Completion)
    (ha : Algebra.trace ℚ_[p] _ a = 0)
    (hb : Algebra.trace ℚ_[p] _ b = 0)
    (hle : ‖a‖ ≤ ‖b‖) :
    ∃ t : ℤ_[p], (t : ℚ_[p]) • b = a := by
  rcases eq_or_ne b 0 with rfl | h
  · exact ⟨0, by simpa using (show (0 : v.place.Completion) = a from
      (by simpa using hle : a = 0).symm)⟩
  let V := (Algebra.trace ℚ_[p] v.place.Completion).ker
  have hd1 : Module.finrank ℚ_[p] V = 1 := by
    have hr := (Algebra.trace ℚ_[p] v.place.Completion).finrank_range_add_finrank_ker
    rw [v.finrank, hd, LinearMap.range_eq_top.mpr (Algebra.trace_surjective _ _)] at hr
    have h' : 1 + Module.finrank ℚ_[p] V = 2 := by simpa [V] using hr
    omega
  let b' : V := ⟨b, hb⟩
  have hs := (finrank_eq_one_iff_of_nonzero b'
    (fun e => h (congrArg Subtype.val e))).mp hd1
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
    (show (⟨a, ha⟩ : V) ∈ ℚ_[p] ∙ b' by rw [hs]; trivial)
  have e : t • b = a := congrArg Subtype.val ht
  refine ⟨⟨t, ?_⟩, e⟩
  rwa [← mul_le_mul_iff_left₀ (norm_pos_iff.mpr h), one_mul, ← norm_smul, e]

private lemma powers
    {A : Type*} [CommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    (v : PPlace K p) (hd : v.val.deg = 2) (m : ℕ) (hs : SmallAt v m)
    (f : v.place.Completionˣ →* A) (hf : Continuous f) :
    ∃ y ∈ v.place.subgroup, ∀ x ∈ v.place.subgroup, Algebra.norm ℚ_[p] x.val = 1 →
      ∃ n : ℕ, f x ^ m = f y ^ n := by
  let U := (v.place.subgroup : Set v.place.Completionˣ)
  have hU : IsCompact U := v.place.isCompact_subgroup (by simp [PPlace.place])
  let l (x : v.place.Completionˣ) := v.log x
  have hl : Continuous l := v.continuous_log_units
  let T := {x | Algebra.trace ℚ_[p] _ (l x) = 0}
  have hT : IsClosed T := isClosed_eq
    ((Algebra.trace ℚ_[p] v.place.Completion).continuous_of_finiteDimensional.comp hl) continuous_const
  have h1 : (U ∩ T).Nonempty := ⟨1, v.place.subgroup.one_mem, by simp [T, l, v.isLog.one]⟩
  obtain ⟨y, ⟨hy, ty⟩, max⟩ := (hU.inter_right hT).exists_isMaxOn h1 hl.norm.continuousOn
  refine ⟨y, hy, fun x hx hn => ?_⟩
  have tx : x ∈ T := by simp [T, l, ← v.log_norm, hn, (Padic.isLog p).one]
  obtain ⟨t, ht⟩ := proportional v hd (l x) (l y) tx ty (max ⟨hx, tx⟩)
  let P := {z | ∃ n : ℕ, f z = f y ^ n}
  have hP : IsClosed P := (isClosed_discrete {a | ∃ n : ℕ, a = f y ^ n}).preimage hf
  have he : (t : ℚ_[p]) • l y ∈ l '' (U ∩ P) := by
    refine PadicInt.denseRange_natCast.induction_on t
      ((((hU.inter_right hP).image hl).isClosed).preimage
        (continuous_subtype_val.smul continuous_const)) ?_
    intro n
    exact ⟨y ^ n, ⟨v.place.subgroup.pow_mem hy _, n, map_pow ..⟩, by
      simp [l, v.isLog.pow, Algebra.smul_def]⟩
  rw [ht] at he
  obtain ⟨z, ⟨hz, n, hn⟩, he⟩ := he
  have hp : z ^ m = x ^ m := by
    rw [← v.exp_log _ (hs _ hz), ← v.exp_log _ (hs _ hx)]
    simp [v.isLog.pow, show v.log z = v.log x from he]
  exact ⟨n*m, by rw [pow_mul, ← hn, ← map_pow, ← map_pow, hp]⟩

private lemma local_gen [Reciprocity]
    (ι : qbar →+* Qpbar p)
    {H : Subgroup (GQp p)} (hH : IsOpen (H : Set (GQp p)))
    (hd : H.index = 2) (m : ℕ) (hs : Small H m)
    {A : Type*} [CommGroup A] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    (χ : H →* A) (hχ : Continuous χ) :
    ∃ h : H, ∀ g : H, (g : GQp p) ∈ inertia p → cyc p g = 1 →
      ∃ n : ℕ, χ g ^ m = χ h ^ n := by
  obtain ⟨L, hL, rfl, F, hF⟩ := globalize ι hH χ
    (by rw [MonoidHom.coe_ker]; exact (isOpen_discrete _).preimage hχ)
  change ∀ g, F (resK L ι g) = χ g at hF
  rw [index_localGal, finrank_localField] at hd
  obtain ⟨f, hf⟩ := exists_compatible_right F
  let v := pPlace L ι
  obtain ⟨y, hy, hy'⟩ := powers v hd m ((small_iff ι m).mp hs)
    (f.toMonoidHom.comp (Idele.single _)) (f.continuous.comp (Idele.continuous_single _))
  obtain ⟨-, ⟨h, -, rfl⟩, he⟩ := (hf.inertiaAt_map ι).ge ⟨y, hy, rfl⟩
  refine ⟨h, fun g hg hc => ?_⟩
  obtain ⟨x, hx, hl⟩ := exists_link_inertia ι g hg
  change F _ = f (Idele.single _ y) at he
  rw [← hF g, ← hF h, hf hl, he]
  apply hy' x hx
  have e := hl.norm_eq ι g
  rw [hc, Idele.mem_subgroup_ord.mpr hx, zpow_zero] at e
  simpa using e.symm

private lemma dense_power
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    {D : Subgroup G} (hab : commutator G ≤ D)
    {k : ℕ} (hk : 0 < k)
    (h : G)
    (hp : ∀ y : G, ∃ n : ZHat, y ^ k * ZHat.pow h n ∈ D) :
    Dense {y : G | ∃ n : ℕ, y ^ k * h ^ n ∈ D} := by
  have := Subgroup.Normal.of_commutator_le G hab
  have := Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hab
  let : CommGroup (G ⧸ D) := { mul_comm := mul_comm' }
  have : NeZero k := ⟨hk.ne'⟩
  intro y
  obtain ⟨n, hn⟩ := hp y
  let a := (ZHat.mod k n).val
  obtain ⟨s, hs⟩ := (ZHat.mod_eq k n a).mp (by simp [a])
  have hy : y * ZHat.pow h (s - s) = y := by simp
  rw [← hy]
  refine ZHat.denseRange_natCast.induction_on s (p := fun j =>
    y * ZHat.pow h (s - j) ∈ closure {y : G | ∃ n : ℕ, y ^ k * h ^ n ∈ D})
    (isClosed_closure.preimage (continuous_const.mul (ZHat.continuous_pow.comp
      (continuous_const.prodMk (continuous_const.sub continuous_id))))) ?_
  intro j
  refine subset_closure ⟨a + k*j, ?_⟩
  have e : (s - j) * k + (↑(a + k*j) : ZHat) = n := by
    rw [sub_eq_iff_eq_add.mp hs]
    push_cast
    ring
  have rel : ZHat.pow h (s - j) ^ k * h ^ (a + k*j) = ZHat.pow h n := by
    rw [← e, ZHat.pow_add, ZHat.pow_mul, ZHat.pow_natCast, ZHat.pow_natCast]
  have iff (g : G) : g ∈ D ↔ QuotientGroup.mk' D g = 1 :=
    (QuotientGroup.eq_one_iff _).symm
  rwa [iff, map_mul, map_pow, map_mul, mul_pow,
    ← map_pow, ← map_pow, ← map_mul, ← map_mul, mul_assoc, rel, ← iff]

end Anti

/-- In an abelian quotient of an index-two open subgroup H, suppose fixed powers
of all elements outside H vanish. Then one element and power relations suffice
to describe a dense set. The positive degree on the input y can be uniform. -/
lemma exists_anti_dense [Reciprocity] {p : ℕ} [Fact p.Prime]
    (H : Subgroup (GQp p)) (hH : IsOpen (H : Set (GQp p))) (hd : H.index = 2)
    (D : Subgroup H) (hD : IsClosed (D : Set H)) (hab : commutator H ≤ D)
    (l : ℕ) (hl : 0 < l)
    (ho : ∀ g ∉ H, g ^ (2*l) ∈ D.map H.subtype) :
    ∃ (h : H) (k : ℕ), 0 < k ∧ Dense {y : H | ∃ n : ℕ, y ^ k * h ^ n ∈ D} := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp (H.isClosed_of_isOpen hH).isCompact
  let ι : qbar →+* Qpbar p := Classical.ofNonempty
  obtain ⟨m, hm, hs⟩ := Anti.exists_small ι H hH
  let k := 2*l*m
  have hk : 0 < k := by unfold k; positivity
  let F (y : H) (x : H × (H → ZHat)) := y ^ k * ZHat.pow x.1 (x.2 y)
  suffices ∃ x, ∀ y, F y x ∈ D by
    obtain ⟨⟨h,n⟩, he⟩ := this
    exact ⟨h, k, hk, Anti.dense_power hab hk h (fun y => ⟨n y, he y⟩)⟩
  apply solve_mod_abelian hD hab F (fun y => continuous_const.mul
    (ZHat.continuous_pow.comp (continuous_fst.prodMk ((continuous_apply y).comp continuous_snd))))
  intro A _ _ _ _ χ hc hDχ
  obtain ⟨h, hh⟩ := Anti.local_gen ι hH hd m hs χ hc
  suffices ∀ y : H, ∃ n : ℕ, χ y ^ k * χ h ^ n = 1 by
    choose n hn using this
    exact ⟨(h, fun y => n y), fun y => by simpa [F] using hn y⟩
  have : ∃ s, s ∉ H := by
    by_contra! ha
    have := Subgroup.index_eq_one.mpr (show H = ⊤ from top_unique (fun s _ => ha s))
    omega
  obtain ⟨s, ns⟩ := this
  let sq (g) : H := ⟨g ^ 2, Subgroup.sq_mem_of_index_two hd _⟩
  have e (g) (ng : g ∉ H) : χ (sq g) ^ l = 1 := by
    obtain ⟨x, hx, he⟩ := ho _ ng
    rw [pow_mul] at he
    rw [← map_pow, ← show x = (sq g) ^ l from Subtype.ext he]
    exact hDχ hx
  intro y
  have nys : (y : GQp p) * s ∉ H := by rwa [H.mul_mem_cancel_left y.prop]
  let g := (y^2)⁻¹ * sq ((y : GQp p) * s) * (sq s)⁻¹
  obtain ⟨n, hn⟩ := hh g (by simp [g, sq, ← absDegree_eq_one, mul_pow]) (by simp [g, sq, mul_pow])
  have he : χ g ^ l = (χ y ^ (2*l))⁻¹ := by
    rw [show χ g = _ from map_mul χ _ _, map_mul, map_inv, map_inv, map_pow, mul_pow, mul_pow,
        inv_pow, inv_pow, e _ nys, e _ ns, mul_one, inv_one, mul_one, pow_mul]
  exact ⟨n*l, by rw [pow_mul (χ h), ← hn, ← pow_mul, Nat.mul_comm m l, pow_mul (χ g), he,
    inv_pow, ← pow_mul, mul_inv_cancel]⟩

end OAI.NumberTheory.Transcendence.Modularity
