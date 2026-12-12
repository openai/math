module

public import OAI.NumberTheory.Transcendence.Modularity.Def.Gadget
public import OAI.NumberTheory.Transcendence.Modularity.Galois.Product
import OAI.NumberTheory.Transcendence.Modularity.CNL.Coeff
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Local charts over gadgets

* Tame primes: by interpolation on generators.
* Wild prime p: in characteristic-2-residual case we need to normalize two
  determinant values to access a chart. We do so using a carefully chosen
  unramified twist. Receptivity of the local chart is assumed on CNL lifts
  directly.

A `Realization` packages these framed twists, including the assertion of
being read off from chart images.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def

open Arith Local Filter Topology IsLocalRing Matrix
open scoped Classical

variable {p : Nat.Primes} {ρ : Res p} {F : CoeffField p} {S Q : Finset Nat.Primes}
variable {P : (q : Nat.Primes) → GR (GQp q) (OBar p) → Prop}
variable {B : CNL (integers F)}

abbrev Roots (Q : Finset Nat.Primes) := ∀ q : Q, ℚ_[q.val]ˣ

def Roots.sumDet {A : Type} [CommRing A] (y : Roots Q) (x : GR GQ A) : Aˣ :=
  ∏ q : Q, x.det (loc q (art q (y q)))

variable (G : Gadget ρ S Q P B)

def Gadget.twistValue (y : Roots Q) (s : S) : B :=
  if p.val = 2 then (if s.val = p then (y.sumDet G.x).val else 1) else G.scalar s

structure Twist (y : Roots Q) (s : S) where
  χ : GQp s.val →* Bˣ
  continuous : Continuous χ
  inertia (g) : g ∈ inertia s.val → χ g = 1
  frob : (χ (Frob s.val)).val = G.twistValue y s
  residue (g) : G.strict.aug (χ g).val = 1

variable {G} {y : Roots Q} {s : S}

def Twist.rep (t : Twist G y s) : GR (GQp s.val) B :=
  ((G.x.loc s).change (G.frame s)).twist t.χ

variable (G y)

structure Realization (s : S) (c : Chart F s.val) where
  t : Twist G y s
  φ : c.R →ₐ[integers F] B
  reads (g) : GeneralLinearGroup.map φ.toRingHom (c.mat g) = t.rep g

section reciprocity
variable (hp : p ∈ S) (hd : Disjoint Q S) (ht : p.val = 2) {r : GR GQ (OBar p)}
  (hr : Point ρ S Q P r)
include ht hr

private lemma Point.unram_det (q : Nat.Primes) (hq : q ∉ insert p Q) :
    ∀ g ∈ inertia q, r.det (loc q g) = 1 := by
  intro g hg
  rw [Finset.mem_insert, not_or] at hq
  by_cases h : q ∈ S
  · exact hr.tameDet ht q h hq.1 g hg
  · change GeneralLinearGroup.det (r.loc q g) = _
    rw [hr.unram q h hq.2 g hg, map_one]

variable [CFT.Reciprocity]
include hp hd

lemma Point.sign : r.det (loc p (art p (-1))) = -1 := by
  have h := prod_art_neg_one _ (GR.continuous_det hr.continuous) _ (hr.unram_det ht)
  rw [Finset.prod_insert (Finset.disjoint_right.mp hd hp),
    Finset.prod_eq_one (f := fun q => r.det (loc q (art q (-1))))
      (fun q hq => hr.auxDet ht q hq), mul_one, hr.odd] at h
  exact mul_left_cancel (h.trans (by apply Units.ext; simp))

lemma Point.prime [LocalKW] (hy : ∀ q, (y q).val ^ 2 = 2) :
    y.sumDet r ^ 2 * r.det (FrobQ p) = 1 := by
  have h := prod_art_prime _ (GR.continuous_det hr.continuous) _
    (hr.unram_det ht) _ (Finset.mem_insert_self p _)
  rw [Finset.prod_insert (Finset.disjoint_right.mp hd hp), ← Finset.prod_attach] at h
  rw [mul_comm]
  refine (congrArg (r.det (FrobQ p) * ·) ?_).trans h
  rw [Roots.sumDet, ← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun q _ => ?_)
  obtain ⟨θ, -, e⟩ := exists_artChar (GR.continuous_det (GR.continuous_loc hr.continuous q))
  rw [← GR.det_loc, ← GR.det_loc, e _ _ (isArt_art _), e _ _ (isArt_art _), ← map_pow]
  congr 1
  exact Units.ext (by change (y q).val ^ 2 = p.val; rw [hy, ht]; norm_num)

end reciprocity

private lemma detTwo (ht : p.val = 2) (u : (ZMod p)ˣ) : u = 1 := by
  have e : Fintype.card (ZMod p)ˣ = 1 := by rw [Fintype.card_units, ZMod.card, ht]
  have := (Fintype.card_eq_one_iff_nonempty_unique.mp e).some
  exact Subsingleton.elim ..

lemma Gadget.red_det (ht : p.val = 2) (g) :
    G.strict.aug (G.x.det g).val = 1 := by
  have e := congrArg (·.det g) G.reduce
  rw [GR.det_map, GR.det_map, detTwo ht (ρ.det g), map_one] at e
  exact congrArg Units.val e

lemma Gadget.red_twistValue (s : S) : G.strict.aug (G.twistValue y s) = 1 := by
  unfold Gadget.twistValue
  split
  · next ht =>
      split
      · rw [Roots.sumDet, Units.coe_prod, map_prod]
        exact Finset.prod_eq_one fun _ _ => G.red_det ht _
      · exact map_one _
  · exact G.red_scalar s

include G in
private lemma Gadget.disconnected : TotallyDisconnectedSpace Bˣ := by
  refine totallyDisconnectedSpace_iff_connectedComponent_subsingleton.mpr (fun x a ha b hb =>
    Units.ext (G.separate _ _ (fun φ _ => ?_)))
  exact isPreconnected_connectedComponent.image _ ((CNL.continuous_OBar φ).comp Units.continuous_val).continuousOn
    |>.subsingleton ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩

variable [FiniteDimensional ℚ_[p] F]

lemma twist_nonempty (s : S) : Nonempty (Twist G y s) := by
  have := G.disconnected
  have hu : IsUnit (G.twistValue y s) :=
    of_not_not (fun h => zero_ne_one ((G.strict.aug_eq_zero _).mpr h |>.symm.trans
      (G.red_twistValue y s)))
  let χ := unramChar s.val hu.unit
  have hc := continuous_unramChar (q := s.val) hu.unit
  have hi : ∀ g ∈ inertia s.val, χ g = 1 := fun _ => unramChar_inertia _
  have hf : (χ (Frob s.val)).val = G.twistValue y s :=
    congrArg Units.val (unramChar_Frob _)
  refine ⟨χ, hc, hi, hf, ?_⟩
  have e : (Units.map G.strict.aug.toMonoidHom).comp χ = 1 := by
    apply local_hom_ext ((Units.continuous_map (f := G.strict.aug.toMonoidHom) (CNL.continuous G.strict.aug)).comp hc)
      continuous_const
    · exact Units.ext (show G.strict.aug _ = 1 by rw [hf, G.red_twistValue])
    · intro g hg
      rw [MonoidHom.comp_apply, hi g hg, map_one]
      rfl
  exact fun g => congrArg Units.val (DFunLike.congr_fun e g)

section

variable {G y}

omit [FiniteDimensional ℚ_[p] F]
lemma Twist.red_rep (t : Twist G y s) :
    t.rep.map G.strict.aug.toRingHom = (ρ.loc s).map (algebraMap _ (res F)) := by
  rw [rep, GR.map_twist, GR.map_change, G.red_frame, GR.change_one, ← GR.loc_map, G.reduce,
    GR.loc_map]
  refine (congrArg (GR.twist _) ?_).trans (GR.twist_one _)
  exact MonoidHom.ext fun _ => Units.ext (t.residue _)

lemma Twist.red_eval (t : Twist G y s) (φ : B →ₐ[integers F] OBar p) :
    (t.rep.map φ.toRingHom).reduceBar = ρ.toBar.loc s := by
  refine GR.ext fun k i j => ?_
  have e : G.strict.aug (t.rep k i j) = algebraMap _ (res F) (ρ.loc s k i j) :=
    congrArg (fun r => r k i j) t.red_rep
  change IsLocalRing.residue _ (φ _) = algebraMap (ZMod p) (kBar p) (ρ.loc s k i j)
  rw [← reduce_eval G.strict, e, ← IsScalarTower.algebraMap_apply]

private lemma Gadget.red_frame_eval (φ : B →ₐ[integers F] OBar p) :
    GeneralLinearGroup.map (residue _)
      (GeneralLinearGroup.map φ.toRingHom (G.frame s)) = 1 := by
  have eq := congrArg (GeneralLinearGroup.map (algebraMap (res F) (kBar p))) (G.red_frame s)
  rw [map_one] at eq
  exact (Units.ext (Matrix.ext fun _ _ => (reduce_eval G.strict φ _).symm)).trans eq

private lemma tame_eval (hc : ρ.Good) (hne : s.val ≠ p)
    {c : Chart F s.val} (ht : c.Tame ρ (P s.val)) (t : Twist G y s)
    {φ} (hφ : Special ρ S Q P G.x φ) : c.Admits (t.rep.map φ.toRingHom) := by
  obtain ⟨r, hr, U, he, hU⟩ := G.point hc hφ
  have h := t.red_eval φ
  rw [Twist.rep, GR.map_twist, GR.map_change, ← GR.loc_map, he,
    GR.loc_change, GR.change_change] at h ⊢
  refine ht.admits _ _ _ (GR.continuous_loc hr.continuous _)
    (congrArg (GR.loc · s.val) hr.reduce) (hr.tame s s.property hne)
    ?_ ?_ ?_ ?_ h
  · rw [map_mul, hU, Gadget.red_frame_eval, mul_one]
  · exact (Units.continuous_map (CNL.continuous_OBar φ)).comp t.continuous
  · exact fun g hg => by rw [MonoidHom.comp_apply, t.inertia g hg, map_one]
  · intro g
    change residue _ (φ (t.χ g).val) = 1
    rw [← reduce_eval G.strict, t.residue, map_one]

end

lemma realize_tame (hc : ρ.Good) (hne : s.val ≠ p)
    {c : Chart F s.val} (ht : c.Tame ρ (P s.val)) :
    Nonempty (Realization G y s c) := by
  obtain ⟨t⟩ := twist_nonempty G y s
  let J := {φ // Special ρ S Q P G.x φ}
  obtain ⟨f, hf⟩ := CNL.lift_of_specializations ht.dense
    (fun a => t.rep a.1 a.2.1 a.2.2)
    (fun φ : J => φ.val) (fun _ => CNL.continuous_OBar _)
    (fun a b h => G.separate a b (fun φ hφ => h ⟨φ, hφ⟩))
    (fun φ => by
      obtain ⟨f, hf⟩ := tame_eval hc hne ht t φ.property
      exact ⟨f, CNL.continuous_OBar f, fun a =>
        congrArg (fun M => M a.2.1 a.2.2) (hf a.1)⟩)
  exact ⟨t, f, fun g => Units.ext (Matrix.ext fun i j => hf (g, i, j))⟩

section
variable [CFT.Reciprocity]
variable (hc : ρ.Good) (hp : p ∈ S) (hd : Disjoint Q S)
include hc hp hd

omit [FiniteDimensional ℚ_[p] F] in
lemma Gadget.sign (ht : p.val = 2) :
    G.x.det (loc p (art p (-1))) = -1 := by
  apply Units.ext
  refine G.separate _ _ (fun φ hφ => ?_)
  obtain ⟨r, hr, U, he, -⟩ := G.point hc hφ
  have h : (G.x.map φ.toRingHom).det (loc p (art p (-1))) = -1 := by
    rw [he, GR.det_change, hr.sign hp hd ht]
  rw [GR.det_map] at h
  change _ = φ (-1)
  rw [map_neg, map_one]
  exact congrArg Units.val h

variable [LocalKW]

omit [FiniteDimensional ℚ_[p] F] in
lemma Gadget.prime (ht : p.val = 2) (hy : ∀ q, (y q).val ^ 2 = 2) :
    y.sumDet G.x ^ 2 * G.x.det (FrobQ p) = 1 := by
  apply Units.ext
  refine G.separate _ _ (fun φ hφ => ?_)
  obtain ⟨r, hr, U, he, -⟩ := G.point hc hφ
  suffices Units.map φ.toRingHom.toMonoidHom (y.sumDet G.x ^ 2 * G.x.det (FrobQ p)) = 1 by
    rw [Units.val_one, map_one]; exact congrArg Units.val this
  rw [map_mul, map_pow, Roots.sumDet, map_prod]
  simp_rw [← GR.det_map, he, GR.det_change]
  exact hr.prime y hp hd ht hy

lemma realize_wild (hy : p.val = 2 → ∀ q, (y q).val ^ 2 = 2)
    {c : Chart F p} (hw : c.Wild ρ) : Nonempty (Realization G y ⟨p, hp⟩ c) := by
  obtain ⟨t⟩ := twist_nonempty G y ⟨p, hp⟩
  obtain ⟨f, hf⟩ := hw.admits B G.strict t.rep (GR.continuous_twist
      (GR.continuous_change (GR.continuous_loc G.continuous _) _) t.continuous)
    t.red_rep (fun ht => by
      have hf : t.χ (Frob p) = y.sumDet G.x :=
        Units.ext (t.frob.trans (by simp [Gadget.twistValue, ht]))
      have hi : art p (-1) ∈ inertia p := by
        rw [← show unitIn p (-1) = -1 from Units.ext (by simp [val_unitIn])]
        exact art_unit_mem _
      constructor
      · rw [Twist.rep, GR.det_twist, hf, GR.det_change]
        exact G.prime y hc hp hd ht (hy ht)
      · rw [Twist.rep, GR.det_twist, t.inertia _ hi, GR.det_change, one_pow, one_mul]
        exact G.sign hc hp hd ht)
  exact ⟨t, f, hf⟩

end

section
variable {q : Nat.Primes} {G y}

/-- Gap variable of a chart. -/
def Chart.gap (c : Chart F q) : c.R :=
  q.val * (c.mat (Frob q)).val.trace ^ 2 *
    (GeneralLinearGroup.det (c.mat (Frob q)))⁻¹.val - (q.val + 1 : c.R) ^ 2

omit [FiniteDimensional ℚ_[p] F] in
lemma Chart.map_gap (c : Chart F q) {A : Type} [CommRing A]
    (r : GR (GQp q) A) (φ : c.R →+* A)
    (h : ∀ g, GeneralLinearGroup.map φ (c.mat g) = r g) :
    φ c.gap = localGap r := by
  unfold Chart.gap localGap GR.tr GR.det
  rw [MonoidHom.comp_apply, ← h, GeneralLinearGroup.map_det, ← map_inv]
  simp only [Matrix.trace_fin_two, map_sub, map_mul, map_add, map_pow, map_one, map_natCast]
  rfl

lemma localGap_twist {A : Type} [CommRing A] (r : GR (GQp q) A) (χ : GQp q →* Aˣ) :
    localGap (r.twist χ) = localGap r := by
  -- Same calculation as GR.gap_twist
  simp only [localGap, GR.tr_twist, GR.det_twist, mul_pow]
  rw [← Units.val_pow_eq_pow_val, mul_comm (_:A) ((r.tr _) ^ _),
      ← mul_assoc, mul_assoc, ← Units.val_mul, mul_inv, mul_inv_cancel_left]

omit [FiniteDimensional ℚ_[p] F] in
lemma Realization.map_gap {c : Chart F s.val} (r : Realization G y s c) :
    r.φ c.gap = G.x.gap s := by
  refine (c.map_gap _ _ r.reads).trans ?_
  rw [Twist.rep, localGap_twist, ← localGap_loc]
  simp [localGap]

lemma Chart.gap_pow (c : Chart F q) (ht : c.Tame ρ (P q)) (hw : GapWitness ρ P q) (n : ℕ) :
    c.gap ^ n ∉ (maximalIdeal (integers F)).map (algebraMap _ c.R) := by
  obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_irreducible (integers F)
  have ha' : ‖algebraMap _ (OBar p) a‖ < 1 :=
    mem_maximalIdeal_iff_norm.mp (map_maximalIdeal_le _
      (Ideal.mem_map_of_mem _ ha.not_isUnit))
  obtain ⟨t, ht', ht0, ht1⟩ := (((continuous_pow n).continuousWithinAt
    (x := (1:ℝ)) (s := Set.Iio 1)).eventually (eventually_gt_nhds
      (ha'.trans_eq (one_pow n).symm))).and
      ((eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds zero_lt_one)).and
        self_mem_nhdsWithin) |>.exists
  obtain ⟨r, hc, hr, hP, e⟩ := hw t ht1
  have adm := ht.admits r 1 1 hc hr hP (map_one _) continuous_const
    (fun _ _ => rfl) (by simp) (by simpa)
  rw [GR.change_one, GR.twist_one] at adm
  obtain ⟨φ, hφ⟩ := adm
  have gt := ht'.trans_le (pow_le_pow_left₀ ht0.le e.le n)
  rw [← c.map_gap _ _ hφ, ← norm_pow, ← map_pow] at gt
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp ha,
    Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  rintro ⟨b, h⟩
  change _ < ‖φ _‖ at gt
  rw [h, map_mul, φ.commutes, norm_mul] at gt
  exact gt.not_ge (mul_le_of_le_one_right (norm_nonneg _) (φ b).property)

end

def localDim (p q : Nat.Primes) : ℕ :=
  4 + if q = p then (if p.val = 2 then 3 else 4) else 0

variable (ρ S P) in
structure Ready (s : S) (c : Chart F s.val) : Prop where
  dim : ringKrullDim c.R ≤ localDim p s.val + 1
  tame : s.val ≠ p → c.Tame ρ (P s.val)
  realizes {Q : Finset Nat.Primes} (hd : Disjoint Q S) (y : Roots Q)
      (hy : p.val = 2 → ∀ q, (y q).val ^ 2 = 2)
      {B : CNL (integers F)} (G : Gadget ρ S Q P B) :
    Nonempty (Realization G y s c)

omit [FiniteDimensional ℚ_[p] F] in
lemma eventually_ready [CFT.Reciprocity] [LocalKW] (hw : WildBound) (hc : ρ.Good)
    (ht : ∀ q ∈ S, q ≠ p → GoodAt ρ q (P q)) (s : S) :
    ∀ᶠ F in largeCoeff p, ∃ c : Chart F s.val, Ready ρ S P s c := by
  obtain ⟨q, hq⟩ := s
  by_cases h : q = p
  · subst q
    filter_upwards [hw p ρ hc, largeCoeff_fd p] with F hF _
    obtain ⟨c, hc'⟩ := hF
    refine ⟨c, ?_, fun hn => absurd rfl hn,
      fun hd y hy _ G => realize_wild G y hc hq hd hy hc'⟩
    exact hc'.dim.trans (by simp [localDim]; split <;> norm_num)
  · have hh := ht q hq h
    unfold GoodAt at hh
    filter_upwards [hh, largeCoeff_fd p] with F hF _
    obtain ⟨c, hc'⟩ := hF
    refine ⟨c, ?_, fun _ => hc', fun _ y _ _ G => realize_tame G y hc h hc'⟩
    exact hc'.dim.trans (by norm_num [localDim, h])

end OAI.NumberTheory.Transcendence.Modularity.Def
