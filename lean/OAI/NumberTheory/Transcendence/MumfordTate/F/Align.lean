module

public import OAI.NumberTheory.Transcendence.MumfordTate.F.Tame
public import OAI.NumberTheory.Transcendence.Arith.Local.Action
import OAI.NumberTheory.Transcendence.Shared.UnramExt

/-!
# Aligning integral branches by Frobenius

Paper 1 §F.8, sheet gauge proof. On a good étale model of a label
cover we have Frobenius lifts modulo each power, over t ↦ t^p.
Here we analyze the lifts locally at any puncture, in a branch with
values in integral Laurent series (after any Kummer substitution).
This uses the coefficient Frobenius and the tilt lemma from `Tame`.
-/

@[expose] public section
noncomputable section

open LaurentSeries HahnSeries

namespace LaurentSeries

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Approximate to any order by a Laurent polynomial. -/
lemma approx_single (x : R⸨X⸩) (n : ℤ) :
    HasOrder (x - ∑ i ∈ Finset.Ico x.order n, single i (x.coeff i)) n := by
  rw [hasOrder_iff]
  intro j hj
  rw [coeff_sub, coeff_sum, Finset.sum_eq_single j]
  · simp
  · intro i _ h; simp [Ne.symm h]
  · intro h
    have : j < x.order := lt_of_not_ge (fun h' => h (Finset.mem_Ico.mpr ⟨h', hj⟩))
    simp [coeff_eq_zero_of_lt_order this]

lemma idempotent_zero_of_nil_coeff (x : R⸨X⸩) (hi : IsIdempotentElem x)
    (h : ∀ i, IsNilpotent (x.coeff i)) :
    x = 0 := by
  let t := ∑ i ∈ Finset.Ico x.order 1, single i (x.coeff i)
  have h₁ : HasOrder (x-t) 1 := approx_single x 1
  have hu : IsUnit (1-(x-t)) := by
    apply (hasOrder_one.sub (h₁.mono (by decide))).isUnit
    rw [coeff_sub, h₁.coeff_eq_zero (by decide)]
    simp
  have hn : IsNilpotent t := by
    refine isNilpotent_sum (fun i _ => ?_)
    obtain ⟨n, hn⟩ := h i
    exact ⟨n, by rw [single_pow, hn, map_zero]⟩
  obtain ⟨n, hn⟩ := hn
  have he : (1-(x-t)) * x = t * x := by
    rw [sub_mul, sub_mul, hi.eq, one_mul, sub_sub_cancel]
  apply hi.eq_zero_of_isNilpotent
  refine ⟨n, (hu.pow n).mul_right_eq_zero.mp ?_⟩
  rw [← mul_pow, he, mul_pow, hn, zero_mul]

lemma expand_frobenius (p : ℕ) [Fact p.Prime] [CharP R p] (x : R⸨X⸩) :
    expand ⟨p, (Fact.out : p.Prime).pos⟩ (mapHom (frobenius R p) x) = x ^ p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let F := (expand ⟨p, hp⟩).toRingHom.comp (mapHom (frobenius R p))
  let G := frobenius R⸨X⸩ p
  change F x = G x
  refine sub_eq_zero.mp (eq_zero_of_forall_hasOrder (fun n => ?_))
  let m := max n 0
  let t := ∑ i ∈ Finset.Ico x.order m, single i (x.coeff i)
  have he : F t = G t := by
    dsimp only [t]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change expand _ (mapHom _ _) = _ ^ p
    erw [mapHom_single, expand_single, single_pow, nsmul_eq_mul]
    rfl
  have h₁ : HasOrder (x-t) m := approx_single x m
  have hF : HasOrder (F (x-t)) ((p:ℤ)*m) := (h₁.mapHom _).expand _
  have hG : HasOrder (G (x-t)) ((p:ℤ)*m) := h₁.pow p
  have := hF.sub hG
  rw [map_sub, map_sub, he, sub_sub_sub_cancel_right] at this
  exact this.mono ((le_max_left n 0).trans (le_mul_of_one_le_left
    (le_max_right ..) (by omega)))

end LaurentSeries

namespace OAI.NumberTheory.Transcendence.MumfordTate.F

open Arith.Local L IsLocalRing

variable {p : ℕ} [Fact p.Prime]

/-- Coefficient twist and variable expansion. -/
def twist (g : GQp p) {R : Type*} [CommRing R] [MulSemiringAction (GQp p) R] :
    R⸨X⸩ →+* R⸨X⸩ :=
  (expand ⟨p, (Fact.out : p.Prime).pos⟩).toRingHom.comp
    (mapHom (MulSemiringAction.toRingHom _ _ g⁻¹))

section

variable {R : Type*} [CommRing R] [MulSemiringAction (GQp p) R] (g : GQp p)

lemma twist_single (i : ℤ) (r : R) :
    twist g (single i r) = single (p*i) (g⁻¹ • r) := by
  change expand _ (mapHom _ _) = _
  erw [mapHom_single, expand_single]; rfl

lemma twist_C (r : R) :
    twist g (C r) = C (g⁻¹ • r) := by
  change twist g (single 0 r) = _
  rw [twist_single, mul_zero]; rfl

lemma twist_expand (e : ℕ+) (x : R⸨X⸩) :
    twist g (expand e x) = expand e (twist g x) := by
  change expand _ (mapHom _ _) = expand e (expand _ (mapHom _ _))
  erw [mapHom_expand, ← expand_mul, ← expand_mul, mul_comm]

end

local notation "K" => ℂ_[p]
local notation "V" => Integers p
local notation "kbar" => res K

lemma twist_include (g : GQp p) (x : V⸨X⸩) :
    includeLS p (twist g x) = twist g (includeLS p x) := by
  change mapHom _ (expand _ _) = _
  erw [mapHom_expand]
  rfl

variable {g : GQp p}

lemma geofrob_cp {q : ℕ} (hg : IsGeoFrob g q) (x : K) :
    ‖x‖ ≤ 1 → ‖(g • x)^q - x‖ < 1 := by
  refine UniformSpace.Completion.induction_on x ?_ ?_
  · have hc : IsClosed {x : K | ‖(g • x)^q - x‖ < 1} := by
      simpa only [Metric.ball, dist_zero_right, Set.preimage_ofPred_eq] using
        (IsUltrametricDist.isClosed_ball (0 : K) 1).preimage
          (show Continuous (fun x : K => (g • x)^q - x) from ((continuous_const_smul _).pow q).sub continuous_id)
    have ho : IsOpen {x : K | ‖x‖ ≤ 1} := by
      simpa only [Metric.closedBall, dist_zero_right] using
        IsUltrametricDist.isOpen_closedBall (0 : K) one_ne_zero
    convert ho.isClosed_compl.union hc using 1
    ext y
    exact imp_iff_not_or
  · intro y
    change ‖(y : K)‖ ≤ 1 → ‖(g • (y : K))^q - y‖ < 1
    rw [← coe_gqp_apply]
    change ‖algebraMap _ K y‖ ≤ 1 → ‖algebraMap _ K (g y)^q - algebraMap _ K y‖ < 1
    rw [← map_pow, ← map_sub, norm_algebraMap', norm_algebraMap']
    exact hg y

lemma geofrob_res (hg : IsGeoFrob g p) (r : V) :
    residue V (g⁻¹ • r) = residue V (r^p) := by
  symm
  apply residue_eq_iff_norm.mpr
  simpa only [smul_inv_smul] using!
    geofrob_cp hg (g⁻¹ • r) (g⁻¹ • r).property

lemma res_twist (hg : IsGeoFrob g p) (x : V⸨X⸩) :
    mapHom (residue V) (twist g x) = (mapHom (residue V) x)^p := by
  have : CharP kbar p := charP_res p K
  have e : (residue V).comp (MulSemiringAction.toRingHom _ _ g⁻¹) =
      (frobenius kbar p).comp (residue V) := by
    ext r
    exact (geofrob_res hg r).trans (map_pow _ _ _)
  change mapHom _ (expand _ (mapHom _ x)) = _
  erw [mapHom_expand, ← mapHom_comp, e, mapHom_comp, expand_frobenius]

/-- Reduction to residue. -/
def redRes (n : ℕ) (hn : n ≠ 0) : Red p n →+* kbar :=
  ModPower.factor p (residue V) (by
    have : CharP kbar p := charP_res p K
    rw [CharP.cast_eq_zero, zero_pow hn])

lemma redRes_nil {n : ℕ} (hn : n ≠ 0) (x : Red p n) (hx : redRes n hn x = 0) :
    IsNilpotent x := by
  obtain ⟨y, rfl⟩ := ModPower.mk_surjective _ _ x
  have hy : ‖y‖ < 1 := residue_eq_zero_iff_norm.mp hx
  obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one
    (show 0 < ‖(p : V)^n‖ by
      rw [norm_pos_iff]
      exact pow_ne_zero _ (NeZero.ne _))
    hy
  refine ⟨i, ?_⟩
  rw [← map_pow, ModPower.mk_eq_zero, dvd_iff_norm_le, norm_pow]
  exact hi.le

lemma root_geofrob {B : Base} (hg : IsGeoFrob g p) (D : B.Boundary V) (i) :
    (p : V) ∣ D.root i ^ p - g⁻¹ • (D.root i) := by
  let E := D.map (MulSemiringAction.toRingHom _ _ g⁻¹)
  have h : ¬IsUnit (D.root i ^ p - E.root i) := by
    apply (residue_eq_zero_iff _).mp
    rw [map_sub]
    exact sub_eq_zero.mpr (geofrob_res hg _).symm
  change (p : V) ∣ D.root i ^ p - E.root i
  rw [← (E.unit_avoid_near h).dvd_mul_right, ← E.qval_eq]
  rw [← sub_zero (B.qval _), dvd_sub_iff_mod, B.map_qval, map_pow,
      ← frob_apply p (cast_quot_eq_zero p dvd_rfl), ← B.map_qval, ← B.map_qval,
      D.qval_root, map_zero, map_zero]

lemma add_dvd_congr (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    {x y z : R} (h : (p : R) ∣ x^p - y) :
    (p : R) ∣ (x+z)^p - (y+z^p) := by
  rw [dvd_sub_iff_mod, map_pow] at h ⊢
  rw [← frob_apply p (cast_quot_eq_zero p dvd_rfl)]
  simp only [map_add, frob_apply, h, map_pow]

lemma twist_mono (g : GQp p) (i : ℤ) :
    twist g (single i 1 : V⸨X⸩) = (single i 1)^p := by
  rw [twist_single, smul_one, single_pow, nsmul_eq_mul, one_pow]

lemma tilt_dvd (r : V) (hr : (p : V) ∣ r ^ p - g⁻¹ • r) (i : ℤ) :
    (p : V⸨X⸩) ∣ (C r + single i 1)^p - twist g (C r + single i 1) := by
  rw [map_add, twist_C, twist_mono]
  apply add_dvd_congr
  rw [← map_pow, ← map_sub, ← map_natCast (C : V →+* V⸨X⸩)]
  exact map_dvd C hr

variable (B : Base) (O : Subring ℚ)
    {A : Type} [CommRing A] [Algebra (B.Coord O) A] [Algebra.Etale (B.Coord O) A]

lemma model_frob_lift (p : ℕ) [Fact p.Prime]
    {S : Type} [CommRing S] (f : A →+* S) (hp : IsNilpotent (p : S)) :
    ∃ l : A →+* S, l (var B O A) = f (var B O A) ^ p ∧
      ∀ a, (p : S) ∣ l a - (f a)^p := by
  let t := var B O A
  let σ := B.eval
    ((f.comp (algebraMap (B.Coord O) A)).comp (algebraMap O _))
    (f t ^ p) (((ordinary_var ..).map f).pow_nil p hp)
  let := σ.toAlgebra
  have ht : algebraMap _ S (B.t O) = (f t)^p := B.eval_t ..
  let I := Ideal.span {(p : S)}
  let q := modBy (p : S)
  let φ := (frob p (cast_quot_eq_zero p dvd_rfl)).comp (q.comp f)
  have hv : φ t = q (algebraMap _ S (B.t O)) := by
    rw [ht, map_pow]
    rfl
  let x : A →ₐ[B.Coord O] (S ⧸ I) :=
    { φ with commutes' := over_of_var φ (algebraMap _ _) hv }
  have hI : IsNilpotent I := by
    obtain ⟨n, hn⟩ := hp
    exact ⟨n, by simp [I, Ideal.span_singleton_pow, hn]⟩
  obtain ⟨l, hl⟩ := Algebra.FormallySmooth.exists_lift I hI x
  refine ⟨l.toRingHom, (l.commutes _).trans ht, fun a => ?_⟩
  rw [dvd_sub_iff_mod, map_pow]
  exact DFunLike.congr_fun hl a

lemma model_ext {S : Type} [CommRing S] {T : Type} [CommRing T]
    (r : S →+* T) (hr : ∀ e, IsIdempotentElem e → r e = 0 → e = 0)
    (f g : A →+* S) (ht : f (var B O A) = g (var B O A))
    (he : ∀ a, r (f a) = r (g a)) :
    f = g := by
  let := (g.comp (algebraMap (B.Coord O) A)).toAlgebra
  let f' : A →ₐ[B.Coord O] S := { f with commutes' := over_of_var f (algebraMap _ _) ht }
  let g' : A →ₐ[B.Coord O] S := { g with commutes' := fun _ => rfl }
  have h : f' = g' := Algebra.FormallyUnramified.ext_of_idem r hr he
  exact congrArg AlgHom.toRingHom h

/-- Alignment of a local branch modulo a power. -/
def Aligned (g : GQp p) (n : ℕ)
    (f : A →+* V⸨X⸩) (y : A →+* (Red p n)⸨X⸩) : Prop :=
  y (var B O A) = reduceLS p n (f (var B O A) ^ p) ∧
    ∀ a, (p : (Red p n)⸨X⸩) ∣ y a - reduceLS p n (twist g (f a))

lemma aligned_eq (hg : IsGeoFrob g p) {n : ℕ}
    (f : A →+* V⸨X⸩) (y z : A →+* (Red p n)⸨X⸩)
    (hy : Aligned B O g n f y)
    (ht : z (var B O A) = reduceLS p n (f (var B O A)^p))
    (hz : ∀ a, (p : (Red p n)⸨X⸩) ∣ z a - reduceLS p n (f a ^ p)) :
    y = z := by
  by_cases hn : n = 0
  · subst n
    have := ModPower.subsingleton_zero p V
    exact RingHom.ext (fun _ => Subsingleton.elim ..)
  let r := mapHom (redRes n hn (p:=p))
  apply model_ext B O r _ y z (hy.1.trans ht.symm)
  · have hf {w : (Red p n)⸨X⸩} {v}
        (h : (p : (Red p n)⸨X⸩) ∣ w - reduceLS p n v) :
        r w = mapHom (residue V) v := by
      have : CharP kbar p := charP_res p K
      have := map_dvd r h
      rw [map_sub, map_natCast, CharP.cast_eq_zero, zero_dvd_iff, sub_eq_zero] at this
      exact this
    intro a
    rw [hf (hy.2 a), hf (hz a), res_twist hg, map_pow]
  · intro e he h0
    apply idempotent_zero_of_nil_coeff e he
    intro i
    exact redRes_nil hn _ (show (r e).coeff i = 0 by rw [h0, coeff_zero])

/-- A sequence of global values representing all aligned old values. -/
def Represents (g : GQp p) (s : ℕ → A) (a : A) : Prop :=
  ∀ n f y, Aligned B O g n f y → reduceLS p n (f (s n)) = y a

lemma represents_exists (hg : IsGeoFrob g p) (a : A) :
    ∃ s, Represents B O g s a := by
  refine (Classical.skolem (b := fun _ : ℕ => A)
    (p := fun n b => ∀ f y, Aligned B O g n f y → reduceLS p n (f b) = y a)).mp ?_
  intro n
  let m := ModPower.mk p n (R := A)
  obtain ⟨l, ht, hl⟩ := model_frob_lift B O p m (ModPower.isNilpotent ..)
  obtain ⟨b, hb⟩ := ModPower.mk_surjective _ _ (l a)
  refine ⟨b, fun f y hy => ?_⟩
  have hn : (p : (Red p n)⸨X⸩)^n = 0 :=
    ModPower.nil_of_hom (algebraMap (Red p n) _)
  let k := ModPower.factor p ((reduceLS p n).comp f) hn
  have ht' : k (l (var B O A)) = reduceLS p n (f (var B O A)^p) := by
    rw [ht, map_pow, map_pow]; rfl
  have he : y = k.comp l := by
    refine aligned_eq B O hg f y _ hy ht' (fun x => ?_)
    have := map_dvd k (hl x)
    rw [map_sub, map_pow, map_natCast] at this
    rw [map_pow]
    exact this
  rw [he, RingHom.comp_apply, ← hb]
  rfl

variable {B O} {s : ℕ → A} {a : A}

omit [Algebra.Etale (B.Coord O) A] in
lemma Represents.monomial (h : Represents B O g s a)
    (f : A →+* V⸨X⸩)
    (i : ℤ) (hi : f (var B O A) = single i 1)
    (n : ℕ) :
    reduceLS p n (f (s n)) = reduceLS p n (twist g (f a)) :=
  h n f ((reduceLS p n).comp ((twist g).comp f))
    ⟨by rw [RingHom.comp_apply, RingHom.comp_apply, hi, twist_mono],
     fun _ => by rw [RingHom.comp_apply, RingHom.comp_apply, sub_self]; exact dvd_zero _⟩

lemma Represents.root (h : Represents B O g s a) (hg : IsGeoFrob g p)
    (D : B.Boundary V) (i) (e : ℕ+) (f : A →+* V⸨X⸩)
    (hf : f (var B O A) = C (D.root i) + single (e : ℤ) 1)
    (n : ℕ) :
    HasOrder (reduceLS p n (f (s n))) ((twist g (f a)).order - n * (p * (e : ℤ))) := by
  let r := D.root i
  let t := f (var B O A)
  have he : 0 ≤ (e : ℤ) := by positivity
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have ht : HasOrder t 0 :=
    by unfold t; rw [hf]; exact (hasOrder_C r).add ((hasOrder_single _ _).mono he)
  have htf : twist g t = C (g⁻¹ • r) + single ((p * e : ℕ) : ℤ) 1 := by
    unfold t; rw [hf, map_add, twist_C, twist_single, smul_one, Nat.cast_mul]
  have ho : HasOrder (t ^ p - twist g t) 0 := by
    rw [htf]
    exact ((ht.pow p).mono (by rw [mul_zero])).sub
      ((hasOrder_C _).add ((hasOrder_single _ _).mono (by positivity)))
  have hd : (p : V⸨X⸩) ∣ t^p - twist g t := by
    unfold t; rw [hf]
    exact tilt_dvd _ (root_geofrob hg D i) _
  obtain ⟨y, hy, hc, ho'⟩ := Tilt.perturb B O ((twist g).comp f) (g⁻¹ • r) (p * e)
    (Nat.mul_pos hp e.pos) htf (t^p) hd ho n
  rw [h n f y ⟨hy, hc⟩, ← Nat.cast_mul]
  exact ho' _

end OAI.NumberTheory.Transcendence.MumfordTate.F
