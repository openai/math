module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ram.Row
public import OAI.NumberTheory.Langlands.PNT.PNTDensity

import OAI.NumberTheory.Langlands.Place.Approximation
import Mathlib.FieldTheory.Galois.Infinite
import OAI.NumberTheory.Langlands.Conjugacy.Rigid
import Mathlib.FieldTheory.Galois.Profinite

/-! # Ramification matching implies simultaneous conjugacy -/

/-!
Arbitrary row values on a finite list of odd split clicks, by interpolation.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ram

open Set _root_.Filter
open scoped Topology

variable {G : Type} [Group G] {c : Γ →* G}

private def coord (c : Γ →* G) (p : FinPlace ℚ) (g : G) :
    AlgClosure ℚ →+* AlgClosure p.Comp :=
  p.loc.bar.comp (lift c g)⁻¹.toRingHom

private theorem coord_apply (p : FinPlace ℚ) (g : G) (x) :
    coord c p g x = p.loc.bar ((lift c g)⁻¹ x) := rfl

private theorem fixes_coord {p : FinPlace ℚ} (g : G) (x) (d : AbsGal p.Comp) :
    d (coord c p g x) = coord c p g x ↔
    (lift c g * p.loc.galMap d * (lift c g)⁻¹) x = x := by
  rw [coord_apply, ← ClosureHom.bar_galMap, p.loc.bar.injective.eq_iff,
    ← (lift c g).injective.eq_iff, ← AlgEquiv.mul_apply,
    ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, mul_inv_cancel]
  rfl

private theorem coord_base {p : FinPlace ℚ} (s : Split p c) (g : G)
    (x) (hx : Fixed c.ker x) :
    coord c p g x ∈ range (algebraMap p.Comp (AlgClosure p.Comp)) :=
  (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun d =>
    (fixes_coord ..).mpr (hx _ (conj_ker _ (s d)))

private theorem coord_sep (hc : Cover c) (p : FinPlace ℚ) {g h : G} (n : g ≠ h) :
    ∃ x, Fixed c.ker x ∧ coord c p g x ≠ coord c p h x := by
  have d : lift c g * (lift c h)⁻¹ ∉ c.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hc.lift, hc.lift]
    exact fun e => n (mul_inv_eq_one.mp e)
  obtain ⟨x, hx, v⟩ := separates (c.ker.isClosed_of_isOpen hc.op) d
  refine ⟨x, hx, fun eq => v ?_⟩
  rw [coord_apply, coord_apply] at eq
  rw [AlgEquiv.mul_apply, ← p.loc.bar.injective eq, ← AlgEquiv.mul_apply, mul_inv_cancel]
  rfl

variable (S : Finset (FinPlace ℚ))

private def eval (c : Γ →* G) :
    AlgClosure ℚ →+* ∀ i : S × G, AlgClosure i.1.val.Comp :=
  RingHom.pi fun i => coord c i.1.val i.2

private def initial (c : Γ →* G) :=
  (IntermediateField.fixedField c.ker).toSubfield.toSubring.map (eval S c)

private def approx (c : Γ →* G) := (initial S c).topologicalClosure

private theorem of_fixed {x} (h : Fixed c.ker x) : eval S c x ∈ approx S c :=
  Subring.le_topologicalClosure _ ⟨x, (IntermediateField.mem_fixedField_iff ..).mpr h, rfl⟩

private theorem base (c : Γ →* G) (b : ∀ p : S, p.val.Comp) :
    (fun i => (algebraMap _ _ (b i.1))) ∈ approx S c := by
  refine (Place.denseRange_pi (fun p : S => p.val.toPlace)
    (fun _ _ h => Subtype.ext (Place.finite.inj h))).induction_on b ?_ ?_
  · have cont : Continuous (fun b : ∀ p : S, p.val.Comp =>
        fun i : S × G => algebraMap _ (AlgClosure i.1.val.Comp) (b i.1)) :=
      continuous_pi fun i => (continuous_algebraMap _ _).comp (continuous_apply i.1)
    exact isClosed_closure.preimage cont
  · intro q
    convert of_fixed S (c := c) (x := algebraMap ℚ _ q) (fun σ _ => σ.commutes _) using 1
    funext i
    change _ = i.1.val.loc.bar ((lift c i.2)⁻¹ (algebraMap ℚ _ q))
    rw [AlgEquiv.commutes, ClosureHom.commutes]
    rfl

private theorem spot (c : Γ →* G) (p : S) (b : p.val.Comp) :
    ∃ y ∈ approx S c, ∀ g, y (p,g) = algebraMap _ _ b := by
  classical
  refine ⟨_, base S c (Pi.single p b), ?_⟩
  simp

variable (hc : Cover c) (s : ∀ p ∈ S, Split p c)
include hc s

private theorem pair (i j : S × G) :
    ∃ y ∈ approx S c, y i = 1 ∧ (i ≠ j → y j = 0) := by
  classical
  by_cases n : i = j
  · exact ⟨1, one_mem _, rfl, fun h => (h n).elim⟩
  obtain ⟨p,g⟩ := i
  obtain ⟨q,h⟩ := j
  by_cases e : q = p
  · subst q
    have ne : g ≠ h := fun d => n (by rw [d])
    obtain ⟨x, hx, d⟩ := coord_sep hc p.val ne
    obtain ⟨a, ha⟩ := coord_base (s _ p.property) g x hx
    obtain ⟨b, hb⟩ := coord_base (s _ p.property) h x hx
    obtain ⟨m, hm, em⟩ := spot S c p ((a-b)⁻¹)
    obtain ⟨l, hl, el⟩ := spot S c p b
    refine ⟨_, mul_mem hm (sub_mem (of_fixed S hx) hl), ?_, fun _ => ?_⟩
    · rw [Pi.mul_apply, em, Pi.sub_apply, el, map_inv₀, map_sub, ha, hb]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr d)
    · rw [Pi.mul_apply, Pi.sub_apply, el, hb]
      rw [show eval S c x (p,h) = coord c p.val h x from rfl, sub_self, mul_zero]
  · refine ⟨_, base S c (Pi.single p 1), ?_, fun _ => ?_⟩ <;> simp [e]

variable [Finite G]

private theorem all_coords (b : ∀ i : S × G, i.1.val.Comp) :
    (fun i => algebraMap _ _ (b i)) ∈ approx S c := by
  classical
  let := Fintype.ofFinite G
  choose y hy one zero using pair S hc s
  choose z hz ez using fun i => spot S c _ (b i)
  have m : (∑ i, z i * ∏ j, y i j) ∈ approx S c :=
    (approx S c).sum_mem fun _ _ =>
      mul_mem (hz _) ((approx S c).prod_mem fun _ _ => hy _ _)
  convert m using 1
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · rw [Pi.mul_apply, Finset.prod_apply, Finset.prod_eq_one (fun _ _ => one ..), mul_one]
    exact (ez i i.2).symm
  · intro j _ ne
    rw [Pi.mul_apply, Finset.prod_apply, Finset.prod_eq_zero (Finset.mem_univ i) (zero _ _ ne),
      mul_zero]
  · simp

private theorem hit_norm (b : ∀ i : S × G, i.1.val.Comp) (hb : ∀ i, b i ≠ 0) :
    ∃ x, Fixed c.ker x ∧ ∀ i, ‖eval S c x i‖ = ‖b i‖ := by
  classical
  let W := {y : ∀ i : S × G, AlgClosure i.1.val.Comp | ∀ i, ‖y i‖ = ‖b i‖}
  have op : IsOpen W := by
    unfold W
    rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => ?_
    simpa [Metric.sphere, Set.preimage] using
      (IsUltrametricDist.isOpen_sphere (0 : AlgClosure i.1.val.Comp)
        (norm_ne_zero_iff.mpr (hb i))).preimage
        (show Continuous (fun y : ∀ i : S × G, AlgClosure i.1.val.Comp => y i)
          from continuous_apply i)
  have d : (fun i => algebraMap _ _ (b i)) ∈ closure
      (initial S c : Set (∀ i : S × G, AlgClosure i.1.val.Comp)) :=
    all_coords S hc s b
  obtain ⟨_, w, x, hx, rfl⟩ := mem_closure_iff.mp d W op (fun _ => norm_algebraMap'' _)
  exact ⟨x, (IntermediateField.mem_fixedField_iff ..).mp hx, w⟩

omit hc s [Finite G] in
private theorem bit_eq {x y : Bit} (h : x = 1 ↔ y = 1) : x = y := by
  rcases bit x with rfl|rfl <;> rcases bit y with rfl|rfl <;> simp_all

/-- At finitely many split places (residue characteristic not 2), one
regular quadratic probe can take any prescribed values on chosen clicks. -/
public theorem interpolate (m : ∀ p ∈ S, Mild p)
    (f : FinPlace ℚ → G → Bit) :
    ∃ a : Row c, ∀ p ∈ S, a.val (click p) = f p := by
  let b (i : S × G) : i.1.val.Comp :=
    if f i.1.val i.2 = 1 then 1 else uniformizer i.1.val.Comp
  have bn : ∀ i, b i ≠ 0 := by
    intro i
    unfold b
    split
    · exact one_ne_zero
    · exact (uniformizer i.1.val.Comp).ne_zero
  obtain ⟨x, hx, h⟩ := hit_norm S hc s b bn
  obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x (show 0 < 2 by decide)
  refine ⟨(signProbe y hx).induce hc, fun p hp => funext fun g => bit_eq ?_⟩
  change (signProbe y hx).val (lift c g * click p * (lift c g)⁻¹) = 1 ↔ _
  rw [signProbe_one, click, ← fixes_coord]
  refine switch_test (m p hp) _ ?_ _ ?_
  · rw [← map_pow]
    exact fun d _ => (fixes_coord ..).mpr (hx _ (conj_ker _ (s p hp d)))
  · rw [← map_pow]
    refine (h (⟨p,hp⟩,g)).trans ?_
    simp [b, apply_ite (‖·‖)]

end OAI.NumberTheory.Langlands.FundamentalCurve.Ram

end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ram

open Set _root_.Filter
open scoped Topology

/-- Matching unramified predicates on finite quotients. -/
def Matches (e : Γ ≃ₜ* Γ) : Prop :=
  ∀ (p : FinPlace ℚ) (H : Subgroup Γ), H.Normal → IsOpen (H : Set Γ) →
    (Good p (H.comap e.toMonoidHom) ↔ Good p H)

variable {G : Type} [Group G] {c : Γ →* G} {e : Γ ≃ₜ* Γ} {p : FinPlace ℚ}

private def pull (e : Γ ≃ₜ* Γ) (c : Γ →* G) := c.comp e.toMonoidHom

private def Row.pull (a : Row c) (e : Γ ≃ₜ* Γ) : Row (pull e c) where
  toProbe := a.toProbe.pre e (map_mul _) e.continuous fun _ hx => hx
  shift γ x hx g := by
    change a.val (e _) g = a.val (e x) (g * c (e γ))
    rw [map_mul, map_mul, map_inv]
    exact a.shift _ hx _

theorem Matches.symm (h : Matches e) : Matches e.symm := by
  intro p H n o
  let K := H.comap e.symm.toMonoidHom
  have i : K.comap e.toMonoidHom = H := by
    ext x
    change e.symm (e x) ∈ H ↔ _
    rw [e.symm_apply_apply]
  have k := h p K inferInstance (o.preimage e.symm.continuous)
  rw [i] at k
  exact k.symm

open Classical in def spike (g : G) : Bit := if g = 1 then -1 else 1

/-- Matching ramification detects complete splitting. When split, values
of regular probes span the entire regular module. Matching preserves
equality of values, so transported values again range over that module.
But values always have periodicity by decomposition closure. -/
private theorem carry_split [Finite G] (h : Matches e) (hc : Cover c) (m : Mild p)
    (s : Split p c) : Split p (pull e c) := by
  classical
  have hp : Good p (pull e c).ker :=
    (h p c.ker inferInstance hc.op).mpr s.good
  have eq (a b : Row c) (h' : (a.pull e).val (click p) = (b.pull e).val (click p)) :
      a.val (click p) = b.val (click p) :=
    (a.test_ratio b m s.good).mp <|
      (h _ _ (a.ratio b).normal ((a.ratio b).isOpen hc.op)).mp <|
      ((a.pull e).test_ratio (b.pull e) m hp).mpr h'

  have full (v : G → Bit) : ∃ a : Row c, a.val (click p) = v := by
    obtain ⟨a,k⟩ := interpolate {p} hc (by simpa) (by simpa) (fun _ => v)
    exact ⟨a,k _ (by simp)⟩
  choose a ha using full
  have inj : Function.Injective fun v => ((a v).pull e).val (click p) := by
    intro i j r
    simpa only [ha] using eq _ _ r
  obtain ⟨v,hv⟩ := Finite.surjective_of_injective inj spike
  intro d
  have per := ((a v).pull e).period m hp d 1
  dsimp only at hv
  rw [hv, one_mul] at per
  rw [MonoidHom.mem_ker]
  by_contra n
  simp [spike, n, show (1 : Bit) ≠ -1 by decide] at per

theorem eventually_mild : ∀ᶠ p in degreeOne ℚ, Mild p := by
  apply Filter.Eventually.degreeOne
  filter_upwards [Place.eventually_iff_finite.mp
    (Place.eventually_abv_eq_one (show (2 : ℚ) ≠ 0 by decide))] with p hp
  rw [← Place.norm_algebraMap, map_ofNat] at hp
  exact hp

open AbsGal Multiplicative

private theorem frob_generates {K : Type} [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] (H : Subgroup (AbsGal K)) (cl : IsClosed (H : Set (AbsGal K)))
    (h : ∀ d, degree K d = ofAdd 1 → d ∈ H) (σ : AbsGal K) : σ ∈ H := by
  let D := (fun d => (degree K d).toAdd) '' (H : Set _)
  have c : IsClosed D :=
    (cl.isCompact.image (show Continuous (fun d => (degree K d).toAdd) from
      (degree K).continuous)).isClosed
  have all (z : ZHat) : z ∈ D := by
    refine ZHat.denseRange_natCast.induction_on z c fun n => ?_
    exact ⟨_, H.pow_mem (h _ (degree_aFrob K)) n, by simp⟩
  obtain ⟨g,hg,e⟩ := all ((degree K σ)⁻¹ * ofAdd 1).toAdd
  have : degree K g = (degree K σ)⁻¹ * ofAdd 1 := e
  have m := h (σ*g) (by rw [map_mul, this, mul_inv_cancel_left])
  simpa using H.mul_mem m (H.inv_mem hg)

private theorem split_hit (hc : Cover c) (k : PNT.Hits (c.ker : Set Γ) p) :
    Split p c := by
  obtain ⟨g,h⟩ := k
  refine frob_generates (c.ker.comap p.loc.galMap.toMonoidHom)
    ((c.ker.isClosed_of_isOpen hc.op).preimage p.loc.galMap.continuous) fun d hd => ?_
  simpa [mul_assoc] using conj_ker g⁻¹ (h d hd)

variable [PNT.FrobeniusDensity]

theorem Cover.split (hc : Cover c) : ∃ᶠ p in degreeOne ℚ, Split p c ∧ Mild p := by
  apply Frequently.and_eventually _ eventually_mild
  exact (PNT.FrobeniusDensity.frequently hc.op ⟨_, c.ker.one_mem⟩).mono
    (fun _ => split_hit hc)

private theorem carry_ker [Finite G] (h : Matches e) (hc : Cover c) {x} (hx : x ∈ c.ker) :
    e x ∈ c.ker := by
  by_contra n
  have o : IsOpen ((c.ker : Set Γ) \ ((pull e c).ker : Set Γ)) :=
    hc.op.sdiff ((c.ker.isClosed_of_isOpen hc.op).preimage e.continuous)
  obtain ⟨p,⟨g,hg⟩,m⟩ := ((PNT.FrobeniusDensity.frequently o ⟨x,hx,n⟩).and_eventually
    eventually_mild).exists
  have s : Split p c := split_hit hc ⟨g, fun d hd => (hg d hd).1⟩
  exact (hg _ (degree_aFrob _)).2 (conj_ker g (carry_split h hc m s _))

theorem Matches.keep (h : Matches e) (H : Subgroup Γ) (n : H.Normal)
    (o : IsOpen (H : Set Γ)) (x) : e x ∈ H ↔ x ∈ H := by
  have := H.quotient_finite_of_isOpen o
  have q : Cover (QuotientGroup.mk' H) :=
    ⟨QuotientGroup.mk'_surjective _, by rwa [QuotientGroup.ker_mk']⟩
  rw [← QuotientGroup.ker_mk' H]
  refine ⟨fun hx => ?_, carry_ker h q⟩
  simpa using carry_ker h.symm q hx

theorem Matches.ker (h : Matches e) (hc : Cover c) (x) :
    e x ∈ c.ker ↔ x ∈ c.ker :=
  h.keep _ inferInstance hc.op _

theorem Matches.vanish (h : Matches e) (hc : Cover c) (a : Row c)
    {x} (hx : x ∈ c.ker) : a.val (e x) = 1 ↔ a.val x = 1 := by
  have ex := (h.ker hc x).mpr hx
  simpa only [Probe.mem_ker, hx, ex, true_and] using
    h.keep _ a.normal (a.isOpen hc.op) x

theorem Matches.equal (h : Matches e) (hc : Cover c) (a b : Row c)
    {x} (hx : x ∈ c.ker) : a.val (e x) = b.val (e x) ↔ a.val x = b.val x := by
  simpa only [Row.ratio_one] using h.vanish hc (a.ratio b) hx

end OAI.NumberTheory.Langlands.FundamentalCurve.Ram

end
end

/-!
From conservation of kernels to conservation of classes, using a pair of
rows to observe the action of class sums. Then simultaneous conjugacy.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ram

open Langlands

open Set _root_.Filter
open scoped Topology

variable {G : Type} [Group G] {c : Γ →* G} {e : Γ ≃ₜ* Γ}

private def blur (k : Row c) (S : Finset G) : Row c where
  val x i := ∏ g ∈ S, k.val x (g*i)
  mul hx hy := by
    funext i
    simp only [k.mul hx hy, Pi.mul_apply, Finset.prod_mul_distrib]
  near x := by
    filter_upwards [k.near x] with _ eq
    rw [eq]
  shift γ x hx i := by
    simp only [k.shift γ hx, ← mul_assoc]

private theorem right (k : Row c) {S : Finset G} {u : G}
    (s : ∀ g, g ∈ S ↔ IsConj g u) (x) (i) :
    (blur k S).val x i = ∏ g ∈ S, k.val x (i*g) := by
  symm
  change _ = ∏ g ∈ S, k.val x (g*i)
  refine Finset.prod_equiv (MulAut.conj i).toEquiv (fun g => ?_) fun g _ => ?_
  · rw [s, s]
    have h : IsConj g ((MulAut.conj i).toEquiv g) := isConj_iff.mpr ⟨i,rfl⟩
    exact ⟨h.symm.trans, h.trans⟩
  · change _ = k.val x (i*g*i⁻¹*i)
    rw [inv_mul_cancel_right]

variable [PNT.FrobeniusDensity]

private theorem sync (h : Matches e) (hc : Cover c) (f k : Row c) {a b}
    (ha : a ∈ c.ker) (hb : b ∈ c.ker)
    (ka : k.val a = 1) (fb : f.val b = 1) :
    f.val (e a) = k.val (e b) ↔ f.val a = k.val b := by
  have A := (h.ker hc a).mpr ha
  have B := (h.ker hc b).mpr hb
  simpa only [map_mul, f.mul A B, k.mul A B, (h.vanish hc f hb).mpr fb,
      (h.vanish hc k ha).mpr ka, f.mul ha hb, k.mul ha hb, ka, fb, mul_one, one_mul] using
    h.equal hc f k (c.ker.mul_mem ha hb)

-- Product of conjugates of a, in any fixed order.
private theorem sweep (h : Matches e) (hc : Cover c) (f k : Row c)
    {a} (ha : a ∈ c.ker) (ka : k.val a = 1) (S : Finset G) :
    ∃ z ∈ c.ker, k.val z = 1 ∧
      (∀ i, f.val z i = ∏ g ∈ S, f.val a (i*g)) ∧
      (∀ i, f.val (e z) i = ∏ g ∈ S, f.val (e a) (i*c (e (lift c g)))) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨1,c.ker.one_mem,k.one,by simp [f.one],by simp [f.one]⟩
  | @insert g S ng ih =>
    obtain ⟨z,hz,kz,p,q⟩ := ih
    have w := conj_ker (lift c g) ha
    refine ⟨_, c.ker.mul_mem w hz, ?_, fun i => ?_, fun i => ?_⟩
    · rw [k.mul w hz, kz, mul_one]
      funext i
      rw [k.shift _ ha, ka]; rfl
    · rw [f.mul w hz, Pi.mul_apply, f.shift _ ha, hc.lift, p, Finset.prod_insert ng]
    · rw [map_mul, f.mul ((h.ker hc _).mpr w) ((h.ker hc _).mpr hz),
        Pi.mul_apply, q, map_mul, map_mul, map_inv, f.shift _ ((h.ker hc _).mpr ha),
        Finset.prod_insert ng]

variable [Finite G]

private theorem twin (h : Matches e) (hc : Cover c) (v : G → Bit) :
    ∃ (f k : Row c), ∃ a ∈ c.ker, ∃ b ∈ c.ker,
      f.val (e a) = v ∧ k.val (e b) = v ∧ k.val a = 1 ∧ f.val b = 1 := by
  classical
  obtain ⟨p,sp,mp⟩ := hc.split.exists
  obtain ⟨q,⟨sq,mq⟩,n⟩ := (hc.split.and_eventually (eventually_cofinite_ne p).degreeOne).exists
  obtain ⟨a,ea⟩ := e.surjective (click p)
  obtain ⟨b,eb⟩ := e.surjective (click q)
  have ha := (h.ker hc a).mp (ea.symm ▸ sp.good.click)
  have hb := (h.ker hc b).mp (eb.symm ▸ sq.good.click)
  have any (x y : G → Bit) : ∃ f : Row c, f.val (e a) = x ∧ f.val (e b) = y := by
    obtain ⟨f,hf⟩ := interpolate {p,q} hc (by simp [sp,sq]) (by simp [mp,mq])
      (fun r => if r = p then x else y)
    exact ⟨f, by rw [ea, hf _ (by simp), ite_eq_left rfl], by rw [eb, hf _ (by simp), ite_eq_right n]⟩
  obtain ⟨f,fa,fb⟩ := any v 1
  obtain ⟨k,ka,kb⟩ := any 1 v
  exact ⟨f,k,a,ha,b,hb,fa,kb, (h.vanish hc k ha).mp ka, (h.vanish hc f hb).mp fb⟩

private theorem trace (h : Matches e) (hc : Cover c) {S : Finset G} {u : G}
    (s : ∀ g, g ∈ S ↔ IsConj g u) (v : G → Bit) :
    ∏ g ∈ S, v g = ∏ g ∈ S, v (c (e (lift c g))) := by
  obtain ⟨f,k,a,ha,b,hb,fa,kb,ka,fb⟩ := twin h hc v
  -- Partners synchronized at e stay synchronized before e
  have t := (sync h hc f k ha hb ka fb).mp (fa.trans kb.symm)
  -- Form a word applying the class sum to the first partner
  obtain ⟨z,hz,kz,p,q⟩ := sweep h hc f k ha ka S
  -- Synchronize it with the blurred second partner
  have n : (blur k S).val z = 1 := by
    funext i
    simp [right k s, kz]
  have r : f.val z = (blur k S).val b := by
    funext i
    rw [p, t, right k s]
  have m := (sync h hc f (blur k S) hz hb n fb).mpr r
  simpa only [right k s, q, kb, fa, one_mul] using congrFun m.symm 1

private theorem classes (h : Matches e) (hc : Cover c) (x : Γ) :
    IsConj (c x) (c (e x)) := by
  classical
  let := Fintype.ofFinite G
  let u := c (e x)
  let S := Finset.univ.filter fun g => IsConj g u
  have s : ∀ g, g ∈ S ↔ IsConj g u := by simp [S]
  let v (g) : Bit := if g = u then -1 else 1
  have left : ∏ g ∈ S, v g = -1 :=
    (Finset.prod_eq_single_of_mem u ((s u).mpr (IsConj.refl u))
      (fun _ _ ne => ite_eq_right ne)).trans (ite_eq_left rfl)
  by_contra n
  apply (show (-1 : Bit) ≠ 1 by decide)
  rw [← left, trace h hc s v]
  refine Finset.prod_eq_one fun g hg => ite_eq_right fun eq => ?_
  have k : e (lift c g * x⁻¹) ∈ c.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_inv, eq]
    exact mul_inv_cancel u
  have t := (h.ker hc _).mp k
  rw [MonoidHom.mem_ker, map_mul, map_inv, hc.lift] at t
  exact n ((mul_inv_eq_one.mp t) ▸ (s g).mp hg)

attribute [local instance high] IntermediateField.algebra'

public theorem Matches.inner (h : Matches e) : ∃ a, ∀ x, e x = a*x*a⁻¹ := by
  refine Conjugacy.rigid (MonoidHom.id Γ) e.toMonoidHom (fun x => ⟨x,rfl⟩) fun x =>
    Conjugacy.isConj_global x (e x) fun F => ?_
  exact classes h (c := AlgEquiv.restrictNormalHom F)
    ⟨AlgEquiv.restrictNormalHom_surjective _,
      (isOpen_discrete {1}).preimage (InfiniteGalois.restrictNormalHom_continuous F.1)⟩ x

end OAI.NumberTheory.Langlands.FundamentalCurve.Ram

end
