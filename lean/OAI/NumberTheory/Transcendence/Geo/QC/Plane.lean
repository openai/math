module

public import OAI.NumberTheory.Transcendence.Geo.QC.PSpace
public import OAI.NumberTheory.Transcendence.Geo.QC.LaurentCover
import OAI.NumberTheory.Transcendence.Geo.Proj.LineExtension
public import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC

/-!
# Projective-space chart sections

We get the Laurent coefficient model for line bundle twists on projective
space, by
* showing that on each chart/intersection, sections are spanned by the
  expected monomials (`Plane.span_eq`), via clearing denominators and
  polynomial generation on individual charts;
* showing that on the full intersection these monomials are linearly
  independent (`Plane.independent`), by evaluation at the universal unit
  tuple over a Laurent polynomial ring.

`Plane.cover` packages this for the abstract Čech calculation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

namespace QC

section
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Integer power in a commutative ring, with the negative powers defined
using a unit inverse (so zero on non-units). -/
def ipow (r : R) : ℤ → R
  | .ofNat n => r ^ n
  | .negSucc n => (Ring.inverse r) ^ (n+1)

@[simp] lemma ipow_nat (r : R) (n : ℕ) : ipow r n = r ^ n := rfl
@[simp] lemma ipow_zero (r : R) : ipow r 0 = 1 := pow_zero _
@[simp] lemma ipow_one (r : R) : ipow r 1 = r := pow_one _

lemma ipow_unit (u : Rˣ) (d : ℤ) : ipow (u : R) d = (↑(u ^ d) : R) := by
  cases d with
  | ofNat n => rw [Int.ofNat_eq_natCast, ipow_nat, zpow_natCast, Units.val_pow_eq_pow_val]
  | negSucc n => rw [ipow, zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, Ring.inverse_unit]


lemma ipow_add {r : R} {a b : ℤ} (h : (0 ≤ a ∧ 0 ≤ b) ∨ IsUnit r) :
    ipow r (a+b) = ipow r a * ipow r b := by
  rcases h with ⟨ha,hb⟩|⟨u,rfl⟩
  · lift a to ℕ using ha; lift b to ℕ using hb
    rw [← Int.natCast_add, ipow_nat, ipow_nat, ipow_nat, pow_add]
  · rw [ipow_unit, ipow_unit, ipow_unit, zpow_add, Units.val_mul]

lemma isUnit_ipow {r : R} (h : IsUnit r) (d : ℤ) : IsUnit (ipow r d) := by
  obtain ⟨u,rfl⟩ := h
  rw [ipow_unit]
  exact Units.isUnit _

lemma map_ipow (f : R →+* S) (r : R) (d : ℤ) (h : 0 ≤ d ∨ IsUnit r) :
    f (ipow r d) = ipow (f r) d := by
  rcases h with h|⟨u,rfl⟩
  · lift d to ℕ using h; simp
  rw [ipow_unit]
  change (↑(Units.map f.toMonoidHom (u ^ d)) : S) = ipow (↑(Units.map f.toMonoidHom u) : S) d
  rw [ipow_unit, map_zpow]


lemma ipow_unit_mul (u : Rˣ) {r : R} {d : ℤ} (h : 0 ≤ d ∨ IsUnit r) :
    ipow (u.val * r) d = (u ^ d).val * ipow r d := by
  rcases h with h|⟨v,rfl⟩
  · lift d to ℕ using h
    simp [mul_pow]
  · rw [← Units.val_mul, ipow_unit, ipow_unit, mul_zpow, Units.val_mul]

end

lemma regAt_ipow {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
    {L : LineBundle R} {x : X} {z : R.Raw} {d : ℤ} (hz : L.RegAt x z)
    (h : 0 ≤ d ∨ IsUnit (z x)) :
    (L ^ d).RegAt x (fun y => ipow (z y) d) := by
  rcases h with h|h
  · lift d to ℕ using h
    rw [zpow_natCast]
    exact hz.pow _
  apply ((hz.unitize h).zpow d).congr
  filter_upwards [hz.eventually_isUnit h] with y hy
  rw [← ipow_unit]
  have e := map_ipow (Pi.evalRingHom (fun x => R.stalk x) y) (LineBundle.unitize z).val d
    (.inr (Units.isUnit _))
  exact e.trans (congrArg (ipow · d) (LineBundle.unitize_apply hy))


variable {ι : Type} [Fintype ι]

section
variable {R S : Type*} [CommRing R] [CommRing S]

def mon (v : ι → R) (e : ι → ℤ) := ∏ i, ipow (v i) (e i)

lemma map_mon (f : R →+* S) (v : ι → R) (e : ι → ℤ)
    (h : ∀ i, 0 ≤ e i ∨ IsUnit (v i)) :
    f (mon v e) = mon (f ∘ v) e := by
  unfold mon
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => map_ipow _ _ _ (h i)

lemma mon_add (v : ι → R) (e a : ι → ℤ) (h : ∀ i, (0 ≤ e i ∧ 0 ≤ a i) ∨ IsUnit (v i)) :
    mon v (e + a) = mon v e * mon v a := by
  unfold mon
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => ipow_add (h i)

omit [Fintype ι] in
lemma prod_zpow_sum {G : Type*} [CommGroup G] (s : Finset ι) (g : G) (e : ι → ℤ) :
    ∏ i ∈ s, g ^ e i = g ^ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on <;> simp [*, zpow_add]

lemma mon_scale (u : Rˣ) (v : ι → R) {d : ℤ} (e : Exp ι d)
    (h : ∀ i, 0 ≤ e i ∨ IsUnit (v i)) :
    mon (fun i => u.val * v i) e.val = (u ^ d).val * mon v e.val := by
  have hx : (u ^ d).val = ∏ i, (u ^ e i).val := by
    rw [← Units.coe_prod, prod_zpow_sum, e.sum]
  rw [hx]
  unfold mon
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => ipow_unit_mul _ (h i)


lemma mon_single [DecidableEq ι] (v : ι → R) (i : ι) (k : ℤ) :
    mon v (Pi.single i k) = ipow (v i) k := by
  unfold mon
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _) (fun j _ h => by simp [h]),
    Pi.single_eq_same]

end

open Cech CategoryTheory Limits AlgebraicGeometry
open PSpace

namespace Plane

variable (A : Type) [CommRing A]

abbrev space (A ι : Type) [CommRing A] := Sp A ⨯ PSpace ι
abbrev coord (i : ι) := relX (Sp A) i
abbrev U (i : ι) := relChart (Sp A) i

def raw (e : ι → ℤ) : (space A ι).Raw := fun x => mon (fun i => coord A i x) e

variable {A} {s : Finset ι} {d : ℤ} {x : space A ι}

omit [Fintype ι] in
lemma unit (hx : x ∈ inter (U A) s) {i} (hi : i ∈ s) : IsUnit (coord A i x) :=
  (isUnit_relX ..).mpr ((mem_inter _).mp hx i hi)


variable (A)

lemma regAt_raw (e : ι → ℤ) {x : space A ι}
    (h : ∀ i, 0 ≤ e i ∨ IsUnit (coord A i x)) :
    (twistLine A ι ^ ∑ i, e i).RegAt x (raw A e) := by
  have eq : raw A e = ∏ i, (fun y => ipow (coord A i y) (e i) : (space A ι).Raw) := by
    funext y; rw [Finset.prod_apply]; rfl
  rw [← prod_zpow_sum, eq]
  exact LineBundle.regAt_prod fun i _ => regAt_ipow (reg_relX _ i x) (h i)

lemma regOn_raw {e : Exp ι d} (he : Exp.Allowed s e) :
    (twistLine A ι ^ d).RegOn (inter (U A) s) (raw A e.val) := by
  classical
  intro x hx
  have h := regAt_raw A e.val (x := x)
    (fun i => if hi : i ∈ s then .inr (unit hx hi) else .inl (he i hi))
  rwa [e.sum] at h

abbrev sheaf (A ι : Type) [CommRing A] (d : ℤ) :=
  (twistModule A ι d).ab

abbrev scalar (A ι : Type) [CommRing A] (d : ℤ) : (sheaf A ι d).Scalar A :=
  (twistModule A ι d).scalar (planeSections A ι)

attribute [local instance] scalar


abbrev Section (d : ℤ) (s : Finset ι) :=
  Sec (U A) (sheaf A ι d) s

/-- Monomials allowed on a chart. -/
abbrev Idx (s : Finset ι) (d : ℤ) :=
  {e : Exp ι d // Exp.Allowed s e}

def sectionMon (e : Idx s d) : Section A d s :=
  Sheets.mkSec _ _ (Sheets.RegOn.good (regOn_raw A e.prop))

lemma sectionMon_apply (e : Idx s d) (x) (h) :
    sectionMon A e x h = raw A e.val.val x := rfl

abbrev span (s : Finset ι) (d : ℤ) : Submodule A (Section A d s) :=
  Submodule.span A (Set.range (sectionMon A))

lemma mem_span (e : Idx s d) : sectionMon A e ∈ span A s d :=
  Submodule.subset_span (Set.mem_range_self e)


variable {A}

lemma raw_add (hx : x ∈ inter (U A) s)
    (e b : ι → ℤ) (he : ∀ k ∉ s, 0 ≤ e k) (hb : ∀ k ∉ s, 0 ≤ b k) :
    raw A (e + b) x = raw A e x * raw A b x :=
  mon_add _ _ _ (fun k => by
    by_cases hk : k ∈ s
    · exact .inr (unit hx hk)
    · exact .inl ⟨he k hk,hb k hk⟩)

lemma raw_inc [DecidableEq ι] (hx : x ∈ inter (U A) s) (e : Idx s d) (i : ι) :
    raw A (e.val.val + Pi.single i 1) x = raw A e.val.val x * coord A i x := by
  rw [raw_add hx _ _ e.prop (by intro k _; by_cases hk : k = i <;> simp [hk])]
  exact congrArg _ ((mon_single ..).trans (ipow_one _))

variable (A)

private lemma step {i : ι} (hi : i ∈ s) (j : ι) (e : Idx s d) :
    ∃ f : Idx s d, ∀ x (hx : x ∈ inter (U A) s),
      raw A f.val.val x = raw A e.val.val x *
        (space A ι).germOs (U A i) x ((mem_inter _).mp hx i hi) (relRatio _ i j) := by
  classical
  let b : Exp ι d := ⟨e.val.val + Pi.single j 1 - Pi.single i 1, by
    simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, Pi.single_apply, e.val.sum]⟩

  let f : Idx s d := ⟨b, fun k hk => by
    have hki : k ≠ i := fun h => hk (h ▸ hi)
    simpa [b, hki] using add_nonneg (e.prop k hk)
      (show 0 ≤ (Pi.single j 1 : ι → ℤ) k by by_cases h : k = j <;> simp [h])⟩
  have eq : f.val.val + Pi.single i 1 = e.val.val + Pi.single j 1 :=
    sub_add_cancel ..
  refine ⟨f,fun x hx => ?_⟩
  apply (unit hx hi).mul_left_inj.mp
  rw [← raw_inc hx f, eq, raw_inc hx e, mul_assoc, mul_comm _ (coord A i x),
    relX_mul_relRatio]


abbrev π (A ι : Type) [CommRing A] : space A ι ⟶ Sp A := prod.fst

/-- Underlying stalk value. -/
abbrev val {A : Type} [CommRing A] (z : Section A d s) (x) (hx : x ∈ inter (U A) s) :
    (space A ι).Os x :=
  z x ⟨hx⟩

private lemma span_chart {i : ι} (hi : i ∈ s)
    (p : MvPolynomial ι A) (e : Idx s d) :
    ∃ z ∈ span A s d, ∀ x (hx : x ∈ inter (U A) s),
      val z x hx = raw A e.val.val x *
        (space A ι).germOs (U A i) x ((mem_inter _).mp hx i hi) (chartPoly i p) := by
  induction p using MvPolynomial.induction_on generalizing e with
  | C a =>
    refine ⟨_,(span A s d).smul_mem a (mem_span A e),fun x hx => ?_⟩
    change (π A ι).spCoord a x * raw A e.val.val x = _
    rw [mul_comm]
    congr 1
    erw [Scheme.Hom.spCoord_def, Scheme.Hom.rawMap_apply, Sp.raw_eq_germ,
      Scheme.Hom.mapOs_germOs, chartPoly_C]
    exact ((space A ι).germOs_res (homOfLE le_top) x _ _).symm
  | add p q hp hq =>
    obtain ⟨z,hz,ez⟩ := hp e
    obtain ⟨w,hw,ew⟩ := hq e
    refine ⟨z+w,(span A s d).add_mem hz hw,fun x hx => ?_⟩
    change val z x hx + val w x hx = _
    rw [ez, ew, map_add, map_add, mul_add]

  | mul_X p j hp =>
    obtain ⟨f,hf⟩ := step A hi j e
    obtain ⟨z,hz,ez⟩ := hp f
    exact ⟨z,hz,fun x hx => by
      rw [ez,hf x hx,map_mul, chartPoly_X, map_mul, mul_assoc]
      exact congrArg _ (mul_comm _ _)⟩

lemma separated (ι : Type) [Finite ι] : (space A ι).IsSeparated := by
  constructor
  rw [← terminal.comp_from (π A ι)]
  infer_instance

lemma compact (ι : Type) [Finite ι] : CompactSpace (space A ι) :=
  QuasiCompact.compactSpace_of_compactSpace (π A ι)

attribute [local instance] separated compact

/-! Clear poles with a power of the product `X_s`. -/

section
variable [DecidableEq ι]

omit [Fintype ι] in
private def marker (s : Finset ι) (n : ℕ) (j : ι) : ℤ := if j ∈ s then n else 0

private lemma marker_reg (s : Finset ι) :
    (twistLine A ι ^ ∑ j, marker s 1 j).Reg (raw A (marker s 1)) :=
  fun _ => regAt_raw _ _ (fun j => .inl (by unfold marker; split <;> simp))

private lemma marker_unit (s : Finset ι) :
    (space A ι).unitOpen (raw A (marker s 1)) = inter (U A) s := by
  ext x
  simp only [SetLike.mem_coe]
  rw [(marker_reg A s).mem_unitOpen, raw, mon, IsUnit.prod_iff, mem_inter]
  constructor
  · intro h i hi
    apply (isUnit_relX ..).mp
    simpa [marker, hi] using h i (Finset.mem_univ i)
  · intro h i _
    by_cases hi : i ∈ s
    · simpa [marker, hi] using (isUnit_relX ..).mpr (h i hi)
    · simp [marker, hi]


private lemma marker_pow (s : Finset ι) (n : ℕ) (x) :
    raw A (marker s n) x = raw A (marker s 1) x ^ n := by
  unfold raw mon
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j ∈ s <;> simp [marker, h]

variable {A}

/-- Multiply by a monomial supported in `s` and extend as an ordinary
regular function over the single chart. -/
private lemma clear {i : ι} (hi : i ∈ s)
    (z : (space A ι).Raw) (hz : (twistLine A ι ^ d).RegOn (inter (U A) s) z) :
    ∃ b : ι → ℤ, ∑ j, b j = -d ∧ (∀ j ∉ s, b j = 0) ∧
      ∃ w, (space A ι).RegOn (U A i) w ∧ ∀ x ∈ inter (U A) s, w x = raw A b x * z x := by
  rw [← marker_unit] at hz
  obtain ⟨n,f,hf,ef⟩ := ((marker_reg A s).extend_simple hz).exists
  rw [marker_unit] at ef
  let k := (∑ j, marker s 1 j) * (n : ℤ) + d
  let c : ι → ℤ := Pi.single i (-k)
  have hc : ∑ j, c j = -k := by simp [c, Pi.single_apply]
  have kc (j) (hj : j ∉ s) : c j = 0 :=
    Pi.single_eq_of_ne (by rintro rfl; contradiction) _
  refine ⟨c + marker s n, ?_, fun j hj => by simp [kc j hj, marker, hj],
    raw A c * f, ?_, ?_⟩

  · simp only [Pi.add_apply, Finset.sum_add_distrib, hc]
    have : (∑ j, marker s 1 j) * (n : ℤ) = ∑ j, marker s n j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ s <;> simp [marker,hj]
    dsimp [k]; omega
  · have hf' : (twistLine A ι ^ k).Reg f := by
      rw [show k = _ + d by rfl, zpow_add, zpow_mul, zpow_natCast]; exact hf
    intro x hx
    have h : ∀ j, 0 ≤ c j ∨ IsUnit (coord A j x) := by
      intro j
      by_cases e : j = i
      · subst j; exact .inr ((isUnit_relX ..).mpr hx)
      · simp [c,e]
    have := (regAt_raw A c h).mul (hf' x)
    rw [hc, zpow_neg, inv_mul_cancel] at this
    exact this.scheme
  · intro x hx
    rw [Pi.mul_apply, ef x hx, raw_add hx c _
      (fun j hj => (kc j hj).ge) (fun j hj => by simp [marker,hj]), marker_pow A s n, mul_assoc]

end

/-- Spanning on any intersection by allowed monomials. -/
lemma span_eq (s : Finset ι) (hs : s.Nonempty) (d : ℤ) :
    span A s d = ⊤ := by
  classical
  obtain ⟨i,hi⟩ := hs
  refine top_unique fun z _ => ?_
  obtain ⟨b,hb,kb,w,hw,ew⟩ := clear (d := d) hi z.extend z.regOn_extend
  obtain ⟨a,ha⟩ := hw.exists_section
  obtain ⟨p,rfl⟩ := chartPoly_surjective i a
  have ke (j) (hj : j ∉ s) : 0 ≤ (-b) j := by simp [kb j hj]
  let e : Idx s d := ⟨⟨-b, by simp [hb]⟩,ke⟩
  obtain ⟨t,ht,et⟩ := span_chart A hi p e
  have h : t = z := by
    ext x hx
    change val t x hx.down = _
    rw [et, ha, ew x hx.down, ← mul_assoc]
    have hmul : raw A e.val.val x * raw A b x = 1 := by
      change raw A (-b) x * _ = _
      rw [← raw_add hx.down (-b) b ke (fun j hj => (kb j hj).ge), neg_add_cancel]
      simp [raw, mon]
    rw [hmul, one_mul]
    exact z.extend_of_mem hx.down
  exact h ▸ ht


def mono (e : Exp ι d) : Full (U A) (sheaf A ι d) :=
  sectionMon A ⟨e,by simp [Exp.Allowed]⟩

lemma mono_apply (e : Exp ι d) (x) (hx) :
    mono A e x hx = raw A e.val x := rfl

lemma restrict_sectionMon (e : Idx s d) :
    restrict (U A) (sheaf A ι d) s (sectionMon A e) = mono A e := rfl

variable {A} [Nonempty ι]

private lemma eval_exists {B : Type} [CommRing B] (σ : A →+* B)
    (v : ι → B) (hv : ∀ i, IsUnit (v i)) (y : Sp B) :
    ∃ x ∈ inter (U A) (Finset.univ : Finset ι),
      ∃ φ : (space A ι).Os x →+* (Sp B).Os y,
      (∀ a, Sp.raw (σ a) y = φ ((π A ι).spCoord a x)) ∧
      ∃ u : ((Sp B).Os y)ˣ, ∀ i, Sp.raw (v i) y = u.val * φ (coord A i x) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨g,hg⟩ := exists_hom_unit
    (fun i y => (Sp.regAt_raw (v i) y).line) i ((hv i).map _)
  let f := prod.lift (Sp.map σ) g
  refine ⟨f y, (mem_inter _).mpr (fun j _ => ?_), f.mapOs y, fun a => ?_,
    Units.map (Pi.evalRingHom _ y).toMonoidHom hg.unit, fun j => ?_⟩

  · have e : (prod.snd : space A ι ⟶ _) (f y) = g y := by
      rw [← Scheme.Hom.comp_apply, prod.lift_snd]
    change (prod.snd : space A ι ⟶ _) (f y) ∈ PSpace.chart j
    rw [e, hg.mem_chart]
    exact (hv j).map ((Pi.evalRingHom _ y).comp Sp.raw)
  · suffices Sp.raw (σ a) = f.rawMap ((π A ι).spCoord a) from congrFun this y
    rw [← Scheme.Hom.comp_spCoord, show f ≫ π A ι = 𝟙 _ ≫ Sp.map σ by
        rw [prod.lift_fst, Category.id_comp],
      Scheme.Hom.spCoord_comp_map, Scheme.Hom.spCoord_def]
    simp
  · have : Sp.raw (v j) = hg.unit.val * f.rawMap (coord A j) := by
      rw [prod_lift_rawMap_relX, hg.unit_mul]
    exact congrFun this y


private lemma relation {B : Type} [CommRing B] (σ : A →+* B)
    (v : ι → B) (hv : ∀ i, IsUnit (v i))
    (t : Finset (Exp ι d)) (a : Exp ι d → A)
    (h : ∑ e ∈ t, a e • mono A e = 0) :
    ∑ e ∈ t, σ (a e) * mon v e.val = 0 := by
  apply Sp.raw_injective
  rw [map_zero]
  funext y
  obtain ⟨x,hx,φ,hφ,u,hu⟩ := eval_exists σ v hv y
  let r := (Pi.evalRingHom _ y).comp Sp.raw
  let g : Full (U A) (sheaf A ι d) →+ (space A ι).Os x :=
    ⟨⟨fun z => z x ⟨hx⟩, rfl⟩, fun _ _ => rfl⟩
  change r _ = 0
  calc
    _ = (u ^ d).val * φ (g (∑ e ∈ t, a e • mono A e)) := ?_
    _ = 0 := by rw [h, map_zero, map_zero, mul_zero]
  rw [map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul, map_mon _ _ _ (fun i => .inr (hv i)),
    show r ∘ v = fun i => u.val * (φ ∘ fun j => coord A j x) i from funext hu]
  have hc i := unit hx (Finset.mem_univ i)
  rw [mon_scale u (φ ∘ (fun i => coord A i x)) e (fun i => .inr ((hc i).map φ)),
    ← map_mon φ _ _ (fun i => .inr (hc i)), mul_left_comm, show r (σ (a e)) = _ from hφ (a e),
    ← map_mul]
  rfl


variable (A)
open Multiplicative

lemma independent (d : ℤ) : LinearIndependent A (mono A : Exp ι d → _) := by
  classical
  let χ := (AddMonoidAlgebra.of A (ι → ℤ)).toHomUnits
  let δ (i : ι) := ofAdd (Pi.single i 1 : ι → ℤ)
  let v (i : ι) := (χ (δ i)).val
  have hm (e : ι → ℤ) : mon v e = AddMonoidAlgebra.single e 1 := by
    change (∏ i, ipow (χ (δ i)).val (e i)) = (χ (ofAdd e)).val
    simp only [ipow_unit, ← map_zpow, ← Units.coe_prod, ← map_prod]
    have : (∏ i, δ i ^ e i) = ofAdd e := by
      apply toAdd.injective
      ext j
      simp [δ, Finset.sum_apply, Pi.single_apply]
    rw [this]
  refine linearIndependent_iff'.mpr fun t a h e he => ?_
  have hsum := relation AddMonoidAlgebra.singleZeroRingHom v
    (fun i => (χ (δ i)).isUnit) t a h
  simp only [hm] at hsum
  change (∑ e ∈ t, AddMonoidAlgebra.single 0 (a e) *
    AddMonoidAlgebra.single e.val 1) = 0 at hsum
  have := congrArg (fun z => AddMonoidAlgebra.coeff z e.val) hsum
  simpa [AddMonoidAlgebra.single_mul_single, Finsupp.single_apply, ← Exp.ext_iff, he] using this


def basis (d : ℤ) : Module.Basis (Exp ι d) A (Full (U A) (sheaf A ι d)) :=
  .mk (independent A d) (by
    rw [← span_eq A _ Finset.univ_nonempty d]
    exact Submodule.span_mono <| by rintro _ ⟨i,rfl⟩; exact ⟨i,rfl⟩)

lemma basis_apply (e : Exp ι d) : basis A d e = mono A e := by simp [basis]

def restrictL (s : Finset ι) (d : ℤ) : Section A d s →ₗ[A] Full (U A) (sheaf A ι d) :=
  ⟨restrict (U A) (sheaf A ι d) s, fun _ _ => rfl⟩

lemma restrict_injective (s : Finset ι) (hs : s.Nonempty) (d : ℤ) :
    Injective (restrictL A s d) :=
  LinearMap.injective_of_linearIndependent (span_eq A s hs d)
    ((independent A d).comp Subtype.val Subtype.val_injective)

lemma range_restrict (s : Finset ι) (hs : s.Nonempty) (d : ℤ) :
    (restrictL A s d).range =
      Submodule.span A (basis A d '' {e | Exp.Allowed s e}) := by
  rw [← Submodule.map_top, ← span_eq A s hs d, span, Submodule.map_span]
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨e,rfl⟩,rfl⟩; exact ⟨e,e.prop,basis_apply A _⟩
  · rintro _ ⟨e,he,rfl⟩
    exact ⟨_,⟨⟨e,he⟩,rfl⟩,(basis_apply A e).symm⟩


omit [Nonempty ι] in
lemma affine_inter (s : Finset ι) (hs : s.Nonempty) : IsAffineOpen (inter (U A) s) := by
  have : Nonempty {i // i ∈ s} := hs.to_subtype
  rw [inter, Cube.opens_obj, Opposite.unop_op, iInf_subtype']
  exact IsAffineOpen.iInf fun _ => isAffineOpen_relChart ..

omit [Nonempty ι] in
lemma good (d : ℤ) : Good (U A) (sheaf A ι d) :=
  ⟨iSup_relChart _, fun s hs => ((twistLine A ι ^ d).qc).acyclicOn (affine_inter A s hs)⟩

def cover (A ι : Type) [CommRing A] [Fintype ι] [Nonempty ι] (d : ℤ) :
    LaurentCover (U A) (sheaf A ι d) A d where
  good := good A d
  inj s hs := restrict_injective A s hs d
  coeff := Finsupp.lcoeFun.comp (basis A d).repr.toLinearMap
  injective _ _ h := (basis A d).repr.injective (Finsupp.ext (congrFun h))
  mono := mono A
  coeff_mono e e' := by
    change (basis A d).repr (mono A e) e' = _
    classical
    rw [← basis_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  positive i z := by
    refine ⟨(basis A d).repr.symm (((basis A d).repr z).filter (fun e => 0 ≤ e i)),fun e => ?_⟩
    change (basis A d).repr _ e = _
    rw [LinearEquiv.apply_symm_apply, Finsupp.filter_apply]; rfl

  range_iff s hs z := by
    change z ∈ (restrictL A s d).range ↔ ∀ e, (basis A d).repr z e ≠ 0 → _
    rw [range_restrict A s hs, Module.Basis.mem_span_image]
    simp [Set.subset_def]

end Plane
end QC
end OAI.NumberTheory.Transcendence
