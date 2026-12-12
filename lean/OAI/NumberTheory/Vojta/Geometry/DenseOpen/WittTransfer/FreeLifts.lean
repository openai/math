module

public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.JetPullback
public import OAI.NumberTheory.ABC.Witt.Energy
import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.DegreeFiltration
import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.GrowthBounds
import OAI.NumberTheory.Transcendence.Shared.Smooth

/-!
# Free Witt lift on each chart

We construct the scalar lift and free Witt lifts, with uniqueness for the latter.
These lifts go directly into ultraproducts of rings; their local growth
properties (slot **energy** bound; coefficient-cost bound) are checked by
lifting through suitable **subrings**.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Jets
open Filter hiding mk
open MvPolynomial OAI.NumberTheory.ABC.Witt
open Ultrafield (mk mk_rep mk_eq_mk)
variable {k G : Type} [Field k] [Field G] [Algebra k G] {U : UltraDatum k}
variable {J : Type} {s : ℕ} {E : ExtensionDatum U G}

/-! ## Elementary ultraproduct helpers -/

section
variable {ι : Type} {u : Ultrafilter ι} {F : ι → Type} [∀ i, CommRing (F i)]

theorem mk_mule (x y : ∀ i, F i) :
    mk (u := u) (fun i => x i * y i) = mk x * mk y := map_mul mk x y
theorem mk_adde (x y : ∀ i, F i) :
    mk (u := u) (fun i => x i + y i) = mk x + mk y := map_add mk x y
theorem mk_zeroe : mk (u := u) (fun i => (0 : F i)) = 0 := map_zero mk
theorem mk_onee : mk (u := u) (fun i => (1 : F i)) = 1 := map_one mk

theorem ev_eq {x y : Ultrafield u F} : x = y ↔ ∀ᶠ i in u, x.rep i = y.rep i := by
  rw [← mk_eq_mk, mk_rep, mk_rep]

theorem ev_eq_mk {x : Ultrafield u F} {y : ∀ i, F i} :
    x = mk y ↔ ∀ᶠ i in u, x.rep i = y i := by
  rw [← mk_eq_mk, mk_rep]

theorem map_rep {R : ι → Type} [∀ i, CommRing (R i)] (f : ∀ i, F i →+* R i) (x : Ultrafield u F) :
    mk (fun i => f i (x.rep i)) = Ultrafield.map f x := by
  rw [← Ultrafield.map_mk, mk_rep]

theorem ev_add (x y : Ultrafield u F) : ∀ᶠ i in u, (x+y).rep i = x.rep i + y.rep i := by
  rw [← ev_eq_mk, mk_adde, mk_rep, mk_rep]

theorem ev_mul (x y : Ultrafield u F) : ∀ᶠ i in u, (x*y).rep i = x.rep i * y.rep i := by
  rw [← ev_eq_mk, mk_mule, mk_rep, mk_rep]

end

theorem red_ne (E : ExtensionDatum U G) {g : G} (h : g ≠ 0) :
    ∀ᶠ i in U.u, E.red i g ≠ 0 := by
  rwa [← Ultrafield.mk_ne_zero, E.mk_red, map_ne_zero]

theorem red_inv (E : ExtensionDatum U G) (g : G) :
    ∀ᶠ i in U.u, E.red i (g⁻¹) = (E.red i g)⁻¹ := by
  rw [← mk_eq_mk, E.mk_red, map_inv₀, ← E.mk_red, ← Ultrafield.mk_inv]
  rfl

abbrev WittUltraproduct (U : UltraDatum k) (s : ℕ) (R : U.I → Type) [∀ i, CommRing (R i)] :=
  Ultrafield U.u (fun i => W (U.p i) s (R i))

section
variable {R : U.I → Type} [∀ i, CommRing (R i)] [NeZero s]

abbrev drop : WittUltraproduct U s R →+* Ultrafield U.u R :=
  Ultrafield.map fun _ => W.base

theorem drop_nil [∀ i, CharP (R i) (U.p i)] :
    IsNilpotent (RingHom.ker (drop (s := s) (R := R))) := by
  have claim (n : ℕ) (x : WittUltraproduct U s R) (hx : x ∈ RingHom.ker drop ^ n) :
      ∀ᶠ i in U.u, W.Starts n (x.rep i) := by
    induction n generalizing x with
    | zero => exact .of_forall fun _ => W.starts_zero
    | succ n ih =>
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        rw [RingHom.mem_ker, drop, ← map_rep, Ultrafield.mk_eq_zero] at hb
        filter_upwards [ih a ha, hb, ev_mul a b] with i hai hbi hi
        rw [hi]; exact hai.mul (W.starts_one_iff.mpr hbi)
      · intro a b ha hb
        filter_upwards [ha, hb, ev_add a b] with i hai hbi hi
        rw [hi]; exact hai.add hbi
  refine ⟨s, eq_bot_iff.mpr fun x hx => ?_⟩
  change x = 0
  rw [← mk_zeroe, ev_eq_mk]
  exact (claim s x hx).mono fun _ hi => hi.eq_zero le_rfl

end

/-! ## Scalar lift -/

theorem scalar_lift (k : Type) [Field k] [CharZero k] (U : UltraDatum k) (s : ℕ) [NeZero s] :
    ∃ f : k →+* WittUltraproduct U s U.k', IsLift f := by
  have : Algebra.FormallySmooth ℤ ℚ := .of_isLocalization (nonZeroDivisors ℤ)
  let : Algebra ℚ k := (Rat.castHom k).toAlgebra
  have := OAI.NumberTheory.Transcendence.formallySmooth_charZero ℚ k
  have : Algebra.FormallySmooth ℤ k := .comp ℤ ℚ k
  let q := RingHom.toIntAlgHom (drop (s := s) (R := U.k'))
  have hq : Function.Surjective q := fun x => by
    refine ⟨mk fun i => W.teich (x.rep i), ?_⟩
    change drop _ = _
    rw [drop, Ultrafield.map_mk, Ultrafield.mk_eq_iff]
    exact .of_forall fun _ => W.base_teich _
  let f := U.incl.toIntAlgHom
  exact ⟨(Algebra.FormallySmooth.liftOfSurjective f q hq drop_nil).toRingHom,
    Algebra.FormallySmooth.liftOfSurjective_apply f q hq drop_nil⟩

/-! ## Formal lifting tools -/

section
variable {A T R : Type} [CommRing A] [CommRing T] [CommRing R] [Algebra k A]

def Frame (k : Type) [Field k] [Algebra k A] (x : J → A) : Prop :=
  letI := (aeval x : MvPolynomial J k →ₐ[k] A).toRingHom.toAlgebra
  Algebra.FormallyEtale (MvPolynomial J k) A

private lemma frame_lift {x : J → A} (h : Frame k x) (q : T →+* R)
    (hq : IsNilpotent (RingHom.ker q)) (f : A →+* R) (hf : ∀ a, f a ∈ q.range)
    (c : k →+* T) (y : J → T)
    (hc : ∀ a, f (algebraMap k A a) = q (c a)) (hy : ∀ j, f (x j) = q (y j)) :
    ∃ g : A →+* T, (∀ a, q (g a) = f a) ∧
      (∀ a, g (algebraMap k A a) = c a) ∧ (∀ j, g (x j) = y j) := by
  let := (aeval x : MvPolynomial J k →ₐ[k] A).toRingHom.toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial J k) A := h
  let := (eval₂Hom c y).toAlgebra
  let := (q.rangeRestrict.comp (eval₂Hom c y)).toAlgebra
  have eq : f.comp (aeval x).toRingHom = q.comp (eval₂Hom c y) := by
    refine ringHom_ext (fun a => ?_) (fun j => ?_)
    · simpa using hc a
    · simpa using hy j
  let f' : A →ₐ[MvPolynomial J k] q.range :=
    ⟨f.codRestrict _ hf, fun p => Subtype.ext (RingHom.congr_fun eq p)⟩
  let q' : T →ₐ[MvPolynomial J k] q.range := ⟨q.rangeRestrict, fun _ => rfl⟩
  have hsur : Function.Surjective q' := q.rangeRestrict_surjective
  have hk : IsNilpotent (RingHom.ker q') := by
    change IsNilpotent (RingHom.ker q.rangeRestrict)
    rwa [RingHom.ker_rangeRestrict]
  let g := Algebra.FormallySmooth.liftOfSurjective f' q' hsur hk
  have hg (p : MvPolynomial J k) : g.toRingHom (aeval x p) = eval₂Hom c y p := g.commutes p
  refine ⟨g.toRingHom, fun a => congrArg Subtype.val
    (Algebra.FormallySmooth.liftOfSurjective_apply f' q' hsur hk a), fun a => ?_, fun j => ?_⟩
  · simpa only [aeval_C, eval₂Hom_C] using hg (C a)
  · simpa using hg (X j)

lemma frame_ext {x : J → A} (h : Frame k x) (q : T →+* R)
    (hq : IsNilpotent (RingHom.ker q)) {f g : A →+* T}
    (hbase : ∀ a, q (f a) = q (g a))
    (hc : ∀ a, f (algebraMap k A a) = g (algebraMap k A a))
    (hx : ∀ j, f (x j) = g (x j)) : f = g := by
  let := (aeval x : MvPolynomial J k →ₐ[k] A).toRingHom.toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial J k) A := h
  let := (g.comp (algebraMap (MvPolynomial J k) A)).toAlgebra
  have eq : f.comp (aeval x : MvPolynomial J k →ₐ[k] A).toRingHom =
      g.comp (aeval x).toRingHom := by
    refine ringHom_ext (fun a => ?_) (fun j => ?_)
    · simpa using hc a
    · simpa using hx j
  let f' : A →ₐ[MvPolynomial J k] T := ⟨f, RingHom.congr_fun eq⟩
  let g' : A →ₐ[MvPolynomial J k] T := ⟨g, fun _ => rfl⟩
  exact congrArg AlgHom.toRingHom (Algebra.FormallyUnramified.ext' q hq f' g' hbase)

private lemma nil_comp (q : T →+* R) (hq : IsNilpotent (RingHom.ker q)) (S : Subring T) :
    IsNilpotent (RingHom.ker (q.comp S.subtype)) := by
  have le : Ideal.map S.subtype (RingHom.ker (q.comp S.subtype)) ≤ RingHom.ker q :=
    Ideal.map_le_iff_le_comap.mpr (fun _ ha => ha)
  obtain ⟨n, hn⟩ := hq
  have hn' := Ideal.pow_right_mono le (n := n)
  rw [hn, ← Ideal.map_pow] at hn'
  exact ⟨n, (Ideal.map_eq_bot_iff_of_injective S.subtype_injective).mp (eq_bot_iff.mpr hn')⟩

/-- Lift in a smaller subring; then apply uniqueness. -/
private lemma frame_mem {x : J → A} (h : Frame k x) (q : T →+* R)
    (hq : IsNilpotent (RingHom.ker q)) (S : Subring T) (f : A →+* T)
    (hf : ∀ a, ∃ t ∈ S, q t = q (f a))
    (hc : ∀ a, f (algebraMap k A a) ∈ S)
    (hx : ∀ j, f (x j) ∈ S) (a : A) : f a ∈ S := by
  let q' := q.comp S.subtype
  have hf' : ∀ b, q (f b) ∈ q'.range := fun b =>
    let ⟨t, ht, e⟩ := hf b
    ⟨⟨t, ht⟩, e⟩
  obtain ⟨g, hg, cg, xg⟩ := frame_lift h q' (nil_comp q hq S) (q.comp f) hf'
    ((f.comp (algebraMap k A)).codRestrict S hc) (fun j => ⟨_, hx j⟩)
    (fun _ => rfl) (fun _ => rfl)
  have e : S.subtype.comp g = f := frame_ext h q hq hg
    (fun b => congrArg Subtype.val (cg b)) (fun j => congrArg Subtype.val (xg j))
  rw [← e]
  exact (g a).property

end

private def xR (c : Chart k G J) (j : J) : c.R := ⟨_, c.x_mem j⟩

lemma frame_field (c : Chart k G J) : Frame k c.x := by
  let f : MvPolynomial J k →ₐ[k] c.R := aeval (xR c)
  let g : MvPolynomial J k →ₐ[k] G := aeval c.x
  let := f.toRingHom.toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial J k) c.R := c.etale
  let := g.toRingHom.toAlgebra
  have : IsScalarTower (MvPolynomial J k) c.R G :=
    .of_algebraMap_eq' <| by
      have e : g = c.R.val.comp f := by ext; simp [g, f, xR]
      exact congrArg AlgHom.toRingHom e
  have := c.frac
  have : Algebra.FormallyEtale c.R G := .of_isLocalization (nonZeroDivisors _)
  exact Algebra.FormallyEtale.comp (MvPolynomial J k) c.R G

/-! ## Free lifts -/

abbrev V (E : ExtensionDatum U G) (J : Type) (s : ℕ) := WittUltraproduct U s (Vel E J s)

/-- Teichmüller of reduced element. -/
def bt (g : G) : V E J s :=
  mk fun i => W.teich (C (E.red i g))

lemma bt_mul (a b : G) : bt (a*b) = (bt a : V E J s) * bt b := by
  have h : ∀ᶠ i in U.u, E.red i (a*b) = E.red i a * E.red i b := by
    rw [← mk_eq_mk, mk_mule, E.mk_red, E.mk_red, E.mk_red, map_mul]
  rw [bt, bt, bt, ← mk_mule, mk_eq_mk]
  exact h.mono fun _ hi => by rw [hi, map_mul, map_mul]

lemma bt_one : bt (1 : G) = (1 : V E J s) := by
  have h : ∀ᶠ i in U.u, E.red i 1 = 1 := by
    rw [← mk_eq_mk, E.mk_red, mk_onee, map_one]
  rw [bt, ← mk_onee, mk_eq_mk]
  exact h.mono fun _ hi => by rw [hi, map_one, map_one]

/-- Normalized variable Witt vector. -/
def wind (E : ExtensionDatum U G) (s : ℕ) (j : J) (i : U.I) :
    W (U.p i) s (Vel E J s i) :=
  W.mk fun l => if h : 0 < l.val then X (⟨l, h⟩, j) else 1

lemma slot_wind (E : ExtensionDatum U G) (s : ℕ) (j : J) (i : U.I) (l : Fin s) :
    (wind E s j i).slot l = if h : 0 < l.val then X (⟨l, h⟩, j) else 1 := rfl

def constIncl : WittUltraproduct U s U.k' →+* V E J s :=
  Ultrafield.map fun i => W.map (algebraMap (U.k' i) _)

def incl : G →+* Ultrafield U.u (Vel E J s) :=
  (Ultrafield.map fun _ => C).comp E.incl

lemma incl_app (g : G) : incl g = mk (u := U.u)
    (fun i => (C (E.red i g) : Vel E J s i)) := (map_rep _ _).symm

variable [NeZero s]

lemma drop_bt (g : G) : drop (bt g : V E J s) = incl g := by
  rw [bt, drop, Ultrafield.map_mk, incl_app, mk_eq_mk]
  exact .of_forall fun _ => W.base_teich _

structure Free (E : ExtensionDatum U G) (ι : k →+* WittUltraproduct U s U.k')
    (c : Chart k G J) where
  make ::
  lift : G →+* V E J s
  reduction (g : G) : drop (lift g) = incl g
  scalar (a : k) : lift (algebraMap k G a) = constIncl (ι a)
  coord (j : J) : lift (c.x j) = bt (c.x j) * mk (wind E s j)

theorem free_exists (E : ExtensionDatum U G)
    {ι : k →+* WittUltraproduct U s U.k'} (hι : IsLift ι) (c : Chart k G J) :
    Nonempty (Free E ι c) := by
  have hc (a : k) : incl (algebraMap k G a) = drop (constIncl (ι a) : V E J s) := by
    rw [incl, RingHom.comp_apply, E.commutes, ← hι]
    obtain ⟨w, hw⟩ := Ultrafield.mk_surjective (ι a)
    rw [← hw, constIncl, drop]
    simp only [Ultrafield.map_mk]
    exact mk_eq_mk.mpr (.of_forall fun _ => by rw [W.base_map]; rfl)
  have hx (j : J) : incl (c.x j) = drop (bt (c.x j) * mk (wind E s j)) := by
    have : drop (mk (wind E s j)) = 1 := by
      rw [drop, Ultrafield.map_mk, ← mk_onee, mk_eq_mk]
      exact .of_forall fun _ => by simp [W.base_apply, slot_wind]
    rw [map_mul, drop_bt, this, mul_one]
  obtain ⟨f, hf, hf', hf''⟩ := frame_lift (frame_field c) drop drop_nil incl
    (fun g => ⟨bt g, drop_bt g⟩) (constIncl.comp ι) _ hc hx
  exact ⟨⟨f, hf, hf', hf''⟩⟩

variable {ι : k →+* WittUltraproduct U s U.k'} {c : Chart k G J}

namespace Free
variable (F : Free E ι c)

lemma base (g : G) :
    ∀ᶠ i in U.u, W.base ((F.lift g).rep i) = C (E.red i g) := by
  rw [← mk_eq_mk, map_rep, ← incl_app]
  exact F.reduction g

lemma comm (a : k) :
    ∀ᶠ i in U.u, (F.lift (algebraMap k G a)).rep i =
      W.map (algebraMap (U.k' i) _) ((ι a).rep i) := by
  rw [← ev_eq_mk, map_rep]
  exact F.scalar a

def normalized : G →* V E J s where
  toFun g := bt (g⁻¹) * F.lift g
  map_mul' a b := by rw [mul_inv, bt_mul, map_mul, mul_mul_mul_comm]
  map_one' := by rw [inv_one, bt_one, map_one, one_mul]

lemma normalized_coord (j : J) :
    F.normalized (c.x j) = mk (wind E s j) := by
  change bt _ * F.lift _ = _
  rw [F.coord, ← mul_assoc, ← bt_mul, inv_mul_cancel₀ (c.x_ne j), bt_one, one_mul]

lemma bt_normalized (g : G) (h : g ≠ 0) :
    bt g * F.normalized g = F.lift g := by
  change bt g * (bt _ * F.lift _) = _
  rw [← mul_assoc, ← bt_mul, mul_inv_cancel₀ h, bt_one, one_mul]

lemma rep_normalized (g : G) :
    ∀ᶠ i in U.u, (F.normalized g).rep i =
      W.teich (C ((E.red i g)⁻¹)) * (F.lift g).rep i := by
  rw [← ev_eq_mk, mk_mule, mk_rep]
  have h : (bt (g⁻¹) : V E J s) =
      mk (fun i => W.teich (C ((E.red i g)⁻¹))) := by
    rw [bt, mk_eq_mk]
    exact (red_inv E g).mono fun _ hi => by rw [hi]
  rw [← h]; rfl

lemma base_normalized {g : G} (hg : g ≠ 0) :
    ∀ᶠ i in U.u, W.base ((F.normalized g).rep i) = 1 := by
  filter_upwards [F.rep_normalized g, red_ne E hg, F.base g] with i hi hi' hi''
  rw [hi, map_mul, W.base_teich, hi'', ← map_mul, inv_mul_cancel₀ hi', map_one]

end Free

/-! ## Energy -/

private abbrev SeqV (E : ExtensionDatum U G) (J : Type) (s : ℕ) :=
  ∀ i : U.I, W (U.p i) s (Vel E J s i)

private def energySeq : Subring (SeqV E J s) where
  carrier := {w | ∀ i, WEnergy (Ewt (U.p i)) (w i)}
  zero_mem' _ := WEnergy.zero
  one_mem' _ := WEnergy.one
  add_mem' hx hy i := (hx i).add (hy i)
  neg_mem' hx i := (hx i).neg
  mul_mem' hx hy i := (hx i).mul (hy i)

private def energyRing : Subring (V E J s) := energySeq.map mk

omit [NeZero s] in
private lemma bt_energy (g : G) : (bt g : V E J s) ∈ energyRing := by
  refine ⟨_, fun i => ?_, show mk _ = bt g from rfl⟩
  change WEnergy _ (W.teich (C _))
  rw [← W.map_teich]
  exact WEnergy.map_C

private lemma lift_energy (F : Free E ι c) (g : G) :
    F.lift g ∈ energyRing := by
  refine frame_mem (frame_field c) drop drop_nil energyRing F.lift
    (fun a => ⟨bt a, bt_energy a, (drop_bt a).trans (F.reduction a).symm⟩) ?_ ?_ g
  · intro a
    refine ⟨_, fun i => ?_, (ev_eq_mk.mpr (F.comm a)).symm⟩
    let w := W.map (algebraMap (U.k' i) (E.G' i)) ((ι a).rep i)
    change WEnergy _ (W.map C w)
    exact WEnergy.map_C
  · intro j
    rw [F.coord]
    refine mul_mem (bt_energy _) ⟨_, fun i l => ?_, rfl⟩
    rw [slot_wind]
    split
    · exact Deg.X le_rfl
    · exact Deg.one (by positivity)

omit [NeZero s] in
private lemma get_energy {w : V E J s} (hw : w ∈ energyRing) :
    ∀ᶠ i in U.u, WEnergy (Ewt (U.p i)) (w.rep i) := by
  obtain ⟨w', h, rfl⟩ := hw
  filter_upwards [Ultrafield.eventually_rep_mk U.u w'] with i hi
  rw [hi]; exact h i

lemma Free.energy_lift (F : Free E ι c) (g : G) :
    ∀ᶠ i in U.u, WEnergy (Ewt (U.p i)) ((F.lift g).rep i) :=
  get_energy (lift_energy F g)

lemma Free.energy_normalized (F : Free E ι c) (g : G) :
    ∀ᶠ i in U.u, WEnergy (Ewt (U.p i)) ((F.normalized g).rep i) :=
  get_energy (energyRing.mul_mem (bt_energy (g⁻¹)) (lift_energy F g))

/-! ## Growth -/

section
omit [NeZero s]
variable (A : Subalgebra k G)

private def boxCharge (E : ExtensionDatum U G) (t : Finset G) (i : U.I) : Charge (E.G' i) :=
  Charge.powers (E.box t i) (Submodule.subset_span (Set.mem_insert ..))

private def charge (E : ExtensionDatum U G) (t : Finset G) (i : U.I) :
    Charge (W (U.p i) s (Vel E J s i)) :=
  ((boxCharge E t i).mv _).w _ _

private lemma charge_mono {t t' : Finset G} (h : t ⊆ t') {i : U.I}
    {w : W (U.p i) s (Vel E J s i)} {d : ℕ}
    (hw : (charge E t i).ok d w) : (charge E t' i).ok d w := by
  exact fun j a => E.box_pow_mono h _ le_rfl (hw j a)

private def costSeq : Subring (SeqV E J s) where
  carrier := {w | ∃ t : Finset G, ↑t ⊆ (A : Set G) ∧ ∃ d, ∀ i, (charge E t i).ok d (w i)}
  zero_mem' := ⟨∅, by simp, 0, fun _ => Charge.zero _⟩
  one_mem' := ⟨∅, by simp, 0, fun _ => Charge.one _⟩
  neg_mem' := by
    rintro w ⟨t, ht, d, h⟩
    exact ⟨t, ht, d, fun i => (h i).neg⟩
  add_mem' := by
    classical
    rintro x y ⟨t, ht, d, hx⟩ ⟨r, hr, e, hy⟩
    refine ⟨t ∪ r, by simpa only [Finset.coe_union] using Set.union_subset ht hr,
      max d e, fun i => ?_⟩
    exact ((charge_mono Finset.subset_union_left (hx i)).mono (le_max_left ..)).add
      ((charge_mono Finset.subset_union_right (hy i)).mono (le_max_right ..))
  mul_mem' := by
    classical
    rintro x y ⟨t, ht, d, hx⟩ ⟨r, hr, e, hy⟩
    refine ⟨t ∪ r, by simpa only [Finset.coe_union] using Set.union_subset ht hr, d+e, fun i => ?_⟩
    exact (charge_mono Finset.subset_union_left (hx i)).mul
      (charge_mono Finset.subset_union_right (hy i))

private def costRing : Subring (V E J s) := (costSeq A).map mk

variable {A}

private lemma bt_cost {g : G} (hg : g ∈ A) : (bt g : V E J s) ∈ costRing A := by
  refine ⟨_, ⟨{g}, by simpa using hg, 1, fun i => ?_⟩, show mk _ = bt g from rfl⟩
  have h : (boxCharge E {g} i).ok 1 (E.red i g) := by
    change _ ∈ E.box {g} i ^ 1
    rw [pow_one]
    exact E.red_mem_box i (Finset.mem_singleton_self _)
  exact h.mv_C.teich

private lemma wind_cost (A : Subalgebra k G) (j : J) :
    mk (u := U.u) (wind E s j) ∈ costRing A := by
  refine ⟨_, ⟨∅, by simp, 0, fun i l => ?_⟩, rfl⟩
  rw [slot_wind, zero_mul]
  split
  · exact Charge.mv_X _ _
  · exact Charge.one _

private lemma scalar_cost (A : Subalgebra k G) (w : WittUltraproduct U s U.k') :
    (constIncl w : V E J s) ∈ costRing A := by
  refine ⟨_, ⟨∅, by simp, 0, fun i l => ?_⟩, map_rep _ _⟩
  rw [zero_mul, W.slot_map]
  have h (a : U.k' i) : (boxCharge E ∅ i).ok 0 (algebraMap _ _ a) := by
    change _ ∈ E.box ∅ i ^ 0
    rw [pow_zero]
    exact ⟨a, by simp [Algebra.smul_def]⟩
  exact (h _).mv_C

private lemma get_good {w : SeqV E J s} (hw : mk (u := U.u) w ∈ costRing A) :
    Good A w := by
  obtain ⟨v, ⟨t, ht, d, h⟩, hv⟩ := hw
  refine fun l => ⟨t, ht, d, (mk_eq_mk.mp hv).mono fun i hi => ?_⟩
  rintro _ ⟨a, rfl⟩
  rw [← hi]
  exact h i l a
end

private lemma cost_lift (F : Free E ι c) {g : G} (hg : g ∈ c.R) :
    F.lift g ∈ costRing c.R := by
  have hf : Frame k (xR c) := c.etale
  refine frame_mem hf drop drop_nil (costRing c.R)
    (F.lift.comp c.R.val.toRingHom) ?_ ?_ ?_ ⟨g, hg⟩
  · exact fun a => ⟨bt (a : G), bt_cost a.property, (drop_bt _).trans (F.reduction _).symm⟩
  · intro a
    change F.lift (algebraMap k G a) ∈ _
    rw [F.scalar]
    exact scalar_cost _ _
  · intro j
    change F.lift (c.x j) ∈ _
    rw [F.coord]
    exact mul_mem (bt_cost (c.x_mem j)) (wind_cost _ _)

/-- Assemble lifts with both bounds. -/
@[no_expose] def liftsOfFree {B : Type} [Fintype J] {chart : B → Chart k G J}
    (F : ∀ b, Free E ι (chart b)) : Lifts E chart ι where
  lift b := (F b).lift
  base b := (F b).base
  comm b := (F b).comm
  good b g hg := get_good (by rw [mk_rep]; exact cost_lift (F b) hg)
  log b g hg := get_good (by
    rw [← ev_eq_mk.mpr ((F b).rep_normalized g)]
    obtain ⟨u, -, hu, hui, e, rfl⟩ := hg
    rw [map_mul, map_prod]
    refine mul_mem (mul_mem (bt_cost hui) (cost_lift (F b) hu)) (prod_mem fun j _ => ?_)
    rw [map_pow, Free.normalized_coord]
    exact pow_mem (wind_cost _ _) _)

lemma liftsOfFree_lift {B : Type} [Fintype J] {chart : B → Chart k G J}
    (F : ∀ b, Free E ι (chart b)) (b : B) :
    (liftsOfFree F).lift b = (F b).lift := by unfold liftsOfFree; rfl

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Jets
