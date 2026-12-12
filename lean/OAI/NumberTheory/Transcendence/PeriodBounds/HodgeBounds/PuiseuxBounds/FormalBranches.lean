module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Spin
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Room
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Hold
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TorsorFibers
import OAI.NumberTheory.Transcendence.Curves.Taylor.Lift
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# Formal branches in two variables and their lines

Existence, support, transitivity and number field.
Then cut to one variable with a parameter. Independence of
allowed root on the base, room lift.

Builds on CompositeHeights.Hold (especially number field and support
along the true-variable axis), Puiseux, MarkedSystems, etc.,
and includes adaptation from Curves.Taylor.Lift.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds

open VolumeComparison MarkedSystems LaurentSeries

variable {A G : Type} [CommRing A] [Group G]
  {m : Option (Sheet A)} {C : PuncturedLineData A} {c : A} {b : A →+* qbar}
  {F : Torsor C.B G} {e : ℕ+}

section Bi

open MvPowerSeries

abbrev Ix := Bool →₀ ℕ

abbrev Bi := MvPowerSeries Bool qbar

def extend : Ix →+ (Bool → ℤ) where
  toFun i j := i j
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

lemma inj : Function.Injective extend := by
  intro i j h
  ext b
  exact Int.ofNat_inj.mp (congrFun h b)

lemma image (i : Bool → ℤ) : i ∈ Set.range extend ↔ 0 ≤ i :=
  ⟨by rintro ⟨j,rfl⟩ s; exact Int.natCast_nonneg _, fun h =>
    ⟨Finsupp.equivFunOnFinite.symm (fun j => (i j).toNat),
      funext fun j => Int.toNat_of_nonneg (h j)⟩⟩

lemma monoIx (i j) : extend i ≤ extend j ↔ i ≤ j :=
  forall_congr' fun _ => Int.ofNat_le

def sew : Bi →+* Puiseux Bool qbar :=
  (HahnSeries.embDomainRingHom extend inj monoIx).comp
    HahnSeries.toMvPowerSeries.symm.toRingHom

lemma coeff_sew (f : Bi) (i) : (sew f).coeff (extend i) = coeff i f :=
  (HahnSeries.embDomain_mk_coeff inj monoIx).trans HahnSeries.coeff_toMvPowerSeries_symm

lemma off_sew (f : Bi) {i} (h : ¬ 0 ≤ i) : (sew f).coeff i = 0 := by
  apply HahnSeries.embDomain_of_notMem_range
  exact mt (image i).mp h

lemma injective_sew : Function.Injective sew := by
  intro f g e
  ext i
  rw [← coeff_sew, ← coeff_sew, e]

lemma through (g : Puiseux Bool qbar) (h : ∀ i ∈ g.support, 0 ≤ i) :
    ∃ f, sew f = g := by
  refine ⟨fun j => g.coeff (extend j), ?_⟩
  apply HahnSeries.ext
  funext i
  by_cases k : 0 ≤ i
  · obtain ⟨j, rfl⟩ := (image i).mpr k
    exact coeff_sew _ _
  erw [off_sew _ k]
  exact (not_not.mp (mt (h _) k)).symm

def sprig : Puiseux Bool qbar := HahnSeries.single (pair 0 1) 1

lemma false_X : sew (X false) = sprig := by
  classical
  have eq : pair 0 1 = extend (Finsupp.single false 1) := by ext (_|_) <;> simp [extend,pair]
  apply HahnSeries.ext
  funext i
  rw [sprig, eq, HahnSeries.coeff_single]
  by_cases h : 0 ≤ i
  · obtain ⟨j, rfl⟩ := (image i).mpr h
    rw [coeff_sew, coeff_X, inj.eq_iff]
    split_ifs <;> rfl
  rw [off_sew _ h, ite_eq_right]
  rintro rfl
  exact h ((image _).mp ⟨_, rfl⟩)

lemma sprig_pow (n : ℕ) : sprig ^ n = HahnSeries.single (pair 0 (n : ℤ)) 1 := by
  rw [sprig, HahnSeries.single_pow, one_pow]
  apply congrArg (fun i => HahnSeries.single i (1:qbar))
  ext (_|_) <;> simp [pair]

def joint : Ideal Bi := Ideal.span (Set.range X)

abbrev down := Ideal.Quotient.mk joint

lemma down_X (j) : down (X j) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self _))

lemma joint_gx (m : Option (Sheet A)) (b : A →+* qbar) :
    ∃ g, gx m b = sew.comp g ∧ ∀ x, down (g x) = down (MvPowerSeries.C (b x)) := by
  have h := gx_motion m b
  obtain ⟨g, eq⟩ := weaves injective_sew fun x => through (gx m b x)
    (fun i hi => by rintro (_ | _); exact (h.support x i hi).2.ge; exact (h.support x i hi).1)
  rw [eq] at h
  refine ⟨g, eq, fun x => ?_⟩
  suffices X true ∣ g x - MvPowerSeries.C (b x) by
    exact sub_eq_zero.mp (by simpa [down_X] using map_dvd down this)
  classical
  rw [X_dvd_iff]
  intro i hi
  rw [map_sub, sub_eq_zero, ← coeff_sew, coeff_C]
  split
  · subst i; rw [map_zero]; exact h.coeff_zero x
  by_contra ne
  have z : i false = 0 := Int.ofNat_eq_zero.mp (h.support x _ ne).2
  exact ‹i ≠ 0› (by ext (_ | _); exact z; exact hi)

lemma room_sew (m : Option (Sheet A)) (r : Room c F e) (h : Clear C c b) :
    ∃ f : r.E →+* Bi, (sew.comp f).comp r.rail =
      Polynomial.eval₂RingHom (gx m b) sprig := by
  obtain ⟨g,eg,d⟩ := joint_gx m b
  obtain ⟨δ,hδ⟩ := r.center h
  let base := Polynomial.eval₂RingHom g (X false)
  let := base.toAlgebra
  let := r.rail.toAlgebra
  have : Algebra.Etale (Polynomial A) r.E := r.rail_etale
  have comm : (((down.comp MvPowerSeries.C).comp δ).comp r.rail) = down.comp base := by
    rw [RingHom.comp_assoc, hδ]
    refine Polynomial.ringHom_ext ?_ ?_ <;> simp [base, d, down_X]
  let q : r.E →ₐ[Polynomial A] Bi ⧸ joint :=
    { (down.comp MvPowerSeries.C).comp δ with commutes' := DFunLike.congr_fun comm }
  have : IsAdicComplete joint Bi := inferInstanceAs (IsAdicComplete (Ideal.span (Set.range X)) Bi)
  obtain ⟨f, -⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete q
  have hf : f.toRingHom.comp r.rail = base := RingHom.ext f.commutes
  refine ⟨f.toRingHom, ?_⟩
  rw [RingHom.comp_assoc, hf, eg]
  refine Polynomial.ringHom_ext ?_ ?_ <;> simp [base,false_X]

end Bi

/-- Effect of clearing the pole under an arc. Exponent independent of
the arc; zero at ordinary centers. -/
public lemma Room.sweep (r : Room c F e) (y : r.M) :
    ∃ (x : r.E) (n : ℕ), (c ∉ C.holes → n = 0) ∧
      ∀ {V : Type} [CommRing V] (g : A →+* V) (z : V) {a : r.E →+* V},
      a.comp r.rail = Polynomial.eval₂RingHom g z →
      ∀ {k : r.M →+* V}, (∀ t, k (algebraMap r.E r.M t) = a t) →
        k y * z ^ n = a x := by
  classical
  obtain ⟨x,n,e⟩ := r.clear y
  refine ⟨x, if c ∈ C.holes then n else 0, fun h => ite_eq_right h, ?_⟩
  intro V _ g z a ha k hk
  have := congrArg k e
  rw [map_mul, map_pow, hk, hk, Room.peg, ← RingHom.comp_apply, ha, notch] at this
  split <;> simpa [*] using this

public theorem voiceLaws [Puiseux.RootLaw] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    (m : Option (Sheet A)) (h : Clear C c b)
    [Finite G] (F : Torsor C.B G) (he : Pitch C c G e) :
    VoiceLaws m C c b F e := by
  obtain ⟨r⟩ := room_exists F he
  obtain ⟨f,hf⟩ := room_sew m r h
  have u : IsUnit sprig :=
    isUnit_iff_exists_inv.mpr ⟨HahnSeries.single (-(pair 0 1)) 1,
      by simp [sprig,HahnSeries.single_mul_single]⟩
  obtain ⟨k,hk,g,j⟩ := r.pass _ _ (fun _ => u) _ hf
  rw [sprig_pow] at j
  refine ⟨⟨k.comp r.take, g, j⟩, fun v => CompositeHeights.nfVoice v (gx_nf m b), ?_⟩
  intro χ v y i hi
  have mute (em : m = none) : i true = 0 := by
    subst m
    exact CompositeHeights.muteVoice v (DFunLike.congr_fun (gx_still b)) y i hi
  have := CompositeHeights.countable_cage C
  have := CompositeHeights.coreDomain Bool qbar
  obtain ⟨p, rfl⟩ := (F.unique_push (k.comp r.take) χ (C.hom_ext
    (fun a => (g a).trans (v.base a).symm) (j.trans v.line.symm))).exists
  obtain ⟨x,n,zero,w⟩ := r.sweep (r.take (F.act p⁻¹ y))
  have nn : 0 ≤ i + pair 0 (n : ℤ) := by
    by_contra neg
    have := off_sew (f x) neg
    rw [← RingHom.comp_apply, ← w _ _ hf hk, sprig_pow,
      HahnSeries.coeff_mul_single_add, mul_one] at this
    exact hi this
  exact ⟨by simpa [pair] using nn true, mute, fun h => by simpa [pair,zero h] using nn false⟩

public section

variable {K : Type} [Field K]

open PowerSeries hiding expand

lemma len_zero (u : K) : constantCoeff (PowerSeries.C u * X ^ e.val) = 0 := by
  simp [e.pos.ne']

/-- Motion cut to the line `s = u X^e`. -/
def turn (m : Option (Sheet A)) (b : A →+* K) (e : ℕ+) (u : K) : A →+* K⟦X⟧ :=
  (spin_exists m b (len_zero (e := e) u)).choose

lemma turn_spec (m : Option (Sheet A)) (b : A →+* K) (e : ℕ+) (u : K) :
    Spin m b (PowerSeries.C u * X ^ e.val) (turn m b e u) :=
  (spin_exists m b (len_zero u)).choose_spec

/-- Prescription on the base. -/
structure Thread (m : Option (Sheet A)) (C : PuncturedLineData A) (c : A) (b : A →+* K)
    (e : ℕ+) (u : K) (p : C.B →+* K⸨X⸩) : Prop where
  base (a : A) : p (algebraMap A C.B a) = ladle (turn m b e u a)
  line : p C.w = ladle (turn m b e u c) + HahnSeries.single (e.val : ℤ) 1

/-- Strand on a cover. -/
abbrev Strand (m : Option (Sheet A)) {C : PuncturedLineData A} (c : A) (b : A →+* K)
    (e : ℕ+) (u : K) (F : Torsor C.B G) (p : F →+* K⸨X⸩) : Prop :=
  Thread m C c b e u (p.comp (algebraMap C.B F))

variable {β : A →+* K} {u : K}

lemma Thread.unique {p q} (h : Thread m C c β e u p) (k : Thread m C c β e u q) :
    p = q :=
  C.hom_ext (fun a => (h.base a).trans (k.base a).symm) (h.line.trans k.line.symm)

lemma Thread.expand {p} (h : Thread m C c β e u p) (n : ℕ+) :
    Thread m C c β (e*n) u ((expand n).toRingHom.comp p) := by
  have nat := (turn_spec m β e u).natural (RingHom.id K)
    (PowerSeries.expand n.val n.pos.ne').toRingHom
    (fun _ => expand_C ..) (fun _ => constantCoeff_expand ..)
  simp only [RingHom.id_comp, map_mul, map_pow, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, PowerSeries.expand_C, expand_X, ← pow_mul, mul_comm n.val e.val] at nat
  have t a : LaurentSeries.expand n (ladle (turn m β e u a)) = ladle (turn m β (e*n) u a) := by
    rw [← nat.unique (turn_spec m β (e*n) u)]
    exact expand_coe ..
  refine ⟨fun a => ?_, ?_⟩
  · rw [RingHom.comp_apply,h.base]; exact t a
  rw [RingHom.comp_apply,h.line,map_add]
  congr 1
  · exact t c
  · exact (expand_single ..).trans (by simp [mul_comm])

lemma Strand.transitive [Algebra ℚ A] [Algebra.Smooth ℚ A]
    {p q} (h : Strand m c β e u F p) (k : Strand m c β e u F q) :
    ∃ g, F.push g p = q := by
  have := CompositeHeights.countable_cage C
  exact (F.unique_push p q (Thread.unique h k)).exists

lemma ladle_pow (e : ℕ+) :
    ladle (R := K) X ^ e.val = HahnSeries.single (e.val : ℤ) 1 := by
  simp [ladle_X,HahnSeries.single_pow]

lemma IsVoice.strand {L : Type} [NormedField L]
    {χ} (h : IsVoice m C c b F e χ) (σ : qbar →+* L) (u : Lˣ) :
    Strand m c (σ.comp b) e (u:L) F ((bias σ e u).comp χ) := by
  have hz : ladle (PowerSeries.C (u:L) * X ^ e.val) = HahnSeries.single (e.val:ℤ) (u:L) := by
    simp [ladle_pow,ladle_C,HahnSeries.single_mul_single]
  have eq a := DFunLike.congr_fun
    ((gx_motion m b).bias_eq σ e u hz (turn_spec ..)) a
  simp only [RingHom.comp_apply] at eq
  exact ⟨fun a => by simp [h.base, eq],
    by simp [h.line,eq,bias_single,grain,pair]⟩

namespace Room

/-- Arc at a given center. -/
structure ShearCalibration (m : Option (Sheet A)) (b : A →+* qbar)
    (r : Room c F e) (σ : qbar →+* K) (u : K) where
  δ : r.E →+* qbar
  centered : r.Over b δ
  arc : r.E →+* K⟦X⟧
  co (y : r.E) : constantCoeff (arc y) = σ (δ y)
  stem : arc.comp r.rail = Polynomial.eval₂RingHom (turn m (σ.comp b) e u) X
  k : r.M →+* K⸨X⸩
  lift (y : r.E) : k (algebraMap r.E r.M y) = ladle (arc y)
  cut : Strand m c (σ.comp b) e u F (k.comp r.take)

lemma ladle_arc {σ : qbar →+* K} {r : Room c F e} {arc : r.E →+* K⟦X⟧}
    (stem : arc.comp r.rail = Polynomial.eval₂RingHom (turn m (σ.comp b) e u) X) :
    (ladle.comp arc).comp r.rail =
      Polynomial.eval₂RingHom (ladle.comp (turn m (σ.comp b) e u)) (ladle X) := by
  rw [RingHom.comp_assoc, stem]
  refine Polynomial.ringHom_ext ?_ ?_ <;> simp

lemma bow (m : Option (Sheet A)) (r : Room c F e) (h : Clear C c b)
    (σ : qbar →+* K) (u : K) :
    Nonempty (ShearCalibration m b r σ u) := by
  obtain ⟨δ,hδ⟩ := r.center h
  let := r.rail.toAlgebra
  have : Algebra.Etale (Polynomial A) r.E := r.rail_etale
  let base := Polynomial.eval₂RingHom (turn m (σ.comp b) e u) X
  have eq : constantCoeff.comp base = (σ.comp δ).comp r.rail := by
    rw [RingHom.comp_assoc,hδ]
    refine Polynomial.ringHom_ext ?_ ?_ <;> simp [base,(turn_spec ..).const]
  obtain ⟨a,ha,co⟩ := Curves.Taylor.exists_lift base (σ.comp δ) (DFunLike.congr_fun eq)
  have stem : a.comp r.rail = base := RingHom.ext ha
  have unit : IsUnit (ladle (R := K) X) := by simp [ladle_X,isUnit_iff_ne_zero]
  obtain ⟨k,hk,g,j⟩ := r.pass _ _ (fun _ => unit) _ (ladle_arc stem)
  rw [ladle_pow] at j
  exact ⟨⟨δ,hδ,a,co,stem,k,hk,g,j⟩⟩

end Room
end

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds
