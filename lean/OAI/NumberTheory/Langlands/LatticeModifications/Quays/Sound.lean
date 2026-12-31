module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quays.Fair
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import OAI.NumberTheory.Langlands.LatticeModifications.Quays.Mimic

/-!
For ultrafilter mimicking a spectral point of the perfected affinoid,
a valuation extension representing that point: classical (integral)
sequences modulo norm-vanishing, reducing to ordinary ultrapower
of the residue field.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Quays
open _root_.CategoryTheory AG Wall Shape _root_.OAI.NumberTheory.Langlands.Witt Gauge

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
  {Y : Wall.Deck O σ} {D : Setting R} {r : Reading D O}
  {F : FieldOver R.toGround} {C : Scene S F} {Q : Osc F}
  {V E : R.Alg}

variable {I : Type} (u : Ultrafilter I)

open Filter

abbrev Surf (I : Type) (V : R.Alg) : R.Alg := CommAlgCat.of R.k (I → V)

def proj (V : R.Alg) (i : I) : Surf I V ⟶ V :=
  CommAlgCat.ofHom (Pi.evalAlgHom R.k _ i)

def foam (f : V ⟶ E) : Surf I V ⟶ Surf I E :=
  CommAlgCat.ofHom (AlgHom.pi fun i => (proj V i ≫ f).hom)

def shore (f : I → (V ⟶ E)) : V ⟶ Surf I E :=
  CommAlgCat.ofHom (AlgHom.pi fun i => (f i).hom)

variable (V) in
def haze : Ideal (Surf I V) where
  carrier := {p | ∀ᶠ i in (u : Filter I), p i = 0}
  zero_mem' := .of_forall fun _ => rfl
  add_mem' {a b} ha hb := (ha.and hb).mono fun i h => show a i + b i = _ by rw [h.1,h.2,add_zero]
  smul_mem' c a ha := ha.mono fun i hi => show c i * a i = _ by rw [hi,mul_zero]

variable (R) in
abbrev Sand : R.Alg := CommAlgCat.of R.k (Surf I R.home ⧸ haze R.home u)

def spec : Surf I R.home ⟶ Sand R u :=
  CommAlgCat.ofHom (Ideal.Quotient.mkₐ R.k _)

lemma spec_iff (p : Surf I R.home) :
    spec u p = 0 ↔ ∀ᶠ i in (u : Filter I), p i = 0 := Ideal.Quotient.eq_zero_iff_mem

lemma spec_surj : Function.Surjective (spec u (R := R)) := Ideal.Quotient.mk_surjective

lemma field_sand : IsField (Sand R u) := by
  refine ⟨⟨spec u 1,0,fun h => ?_⟩, mul_comm, ?_⟩
  · obtain ⟨i,hi⟩ := ((spec_iff u _).mp h).exists
    exact one_ne_zero (α := R.k) hi
  · intro p h
    obtain ⟨p,rfl⟩ := spec_surj u p
    rw [ne_eq,spec_iff] at h
    have hp : ∀ᶠ i in (u : Filter I), p i ≠ 0 := Ultrafilter.compl_mem_iff_notMem.mpr h
    let q : Surf I R.home := fun i => (p i : R.k)⁻¹
    refine ⟨spec u q, ?_⟩
    rw [← map_mul,← sub_eq_zero]
    rw [← map_one (ConcreteCategory.hom (spec u (R := R)))]
    rw [← map_sub,spec_iff]
    exact hp.mono fun i hi => sub_eq_zero.mpr (mul_inv_cancel₀ hi)

variable (F) in
def thin : Ideal (Surf I F.ring) where
  carrier := {p | ∀ c : ℝ, 0 < c → ∀ᶠ i in (u : Filter I), ‖(p i).val‖ < c}
  zero_mem' c hc := .of_forall fun _ => (norm_zero (E := F.K)).trans_lt hc
  add_mem' {a b} ha hb c hc := ((ha c hc).and (hb c hc)).mono fun i h =>
    (IsUltrametricDist.norm_add_le_max (a i).val (b i).val).trans_lt (max_lt h.1 h.2)
  smul_mem' p a ha c hc := (ha c hc).mono fun i h =>
    show ‖(p i).val * (a i).val‖ < _ by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (p i).property).trans_lt h

lemma thin_mem (p : Surf I F.ring) :
    p ∈ thin F u ↔ ∀ c : ℝ, 0 < c → ∀ᶠ i in (u : Filter I), ‖(p i).val‖ < c := Iff.rfl

lemma thin_not (p : Surf I F.ring) :
    p ∉ thin F u ↔ ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in (u : Filter I), c ≤ ‖(p i).val‖ := by
  rw [thin_mem]
  simp only [not_forall,exists_prop]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  simp_rw [← not_lt]
  exact Ultrafilter.compl_mem_iff_notMem.symm

instance : (thin F u).IsPrime where
  ne_top' := by
    rw [Ne,Ideal.eq_top_iff_one]
    exact (thin_not u _).mpr ⟨1,one_pos,.of_forall fun i => norm_one (α := F.K) |>.ge⟩
  mem_or_mem' {x y} := by
    contrapose!
    rintro ⟨hx,hy⟩
    obtain ⟨a,ha,ha'⟩ := (thin_not u _).mp hx
    obtain ⟨b,hb,hb'⟩ := (thin_not u _).mp hy
    exact (thin_not u _).mpr ⟨_,mul_pos ha hb,
      (ha'.and hb').mono fun i h =>
        show _ ≤ ‖(x i).val * (y i).val‖ by
          rw [norm_mul]
          exact mul_le_mul h.1 h.2 hb.le (norm_nonneg _)⟩

variable (F) in
abbrev Basin := CommAlgCat.of R.k (Surf I F.ring ⧸ thin F u)

def soft : Surf I F.ring ⟶ Basin F u := CommAlgCat.ofHom (Ideal.Quotient.mkₐ R.k _)

lemma soft_surj : Function.Surjective (soft u (F := F)) := Ideal.Quotient.mk_surjective

lemma soft_zero (p : Surf I F.ring) :
    soft u p = 0 ↔ p ∈ thin F u := Ideal.Quotient.eq_zero_iff_mem

lemma soft_dvd {p q : Surf I F.ring}
    (h : ∀ᶠ i in (u : Filter I), ‖(q i).val‖ ≤ ‖(p i).val‖) :
    soft u p ∣ soft u q := by
  classical
  have k (i : I) (e : ‖(q i).val‖ ≤ ‖(p i).val‖) : ∃ a, q i = p i * a := by
    by_cases hi : (p i).val = 0
    · exact ⟨0,by rw [mul_zero]; exact Subtype.ext (by simpa [hi] using e)⟩
    exact ⟨⟨(q i).val / (p i).val, show ‖(q i).val / _‖ ≤ 1 by
      rwa [norm_div,div_le_one (norm_pos_iff.mpr hi)]⟩,
      Subtype.ext (mul_div_cancel₀ _ hi).symm⟩
  choose! a ha using k
  refine ⟨soft u a,?_⟩
  rw [← map_mul,← sub_eq_zero,← map_sub,soft_zero,thin_mem]
  intro c hc
  exact h.mono fun i hi =>
    show ‖(q i - p i * a i).val‖ < _ by rw [ha i hi,sub_self]; simpa

lemma soft_total (p q : Basin F u) : p ∣ q ∨ q ∣ p := by
  obtain ⟨p,rfl⟩ := soft_surj u p
  obtain ⟨q,rfl⟩ := soft_surj u q
  by_cases h : ∀ᶠ i in (u : Filter I), ‖(q i).val‖ ≤ ‖(p i).val‖
  · exact .inl (soft_dvd u h)
  · have h : ∀ᶠ i in (u : Filter I), ¬ ‖(q i).val‖ ≤ ‖(p i).val‖ :=
      Ultrafilter.compl_mem_iff_notMem.mpr h
    exact .inr (soft_dvd u (h.mono fun _ hi => le_of_not_ge hi))

lemma soft_only {p q : Surf I F.ring} (h : soft u p ∣ soft u q)
    (hq : q ∉ thin F u) :
    ∀ᶠ i in (u : Filter I), ‖(q i).val‖ ≤ ‖(p i).val‖ := by
  obtain ⟨c,hc,hq⟩ := (thin_not u _).mp hq
  obtain ⟨a,h⟩ := h
  obtain ⟨a,rfl⟩ := soft_surj u a
  rw [← map_mul,← sub_eq_zero,← map_sub,soft_zero,thin_mem] at h
  filter_upwards [hq,h c hc] with i low high
  have high' : ‖(q i).val - (p i).val * (a i).val‖ < c := high
  have k := IsUltrametricDist.norm_add_le_max
    ((q i).val - (p i).val * (a i).val) ((p i).val * (a i).val)
  rw [sub_add_cancel,le_max_iff] at k
  refine (k.resolve_left ((high'.trans_le low).not_ge)).trans ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (a i).property

def brine : Basin F u ⟶ Sand R u :=
  CommAlgCat.ofHom <| Ideal.Quotient.liftₐ _ (foam F.red ≫ spec u).hom fun _ hp =>
    (spec_iff u _).mpr
      (((thin_mem u _).mp hp _ one_pos).mono fun _ hi => F.residue_eq_zero.mpr hi)

lemma soft_brine : (soft u ≫ brine u : Surf I F.ring ⟶ _) = foam F.red ≫ spec u := by
  ext; rfl

lemma brine_surj : Function.Surjective (brine u (F := F)) := by
  intro p
  obtain ⟨p,rfl⟩ := spec_surj u p
  let a : Surf I F.ring := fun i => algebraMap R.k F.ring (p i)
  refine ⟨soft u a, ?_⟩
  rw [← ConcreteCategory.comp_apply,soft_brine,ConcreteCategory.comp_apply]
  have : foam F.red a = p := funext fun i => (F.red.hom.commutes (p i)).trans (by rfl)
  rw [this]

end OAI.NumberTheory.Langlands.LatticeModifications.Quays

namespace OAI.NumberTheory.Langlands.LatticeModifications.Quays

open AlgebraicGeometry.Langlands
open _root_.CategoryTheory AG Wall Shape _root_.OAI.NumberTheory.Langlands.Witt Gauge

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
  {Y : Wall.Deck O σ} {D : Setting R} {r : Reading D O}
  {F : FieldOver R.toGround} {C : Scene S F} {Q : Osc F}
  {V E : R.Alg}

variable {I : Type} (u : Ultrafilter I)

variable {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

theorem surf_perf [PerfectRing V R.p] : PerfectRing (Surf I V) R.p where
  bijective_frobenius := by
    have b : Function.Bijective (fun a : V => a ^ R.p) := PerfectRing.bijective_frobenius
    refine ⟨fun x y he => funext fun i => b.1 (congrFun he i),fun y => ?_⟩
    choose f hf using fun i => b.2 (y i)
    exact ⟨f,funext hf⟩

lemma pour_perf [PerfectRing V R.p] [IsDomain E] (f : Surf I V ⟶ E)
    (hf : Function.Surjective f) : PerfectRing E R.p := by
  let : CharP E R.p := charP_of_injective_algebraMap (algebraMap R.k E).injective _
  let : PerfectRing (Surf I V) R.p := surf_perf
  refine PerfectRing.ofSurjective _ _ (fun a => ?_)
  obtain ⟨b,rfl⟩ := hf a
  obtain ⟨c,rfl⟩ := (PerfectRing.bijective_frobenius (p := R.p)).2 b
  exact ⟨f c, (map_pow f.hom _ _).symm⟩

open Filter

variable (z : I → (A →ₐ[F.K] F.K))

def rain : (F.perf A).ball →+* Surf I F.ring :=
  RingHom.pi (fun i => (F.eval (z i)).ball)

variable (x : Berk (Ban F.K A))
  (hx : ∀ a b, 0 < x b → x a ≤ x b →
    ∀ᶠ i in (u : Filter I), ‖Ban.eval (z i) a‖ ≤ ‖Ban.eval (z i) b‖)
include hx

omit [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A] in
lemma strict {a b} (h : x a < x b) :
    ∀ᶠ i in (u : Filter I), ‖Ban.eval (z i) a‖ < ‖Ban.eval (z i) b‖ := by
  have p : 0 < x b := (apply_nonneg ..).trans_lt h
  obtain ⟨c,hc,hcb⟩ := NormedField.exists_norm_lt F.K p
  let C : Ban F.K A := algebraMap F.K _ c
  have le := hx C b p (by rw [Berk.apply_algebraMap]; exact hcb.le)
  obtain ⟨d,hd,hd'⟩ := NormedField.exists_norm_lt_one F.K
  let D : Ban F.K A := algebraMap F.K _ d
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hd ((div_lt_one p).mpr h)
  rw [div_pow, div_lt_iff₀ (pow_pos p _)] at hn
  have pow := hx (a^n) (D*b^n)
    (by rw [map_mul,map_pow,Berk.apply_algebraMap]; exact mul_pos hd (pow_pos p _))
    (by simpa only [D,map_mul,map_pow,Berk.apply_algebraMap] using hn.le)
  filter_upwards [le,pow] with i hi hn
  rw [AlgHom.commutes, Algebra.algebraMap_self_apply] at hi
  rw [map_mul,map_pow,map_pow,norm_mul,norm_pow,norm_pow,
      AlgHom.commutes,Algebra.algebraMap_self_apply] at hn
  by_contra! he
  exact (mul_lt_of_lt_one_left (pow_pos (hc.trans_le hi) n) hd').not_ge
    ((pow_le_pow_left₀ (norm_nonneg _) he _).trans hn)

lemma dry (a : (F.perf A).ball) :
    rain z a ∈ thin F u ↔ x a.val = 0 := by
  rw [thin_mem]
  constructor
  · intro h
    by_contra ha
    have p := lt_of_le_of_ne (apply_nonneg ..) (Ne.symm ha)
    obtain ⟨c,hc,hca⟩ := NormedField.exists_norm_lt F.K p
    let C : Ban F.K A := algebraMap F.K _ c
    obtain ⟨i,hi,k⟩ := ((h _ hc).and (hx C a.val p (by rw [Berk.apply_algebraMap]; exact hca.le))).exists
    rw [AlgHom.commutes,Algebra.algebraMap_self_apply] at k
    exact hi.not_ge k
  · intro h c hc
    obtain ⟨d,hd,hdc⟩ := NormedField.exists_norm_lt F.K hc
    have p : 0 < x (algebraMap F.K _ d) := by rw [Berk.apply_algebraMap]; exact hd
    exact (hx a.val _ p (by rw [h]; exact p.le)).mono fun _ hi =>
      hi.trans_lt (by rwa [AlgHom.commutes,Algebra.algebraMap_self_apply])

def sounding
    (hx : ∀ a b, 0 < x b → x a ≤ x b →
      ∀ᶠ i in (u : Filter I), ‖Ban.eval (z i) a‖ ≤ ‖Ban.eval (z i) b‖) :
    Sea (F.perf A) x where
  V := Basin F u
  E := Sand R u
  dom := by unfold Basin; infer_instance
  val := soft_total u
  fld := field_sand u
  perfect := by
    let : IsDomain (Basin F u) := by unfold Basin; infer_instance
    exact pour_perf (soft u) (soft_surj u)
  residue_perfect := by
    let : IsDomain (Sand R u) := (field_sand u).isDomain
    exact pour_perf (spec u) (spec_surj u)
  ρ := brine u
  surj := brine_surj u
  k := shore (fun _ => 𝟙 _) ≫ soft u
  φ := (soft u).hom.toRingHom.comp (rain z)
  const c := by
    refine congrArg (soft u) (funext fun i => ?_)
    apply Subtype.ext
    exact (F.eval (z i)).app.commutes c
  cmp a b := by
    constructor
    · intro h
      by_contra! k
      have p := (apply_nonneg ..).trans_lt k
      have le := soft_only u (p := rain z a) (q := rain z b) h
        (by rw [dry u z x hx]; exact p.ne')
      obtain ⟨i,hi,k⟩ := (le.and (strict u z x hx k)).exists
      exact k.not_ge hi
    · intro h
      by_cases ha : 0 < x a.val
      · exact soft_dvd u (p := rain z a) (q := rain z b) (hx b.val a.val ha h)
      · have t : soft u (rain z b) = 0 := by
          rw [soft_zero,dry u z x hx]
          exact le_antisymm (h.trans (le_of_not_gt ha)) (apply_nonneg ..)
        change _ ∣ soft u (rain z b)
        rw [t]
        exact dvd_zero _

end OAI.NumberTheory.Langlands.LatticeModifications.Quays
