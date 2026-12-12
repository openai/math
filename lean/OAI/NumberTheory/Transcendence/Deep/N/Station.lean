module

public import OAI.NumberTheory.Transcendence.Deep.N.Eval
public import OAI.NumberTheory.Transcendence.Deep.N.Cloud
import OAI.NumberTheory.Transcendence.Deep.N.Approx
import OAI.NumberTheory.Transcendence.Deep.Vertical.Generic
import Mathlib.RingTheory.Artinian.Ring

/-!
# Window estimates at configurations of sheets

Final local estimates of §N in a form tailored to the use in §B.

* Input: events with sheet, auxiliary sheet, root choices and shifts.
* Output: `Cloud.Fair` and `Cloud.Traces` estimates.

The key hypothesis `joint` is that the sheet assigned to an event
carries precisely the information of the auxiliary sheet together
with the root choices to the prescribed depth.

Proof: reduce to field estimates with Galois symmetry. Identify the
field of a sheet by its stabilizer. The field of the auxiliary sheet
has degree ≤ b^m. Apply a ladder rising from depth Dm to (D+1)m.
On any one sheet this gives the approximation of each shift to
bounded accuracy, simultaneously at all events carrying that sheet.
Galois transport handles the entire orbit; paste via CRT for the sheet
algebra. Similarly for lifts. Control traces by summing orbitwise; here
we need only one event per orbit.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.N
open IntermediateField Polynomial Module
open Ultrametric
open scoped Ultrametric.SubfieldInstances

variable {p l : ℕ} [Fact p.Prime]

local notation "K" => PX.K p
local notation "Ω" => PX.C p
local notation "IF" => IntermediateField K Ω
local notation "G" => PX.localGal p

open Curves

variable {L : Line ℚ} {A A₀ : Cover L} {W : Window p l} {I : Type}

local notation "H" => PX.H p
local notation "Sheet" B:arg => (PX.H p B →ₐ[PX.K p] PX.C p)

@[expose] public section

structure Family (W : Window p l) (A : Cover L) (I : Type) where
  Event : Type 1
  w : Event → Pair p
  sheet : Event → Sheet A
  shift : Event → I → W.R

namespace Family

abbrev cloud (S : Family W A I) : Cloud p l A I where
  R := W.R
  Event := S.Event
  ev ω := W.ev (S.w ω) (S.sheet ω).toRingHom
  shift := S.shift
  nil ω := by rw [W.ev_X]; exact W.t_nil _
  norm_eps ω := by rw [W.ev_X]; exact W.norm_t _
  norm_scalar ω x := by
    rw [W.ev_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes, W.norm_φ]

structure Good (S : Family W A I) (J m : ℕ) (M : ℝ)
    (aux : S.Event → Sheet A₀) : Prop where
  onto : Function.Surjective S.sheet
  joint (ω ω') :
    S.sheet ω = S.sheet ω' ↔ aux ω = aux ω' ∧ (S.w ω).Near (S.w ω') (J*m)
  gal (ω) (g : G) :
    ∃ ω', S.w ω' = (S.w ω).turn g ∧
      S.sheet ω' = g.val.toAlgHom.comp (S.sheet ω) ∧
      aux ω' = g.val.toAlgHom.comp (aux ω) ∧
      S.shift ω' = W.act g ∘ S.shift ω
  bound (ω i) : ‖S.shift ω i‖ ≤ M * p^m
  lip {ω ω'} : aux ω = aux ω' →
    ∀ n ≤ m, (S.w ω).Near (S.w ω') n →
      ∀ i, ‖S.shift ω i - S.shift ω' i‖ ≤ M * p^m * δ p n

end Family

variable (p) in
def Scale (b J : ℕ) : Prop :=
  ∀ {l} (W : Window p l) (d : ℕ) (M : ℝ), 1 ≤ M →
    ∃ c : ℕ, ∀ {L : Line ℚ} {A A₀ : Cover L} {I : Type}
      (S : Family W A I) {m} (aux : S.Event → Sheet A₀),
      S.Good J m M aux → 0 < m → A.deg ≤ d^m → A₀.deg ≤ b^m →
      S.cloud.Fair m c ∧ S.cloud.Traces c

end

/-! ## Splitting the generic sheet algebra -/

variable (p A) in
structure Split where
  ι : Type
  [finite : Finite ι]
  E : ι → IF
  e : H A ≃ₐ[K] ∀ i, E i
  all (a : Sheet A) : ∃ i, ∃ σ : E i →ₐ[K] Ω, ∀ x, σ (e x i) = a x

attribute [local instance] Split.finite

lemma reduced : IsReduced (H A) :=
  ⟨fun x hx => PX.ext_H p A (fun a => by rw [map_zero]; exact (hx.map a).eq_zero)⟩

lemma embeds {F : Type} [Field F] [Algebra K F] [Algebra.IsAlgebraic K F] :
    ∃ E : IF, Nonempty (F ≃ₐ[K] E) :=
  let f : F →ₐ[K] Ω := IsAlgClosed.lift
  ⟨f.fieldRange, ⟨.ofInjectiveField f⟩⟩

attribute [local instance] Ideal.Quotient.field in
lemma split_exists : Nonempty (Split p A) := by
  have : IsReduced (H A) := reduced
  have := IsArtinianRing.of_finite K (H A)
  choose E f using fun i : MaximalSpectrum (H A) => embeds (p := p) (F := H A ⧸ i.asIdeal)
  let F i := (f i).some
  refine ⟨{
    ι := MaximalSpectrum (H A)
    E := E
    e := ((IsArtinianRing.equivPi (H A)).restrictScalars K).trans
      (AlgEquiv.piCongrRight F)
    all := ?_
  }⟩
  intro a
  have := RingHom.ker_isPrime a
  let i : MaximalSpectrum (H A) := ⟨RingHom.ker a, IsArtinianRing.isMaximal_of_isPrime _⟩
  let g := Ideal.Quotient.liftₐ i.asIdeal a (fun _ h => h)
  refine ⟨i,g.comp (F i).symm.toAlgHom, fun x => ?_⟩
  change g ((F i).symm (F i (IsArtinianRing.equivPi _ x i))) = _
  rw [AlgEquiv.symm_apply_apply,IsArtinianRing.equivPi_apply]
  rfl

namespace Split
variable (F : Split p A)

def q (i : F.ι) : H A →ₐ[K] F.E i :=
  (Pi.evalAlgHom _ _ i).comp F.e.toAlgHom

lemma surj (i) : Function.Surjective (F.q i) := by
  classical
  exact fun x => ⟨F.e.symm (Pi.single i x), by
    change F.e (F.e.symm _) i = x
    simp⟩

local instance fd (i) : FiniteDimensional K (F.E i) :=
  Module.Finite.of_surjective (F.q i).toLinearMap (F.surj i)

lemma degree (i) : finrank K (F.E i) ≤ A.deg := by
  rw [← PX.finrank_H p A]
  exact LinearMap.finrank_le_finrank_of_surjective (f := (F.q i).toLinearMap) (F.surj i)

lemma ext {x y} (h : ∀ i, F.q i x = F.q i y) : x = y :=
  F.e.injective (funext h)

def sheet (i : F.ι) : Sheet A := (F.E i).val.comp (F.q i)

lemma orbit (a : Sheet A) : ∃ i, ∃ g : G,
    g.val.toAlgHom.comp a = F.sheet i := by
  obtain ⟨i,σ,h⟩ := F.all a
  obtain ⟨g,hg⟩ := conjugate σ (F.E i).val
  exact ⟨i,g, AlgHom.ext (fun x => (congrArg g.val (h x).symm).trans (hg _))⟩

lemma paste (y : ∀ i, Polynomial (F.E i)) :
    ∃ z : Polynomial (H A), ∀ i, z.map (F.q i).toRingHom = y i := by
  obtain ⟨x,hx⟩ := (Polynomial.piEquiv (fun i => (F.E i : Type))).surjective y
  obtain ⟨z,rfl⟩ := (Polynomial.map_surjective F.e.toAlgHom.toRingHom F.e.surjective) x
  exact ⟨z, fun i => by
    rw [← hx]
    change _ = Polynomial.map (Pi.evalRingHom (fun i => (F.E i : Type)) i)
      (z.map F.e.toAlgHom.toRingHom)
    rw [Polynomial.map_map]; rfl⟩

lemma trace [Fintype F.ι] (x : H A) :
    Algebra.trace K _ x = ∑ i, Algebra.trace K _ (F.q i x) := by
  classical
  let includeOne (i) := F.e.symm.toLinearEquiv.toLinearMap.comp
    (LinearMap.single K (fun i => (F.E i : Type)) i)
  have re (y) : y = ∑ i, includeOne i (F.q i y) := by
    change y = ∑ i, F.e.symm (Pi.single i (F.e y i))
    rw [← map_sum]
    rw [Finset.univ_sum_single,F.e.symm_apply_apply]
  have section_eq (i z) : F.q i (includeOne i z) = z := by
    change F.e (F.e.symm (Pi.single i z)) i = z
    simp
  let op i := (F.q i).toLinearMap.comp (Algebra.lmul K _ x)
  have left : Algebra.lmul K _ x = ∑ i, (includeOne i).comp (op i) := by
    refine LinearMap.ext fun z => ?_
    rw [LinearMap.sum_apply]
    exact re _
  have right i : (op i).comp (includeOne i) = Algebra.lmul K _ (F.q i x) := by
    refine LinearMap.ext fun z => ?_
    change F.q i (x * includeOne i z) = F.q i x * z
    rw [map_mul,section_eq]
  rw [Algebra.trace_apply,left,map_sum]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [LinearMap.trace_comp_comm',right,Algebra.trace_apply])

end Split
attribute [local instance] Split.fd

/-! ## Stabilizers -/

lemma fixed_iff (E : IF) (q : H A →ₐ[K] E) (hq : Function.Surjective q)
    (a : Sheet A) (ha : ∀ x, (q x : Ω) = a x) (g : G) :
    Fix g E ↔ g.val.toAlgHom.comp a = a := by
  constructor
  · intro h
    exact AlgHom.ext (fun x => h (a x) (by rw [← ha]; exact (q x).prop))
  · intro h x hx
    obtain ⟨y,hy⟩ := hq ⟨x,hx⟩
    rw [← show a y = x by rw [← ha,hy]]
    exact DFunLike.congr_fun h y

lemma aux_field (a : Sheet A) :
    ∃ J : IF, FiniteDimensional K J ∧ finrank K J ≤ A.deg ∧
      ∀ g : G, Fix g J ↔ g.val.toAlgHom.comp a = a := by
  obtain ⟨F⟩ := split_exists (p := p) (A := A)
  obtain ⟨i,σ,hσ⟩ := F.all a
  let J := σ.fieldRange
  let e : F.E i ≃ₐ[K] J := .ofInjectiveField σ
  exact ⟨J, Module.Finite.of_surjective e.toLinearMap e.surjective,
    (e.toLinearEquiv.finrank_eq.symm.trans_le (F.degree i)),
    fixed_iff J (e.toAlgHom.comp (F.q i)) (e.surjective.comp (F.surj i)) a hσ⟩

def fixedField (g : G) : IF where
  carrier := {x | g.val x = x}
  algebraMap_mem' := g.val.commutes
  add_mem' hx hy := by simp_all
  mul_mem' hx hy := by simp_all
  inv_mem' hx := by simp_all

lemma fixed_span (w : Pair p) (d) (J : IF) (n) (g : G) :
    Fix g (span w d J n) ↔ Fix g J ∧ (w.turn g).Near w (d+n) := by
  change span w d J n ≤ fixedField g ↔ _
  rw [span,sup_le_iff,Pair.T_le,and_comm]
  rfl

namespace Family.Good

variable {S : Family W A I} {D m : ℕ} {M : ℝ} {aux : S.Event → (PX.H p A₀ →ₐ[PX.K p] PX.C p)}
variable (s : S.Good (D+1) m M aux)
include s

lemma near {ω ω'} (h : S.sheet ω = S.sheet ω') :
    (S.w ω).Near (S.w ω') (D*m+m) := by
  rw [← Nat.succ_mul]
  exact ((s.joint _ _).mp h).2

/-- Any sheet field in our product decomposition, on a given event,
is at the specified level m of a ladder. -/
lemma field (F : Split p A) (i : F.ι) (ω) (he : S.sheet ω = F.sheet i) :
    ∃ J : IF, FiniteDimensional K J ∧ finrank K J ≤ A₀.deg ∧
      span (S.w ω) (D*m) J m = F.E i ∧
      ∀ t, W.Regular (span (S.w ω) (D*m) J) m (S.shift ω t) (M * p^m) := by
  obtain ⟨J,hj,hd,ha⟩ := aux_field (aux ω)
  have iff (g) : Fix g (F.E i) ↔ Fix g (span (S.w ω) (D*m) J m) := by
    obtain ⟨v,hv,hf,hu,_⟩ := s.gal ω g
    rw [fixed_iff _ _ (F.surj i) (F.sheet i) (fun _ => rfl), ← he, ← hf,
      s.joint, fixed_span, ha, hu, hv, Nat.succ_mul]
  refine ⟨J,hj,hd, le_antisymm (le_of_fix (fun g => (iff g).mp))
    (le_of_fix (fun g => (iff g).mpr)), fun t => ⟨s.bound .., ?_⟩⟩
  intro n hn g hg
  obtain ⟨v,hv,_,hu,ht⟩ := s.gal ω g
  rw [fixed_span,ha,← hu,← hv] at hg
  rw [← show S.shift v t = W.act g (S.shift ω t) from congrFun ht t]
  exact s.lip hg.1 n hn (hg.2.mono (Nat.le_add_left ..)) t

lemma close {ω ω'} (h : S.sheet ω = S.sheet ω') (t) :
    ‖S.shift ω t - S.shift ω' t‖ ≤ M := by
  refine (s.lip ((s.joint _ _).mp h).1 m le_rfl
    ((s.near h).mono (Nat.le_add_left ..)) t).trans ?_
  rw [δ, mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (zero_lt_one.trans (one_lt_p p)).ne'),mul_one]


variable (F : Split p A)

/-- Carry an event to a representative sheet. -/
lemma carry (ω) :
    ∃ (i : F.ι) (v : S.Event) (g : G), S.sheet v = F.sheet i ∧
      (∀ y, W.act g (S.cloud.ev ω y) =
        W.read (S.w v) (y.map (F.q i).toRingHom)) ∧
      ∀ t, W.act g (S.shift ω t) = S.shift v t := by
  obtain ⟨i,g,h⟩ := F.orbit (S.sheet ω)
  obtain ⟨v,hv,he,_,ht⟩ := s.gal ω g
  refine ⟨i,v,g,he.trans h, fun y => ?_, fun t => congrFun ht.symm t⟩
  rw [hv,Window.read,W.ev_map]
  refine W.act_ev (S.w ω) g (S.sheet ω).toRingHom _ ?_ (DFunLike.congr_fun h) y
  intro x
  exact (Algebra.IsIntegral.isIntegral x).isAlgebraic.algHom _

omit s in
lemma ev_eq (i : F.ι) {v} (hv : S.sheet v = F.sheet i) (y) :
    W.read (S.w v) (y.map (F.q i).toRingHom) = S.cloud.ev v y := by
  change _ = W.ev _ _ _
  rw [Window.read,W.ev_map,hv]
  rfl

variable {B : ℝ} {b : ℕ} (P : Provision b D W B)
variable (hm : 0 < m) (hd : A₀.deg ≤ b^m)
include P hm hd

lemma cheap (i : F.ι) {ω} (he : S.sheet ω = F.sheet i) :
    W.Cheap (S.w ω) (D*m+m) (F.E i) B ∧ (S.w ω).T (D*m+m) ≤ F.E i := by
  obtain ⟨J,hj,hjd,h,_⟩ := s.field F i ω he
  rw [← h]
  have hs := P.spec hm J (hjd.trans hd) (S.w ω)
  exact ⟨hs.cheap m,hs.contains m⟩

include F in
lemma traces {c : ℕ} (hc : ((B^2)^l)^2 ≤ c) : S.cloud.Traces c := by
  let := Fintype.ofFinite F.ι
  intro y R hR hy k hk
  rw [F.trace]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (by positivity) (fun i _ => ?_)
  obtain ⟨ω,hω⟩ := s.onto (F.sheet i)
  obtain ⟨h,h'⟩ := s.cheap F P hm hd i hω
  have ht := h.trace (by omega) P.cube h' (y.map (F.q i).toRingHom) hk
  rw [coeff_map, ev_eq F i hω] at ht
  exact ht.trans (mul_le_mul hc (hy ω) (norm_nonneg _) (Nat.cast_nonneg _))

include F in
lemma lift (x) (hx : ∀ a : Sheet A, ‖a x‖ ≤ 1) :
    ∃ y, y.coeff 0 = x ∧ ∀ ω, ‖S.cloud.ev ω y‖ ≤ B := by
  choose v hv using (fun i => s.onto (F.sheet i))
  choose y hy h using (fun i => (s.cheap F P hm hd i (hv i)).1 (F.q i x))
  obtain ⟨z,hz⟩ := F.paste y
  refine ⟨z,F.ext (fun i => ?_), fun ω => ?_⟩
  · rw [← hy, ← hz, coeff_map]; rfl
  obtain ⟨i,a,g,ha,he,_⟩ := s.carry F ω
  rw [← W.norm_act g, he,hz]
  exact ((h i).near (s.near ((hv i).trans ha.symm))).trans
    (mul_le_of_le_one_right ((pow_nonneg W.nn 3).trans P.cube) (hx (F.sheet i)))

variable (hM : 1 ≤ M)
include hM

lemma bit (t) (i : F.ι) :
    ∃ y : Polynomial (F.E i), ∀ v, S.sheet v = F.sheet i →
      ‖W.read (S.w v) y - S.shift v t‖ ≤ (B^7)^l * M := by
  obtain ⟨ω,hω⟩ := s.onto (F.sheet i)
  obtain ⟨J,hj,hjd,he,hr⟩ := s.field F i ω hω
  rw [← he]
  have hM₀ := zero_lt_one.trans_le hM
  have hp := zero_lt_one.trans (one_lt_p p)
  obtain ⟨y,hy⟩ := (P.spec hm J (hjd.trans hd) (S.w ω)).approx (hr t) (by positivity)
  refine ⟨y,fun v hv => ?_⟩
  have h := hω.trans hv.symm
  have h' := hy (S.w v) (s.near h)
  rw [norm_sub_rev, δ, ← mul_assoc, mul_assoc _ (p^m:ℝ),
    mul_inv_cancel₀ (pow_ne_zero _ hp.ne'),mul_one] at h'
  have hB := (one_le_pow₀ W.one_le).trans P.cube
  exact trans_le_of h' ((s.close h t).trans
    (le_mul_of_one_le_left hM₀.le (one_le_pow₀ (one_le_pow₀ hB))))

include F in
lemma approx (t) :
    ∃ y, ∀ ω, ‖S.cloud.ev ω y - S.shift ω t‖ ≤ (B^7)^l * M := by
  choose x hx using s.bit F P hm hd hM t
  obtain ⟨y,hy⟩ := F.paste x
  refine ⟨y, fun ω => ?_⟩
  obtain ⟨i,a,g,ha,he,ht⟩ := s.carry F ω
  rw [← W.norm_act g,map_sub,he,ht,hy]
  exact hx i a ha


omit P hm hd hM in
lemma lower (y : Polynomial (H A)) {i} (hi : i < l)
    {R} (hy : ∀ ω, ‖S.cloud.ev ω (X^i * y)‖ ≤ R) (a : Sheet A) :
    ‖a (y.coeff 0)‖ ≤ W.base * R := by
  obtain ⟨ω,rfl⟩ := s.onto a
  let f := W.ev (S.w ω) (S.sheet ω).toRingHom
  have h : ‖f (X^i * y)‖ ≤ R := hy ω
  rw [map_mul,map_pow,W.ev_X] at h
  have h' := W.ample.symbol (S.w ω) i hi (f y)
  rw [W.θ_ev] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left h W.nn)

include F in
omit P hd hM in
lemma upper {d : ℕ} (ha : A.deg ≤ d^m) (x) (hx : ∀ a : Sheet A, ‖a x‖ ≤ 1) (ω) :
    ‖S.cloud.ev ω (C x)‖ ≤ (max W.base d ^ 5 ^ l)^m := by
  obtain ⟨i,v,g,_,he,_⟩ := s.carry F ω
  rw [← W.norm_act g,he, Polynomial.map_C,W.read_C,pow_right_comm]
  have he₁ : W.base ≤ max W.base d ^ m :=
    (le_max_left ..).trans (le_self_pow₀ (W.one_le.trans (le_max_left ..)) hm.ne')
  have he₂ : (finrank K (F.E i) : ℝ) ≤ max W.base d ^ m := by
    apply le_trans _ (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right ..) _)
    exact_mod_cast (F.degree i).trans ha
  exact (W.bare _ _ he₁ he₂ (F.q i x)).trans
    (mul_le_of_le_one_right (pow_nonneg (W.nn.trans he₁) _) (hx (F.sheet i)))

end Family.Good

variable (p) in
/-- Scale can be chosen independently of window. -/
public theorem exists_scale (b : ℕ) : ∃ J, 0 < J ∧ Scale p b J := by
  obtain ⟨D,_,h⟩ := exists_provision p b
  refine ⟨D+1,D.succ_pos,?_⟩
  intro l W d M hM
  obtain ⟨B,P⟩ := h l W
  obtain ⟨c,hc⟩ := exists_nat_ge
    (max (max (max B (((B^2)^l)^2)) (M*p))
      (max (max W.base d ^ 5 ^ l) ((B^7)^l * M)))
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hB,ht⟩,hs⟩,hu,hap⟩ := hc
  refine ⟨c,?_⟩
  intro L A A₀ I S m aux s hm hA hd
  have hb : W.base ≤ c :=
    ((le_self_pow₀ W.one_le (by decide : 3 ≠ 0)).trans P.cube).trans hB
  obtain ⟨F⟩ := split_exists (p := p) (A := A)
  refine ⟨?_,s.traces F P hm hd ht⟩
  constructor
  · exact fun y _ hi _ hR hy a =>
      (s.lower y hi hy a).trans (mul_le_mul_of_nonneg_right hb hR)
  · exact fun x hx ω => (s.upper F hm hA x hx ω).trans
      (pow_le_pow_left₀ (by positivity) hu _)
  · intro x hx
    obtain ⟨y,hy,h⟩ := s.lift F P hm hd x hx
    exact ⟨y,hy,fun ω => (h ω).trans hB⟩
  · intro ω t
    refine (s.bound ω t).trans ?_
    calc
      _ ≤ M^m * p^m := mul_le_mul_of_nonneg_right (le_self_pow₀ hM hm.ne') (by positivity)
      _ ≤ _ := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hM) (Nat.cast_nonneg _)) hs _
  · intro t
    obtain ⟨y,h⟩ := s.approx F P hm hd hM t
    exact ⟨y,fun ω => (h ω).trans hap⟩

end OAI.NumberTheory.Transcendence.Deep.N
