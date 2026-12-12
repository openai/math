module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.LogBound
import OAI.NumberTheory.Transcendence.Deep.Fontaine.Invariants
import Mathlib.RingTheory.Trace.Basic

/-!
# Log period transcendence; polynomial description and lemmas

We prove transcendence over Frac B_cris by reducing to
`PRoots.log_not_frac`: subtract the normalized trace of the
period to get an invariant. We develop the polynomial description
and deduce a power test for crystallinity, and that Frac B_st
also has no ramified constants given the corresponding result for
Frac B_cris.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

open Arith.Local

variable {p : ℕ} [Fact p.Prime]

local notation "O" => integers ℂ_[p]
local notation "RingB" => Subalgebra ℚ_[p] (BD p)

def ActStable (B : RingB) : Prop :=
  ∀ g : GQp p, ∀ ⦃x⦄, x ∈ B → BD.act g x ∈ B

namespace ActStable

lemma symm_mem {B : RingB} (h : ActStable B) (g : GQp p) {x} (hx : x ∈ B) : (BD.act g).symm x ∈ B := by
  rw [← BD.act_inv]
  exact h _ hx

def equiv {B : RingB} (h : ActStable B) (g : GQp p) : B ≃ₐ[ℚ_[p]] B where
  toFun x := ⟨BD.act g x, h g x.property⟩
  invFun x := ⟨_,h.symm_mem g x.property⟩
  left_inv x := Subtype.ext ((BD.act g).symm_apply_apply x)
  right_inv x := Subtype.ext ((BD.act g).apply_symm_apply x)
  map_mul' _ _ := Subtype.ext (map_mul (BD.act g) _ _)
  map_add' _ _ := Subtype.ext (map_add (BD.act g) _ _)
  commutes' x := Subtype.ext ((BD.act g).commutes x)

lemma frac {B : RingB} (h : ActStable B) : ActStable (fracB B).toSubalgebra := by
  intro g x hx
  obtain ⟨b,hb,hne,hm⟩ := fracB_clear hx
  rw [← mul_div_cancel_right₀ x hne, map_div₀]
  exact (fracB B).div_mem (mem_fracB (h _ hm)) (mem_fracB (h _ hb))

lemma cris : ActStable (BC p) := fun g _ => BC.act_mem g

end ActStable

open IntermediateField

lemma mem_of_translates {F : IntermediateField ℚ_[p] (BD p)}
    (hF : ActStable F.toSubalgebra) {x : BD p}
    (ha : IsAlgebraic F x) (hx : ∀ g : GQp p, BD.act g x - x ∈ F) : x ∈ F := by
  let E : IntermediateField F (BD p) := F⟮x⟯
  have inc {z : BD p} (hz : z ∈ F) : z ∈ E := E.algebraMap_mem ⟨z,hz⟩
  have ht : x ∈ E := mem_adjoin_simple_self _ _
  have hE : ActStable (E.restrictScalars ℚ_[p]).toSubalgebra := by
    intro g y hy
    change y ∈ F⟮x⟯ at hy
    change _ ∈ E
    induction hy using IntermediateField.adjoin_induction with
    | mem y hy =>
      obtain rfl : y = x := hy
      simpa using E.add_mem (inc (hx g)) ht
    | algebraMap z => exact inc (hF _ z.property)
    | add _ _ _ _ a b => rw [map_add]; exact E.add_mem a b
    | mul _ _ _ _ a b => rw [map_mul]; exact E.mul_mem a b
    | inv _ _ a => rw [map_inv₀]; exact E.inv_mem a

  have : FiniteDimensional F E := adjoin.finiteDimensional ha.isIntegral
  let y : E := ⟨x,ht⟩
  let t := Algebra.trace F E y
  let n := Module.finrank F E
  have fix (g : GQp p) : BD.act g (n*x - t) = n*x - t := by
    let e : F ≃+* F := (hF.equiv g).toRingEquiv
    let e' : E ≃+* E := (hE.equiv g).toRingEquiv
    let c : F := ⟨_, hx g⟩
    have eq : e' y = y + algebraMap F E c := Subtype.ext (by
      change BD.act g x = x + (BD.act g x - x)
      ring)
    have tr : e t = t + n*c := by
      conv_lhs =>
        rw [show t = _ from Algebra.trace_eq_of_equiv_equiv e e'
          (RingHom.ext fun _ => Subtype.ext rfl) y, RingEquiv.apply_symm_apply, eq, map_add,
          Algebra.trace_algebraMap]
      simp only [nsmul_eq_mul, n, t]
    replace tr := congrArg (algebraMap F (BD p)) tr
    rw [map_add, map_mul, map_natCast] at tr
    change BD.act g t = (t:BD p) + n*(BD.act g x - x) at tr
    rw [map_sub, map_mul, map_natCast, tr]
    ring
  obtain ⟨a,ha⟩ := BD.mem_qp_of_fixed _ fix
  have hmem : (n:BD p)*x ∈ F := by
    rw [← sub_add_cancel (_*x) (t:BD p), ← ha]
    exact F.add_mem (F.algebraMap_mem _) t.property
  have hn : (n:BD p) ≠ 0 := Nat.cast_ne_zero.mpr (Module.finrank_pos.ne')
  simpa only [mul_div_cancel_left₀ _ hn] using F.div_mem hmem (F.natCast_mem n)

lemma PRoots.log_change_mem (r s : PRoots p) : s.log - r.log ∈ BC p := by
  obtain ⟨c,-,hc⟩ := r.log_change s (FontaineBase.root p O)
  rw [hc, add_sub_cancel_left, IsScalarTower.algebraMap_apply _ ℚ_[p]]
  exact mul_mem ((BC p).algebraMap_mem _) (BC.t_mem _)

lemma PRoots.transcendental (r : PRoots p) : Transcendental (fracB (BC p)) r.log := by
  intro h
  refine r.log_not_frac (mem_of_translates ActStable.cris.frac h (fun g => mem_fracB ?_))
  rw [r.act_log]
  exact r.log_change_mem _

lemma BC_le_BS : BC p ≤ BS p := le_sup_left

lemma BS_le {B : RingB} (h : BC p ≤ B) {r : PRoots p} (hr : r.log ∈ B) : BS p ≤ B := by
  refine sup_le h (Algebra.adjoin_le ?_)
  rintro x ⟨s,hx⟩
  rw [s.isLog_iff] at hx
  rw [hx, ← sub_add_cancel s.log r.log]
  exact add_mem (h (r.log_change_mem s)) hr

lemma ActStable.st : ActStable (BS p) := by
  intro g
  change BS p ≤ (BS p).comap (BD.act g).toAlgHom
  obtain ⟨r⟩ : Nonempty (PRoots p) := inferInstance
  refine BS_le (r := r) (fun _ hx => BC_le_BS (BC.act_mem g hx)) ?_
  change BD.act g _ ∈ BS p
  rw [r.act_log]
  exact (r.act g).log_mem

lemma le_enlarge (B : RingB) : B ≤ enlarge B := le_sup_left

lemma enlarge_mono : Monotone (enlarge (p := p)) := fun _ _ h => sup_le_sup h le_rfl

lemma alg_mem_enlarge (B : RingB) (x : Qpbar p) :
    algebraMap (Qpbar p) _ x ∈ enlarge B :=
  (show (IsScalarTower.toAlgHom ℚ_[p] (Qpbar p) (BD p)).range ≤ enlarge B from
    le_sup_right) ⟨x,rfl⟩

lemma enlarge_le {B C : RingB} (h : B ≤ C) (h' : ∀ x, algebraMap (Qpbar p) _ x ∈ C) :
    enlarge B ≤ C :=
  sup_le h (by rintro _ ⟨x,rfl⟩; exact h' x)

lemma enlarge_integral (B : RingB) :
    enlarge B ≤ (integralClosure B (BD p)).restrictScalars ℚ_[p] := by
  apply enlarge_le
  · exact fun x hx => isIntegral_algebraMap (x := (⟨x,hx⟩ : B))
  intro x
  exact IsIntegral.tower_top ((Algebra.IsIntegral.isIntegral x : IsIntegral ℚ_[p] x).map
    (IsScalarTower.toAlgHom ℚ_[p] (Qpbar p) (BD p)))

lemma PRoots.log_transcendental (r : PRoots p) : Transcendental (BC p) r.log :=
  .of_tower_top_of_subalgebra_le (B := (fracB (BC p)).toSubalgebra)
    (fun _ => mem_fracB) r.transcendental

lemma PRoots.log_transcendental' (r : PRoots p) :
    Transcendental (enlarge (BC p)) r.log :=
  .of_tower_top_of_subalgebra_le (enlarge_integral _) r.log_transcendental.integralClosure

open Polynomial

lemma inEval (B : RingB) (z : BD p) :
    B ≤ ((aeval z : B[X] →ₐ[B] BD p).range).restrictScalars ℚ_[p] :=
  fun x hx => (aeval z).range.algebraMap_mem (⟨x,hx⟩ : B)

lemma BS_poly (r : PRoots p) {x} (hx : x ∈ BS p) :
    ∃ f : (BC p)[X], aeval r.log f = x :=
  BS_le (r := r) (inEval _ r.log) ⟨X, aeval_X _⟩ hx

lemma BS_poly' (r : PRoots p) {x} (hx : x ∈ enlarge (BS p)) :
    ∃ f : (enlarge (BC p))[X], aeval r.log f = x :=
  have h := inEval (enlarge (BC p)) r.log
  enlarge_le (BS_le (r := r) ((le_enlarge _).trans h) ⟨X, aeval_X _⟩)
    (fun _ => h (alg_mem_enlarge _ _)) hx

lemma mem_enlarge_BC {x} (hx : x ∈ enlarge (BS p)) {d : ℕ} (hd : d ≠ 0)
    (h : x ^ d ∈ enlarge (BC p)) :
    x ∈ enlarge (BC p) := by
  obtain ⟨r⟩ : Nonempty (PRoots p) := inferInstance
  obtain ⟨f,rfl⟩ := BS_poly' r hx
  have eq : f^d = C ⟨_,h⟩ := by
    apply transcendental_iff_injective.mp r.log_transcendental'
    rw [map_pow, aeval_C]; rfl
  have hn : f.natDegree = 0 := by
    have := congrArg natDegree eq
    rwa [natDegree_pow, natDegree_C, mul_eq_zero, or_iff_right hd] at this
  rw [eq_C_of_natDegree_eq_zero hn, aeval_C]
  exact Subtype.property _

/-- Subring of B_dR with no ramified constants, even in its
fraction field. -/
def NoRam (B : RingB) : Prop :=
  ∀ x : Qpbar p, algebraMap (Qpbar p) _ x ∈ fracB B → x ∈ unram p

lemma NoRam.cris (h : BCFixed) : NoRam (BC p) := by
  intro x hx
  obtain ⟨b,hb,hne,hx⟩ := fracB_clear hx
  exact h p x _ b hx hb hne rfl

lemma NoRam.st (h : BCFixed) : NoRam (BS p) := by
  intro x hx
  obtain ⟨b,hb,hne,hx⟩ := fracB_clear hx
  obtain ⟨r⟩ : Nonempty (PRoots p) := inferInstance
  obtain ⟨f,rfl⟩ := BS_poly r hb
  obtain ⟨g,hg⟩ := BS_poly r hx
  let i := (Subalgebra.inclusion (le_enlarge (BC p))).toRingHom
  have eva (f : (BC p)[X]) : aeval r.log (f.map i) = aeval r.log f := by
    rw [aeval_def, aeval_def, eval₂_map]
    congr 1
  have eq : C ⟨_, alg_mem_enlarge _ x⟩ * f.map i = g.map i := by
    apply transcendental_iff_injective.mp r.log_transcendental'
    rw [map_mul, aeval_C, eva, eva, hg]
    rfl
  have hf : f ≠ 0 := by rintro rfl; rw [map_zero] at hne; contradiction
  have hc := congrArg (fun z => coeff z f.natDegree) eq
  rw [coeff_C_mul, coeff_map, coeff_map] at hc
  refine h p x _ _ (g.coeff _).property (f.coeff _).property ?_ (congrArg Subtype.val hc)
  intro hz
  exact (leadingCoeff_ne_zero.mpr hf) (Subtype.ext hz)

end OAI.NumberTheory.Transcendence.Deep
