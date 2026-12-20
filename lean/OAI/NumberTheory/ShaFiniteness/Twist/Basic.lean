module

public import OAI.NumberTheory.ShaFiniteness.Twist.Defs
public import OAI.NumberTheory.ShaFiniteness.Green.Defined
public import OAI.NumberTheory.ShaFiniteness.Pad.Transport

/-!
# Twisted action: basics
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Twist
open OAI.NumberTheory.RankCircuits.EC

variable {E : Geo} (T : Twist E) {K L : Amb} {p : Nat.Primes} {P Q : Pt}

@[simp] lemma coc_one : T.coc 1 = 0 := by
  simpa using (T.coc_mul 1 1).symm

@[simp] lemma twist_one (P : Pt) : T.twist 1 P = P := by simp [twist]

@[simp] lemma twist_zero (g) : T.twist g 0 = T.coc g := by simp [twist]

lemma twist_mul (g h) (P : Pt) : T.twist (g * h) P = T.twist g (T.twist h P) := by
  simp only [twist, E.auto_mul, map_add, T.coc_mul]
  abel

lemma twist_injective (g) : Function.Injective (T.twist g) :=
  fun _ _ h => (E.auto g).injective (add_right_cancel h)

@[simp] lemma twist_inv_twist (g) (P : Pt) : T.twist g⁻¹ (T.twist g P) = P := by
  rw [← twist_mul, inv_mul_cancel, twist_one]

@[simp] lemma twist_twist_inv (g) (P : Pt) : T.twist g (T.twist g⁻¹ P) = P := by
  rw [← twist_mul, mul_inv_cancel, twist_one]

lemma sub_twist (g) (P Q : Pt) :
    T.twist g P - T.twist g Q = E.auto g (P-Q) := by
  rw [twist, twist, map_sub]
  abel

lemma twist_add (g) (P Q : Pt) : T.twist g (P + Q) = T.twist g P + E.auto g Q := by
  rw [twist, twist, map_add]
  abel

lemma twist_sub (g) (P Q : Pt) : T.twist g (P - Q) = T.twist g P - E.auto g Q := by
  rw [twist, twist, map_sub]
  abel

lemma twist_mem_algebraic (g) : T.twist g P ∈ Algebraic E ↔ P ∈ Algebraic E := by
  rw [twist, (Algebraic E).add_mem_cancel_right (T.coc_alg _), auto_mem_algebraic]

lemma twist_ctr (e : Pad p) (g) : T.twist g (T.ctr (g.trans e)) = T.ctr e :=
  T.cov e g

lemma defined_ctr (e : Pad p) : T.Defined (padQ e) (T.ctr e) := T.fix e

lemma ctr_eq {e e' : Pad p} (h : ∀ x, ‖e x‖ = ‖e' x‖) : T.ctr e = T.ctr e' := by
  let g := e.trans e'.symm
  have he : g.trans e' = e := RingEquiv.ext fun x => e'.apply_symm_apply _
  exact (T.defined_ctr e g (Pad.fixes_of_norm_eq h)).symm.trans (by rw [← he, twist_ctr])

lemma twist_ctr_eq {e e' : Pad p} {g : AutC} (h : ∀ x, ‖e' (g x)‖ = ‖e x‖) :
    T.twist g (T.ctr e) = T.ctr e' := by
  rw [← T.ctr_eq (e := g.trans e') h, twist_ctr]

lemma defined_zero : T.Defined K 0 ↔ ∀ g, Fixes g K → T.coc g = 0 := by
  simp [Defined]

lemma defined_zero_alg : T.Defined alg 0 := by
  obtain ⟨K,_,h⟩ := T.smooth
  exact T.defined_zero.mpr fun g hg => h _ (hg.mono (le_alg K))

section
variable {T}

lemma Defined.mono (h : T.Defined K P) (hKL : K ≤ L) : T.Defined L P :=
  fun g hg => h g (hg.mono hKL)

lemma Defined.sub (hP : T.Defined K P) (hQ : T.Defined K Q) : P-Q ∈ OAI.NumberTheory.ShaFiniteness.Defined E K :=
  fun g hg => by rw [← sub_twist T, hP g hg, hQ g hg]

lemma Defined.add (hP : T.Defined K P) (hQ : Q ∈ OAI.NumberTheory.ShaFiniteness.Defined E K) : T.Defined K (P+Q) :=
  fun g hg => by rw [twist_add, hP g hg, hQ g hg]

lemma Defined.sub' (hP : T.Defined K P) (hQ : Q ∈ OAI.NumberTheory.ShaFiniteness.Defined E K) : T.Defined K (P-Q) :=
  fun g hg => by rw [twist_sub, hP g hg, hQ g hg]

lemma defined_iff (h : T.Defined K 0) : T.Defined K P ↔ P ∈ OAI.NumberTheory.ShaFiniteness.Defined E K :=
  ⟨fun hP => by simpa using hP.sub h, fun hP => by simpa using h.add hP⟩

lemma Defined.algebraic [NumberField K] (h : T.Defined K P) : P ∈ Algebraic E :=
  (defined_iff T.defined_zero_alg).mp (h.mono (le_alg K))

lemma Defined.twist_congr (h : T.Defined K P) {g g' : AutC}
    (hgg : ∀ x ∈ K, g x = g' x) : T.twist g P = T.twist g' P := by
  apply T.twist_injective g'⁻¹
  rw [twist_inv_twist, ← twist_mul]
  exact h _ fun x hx => (congrArg g'.symm (hgg x hx)).trans (g'.symm_apply_apply _)

lemma Defined.twist (h : T.Defined K P) (g : AutC) :
    T.Defined (K.map g.toRingHom.toRatAlgHom) (T.twist g P) :=
  fun f hf => by
    rw [← twist_mul]
    exact h.twist_congr fun x hx => hf _ ⟨x,hx,rfl⟩

end

lemma ctr_mem_padAlg (e : Pad p) : T.ctr e ∈ OAI.NumberTheory.ShaFiniteness.Defined E (padAlg e) :=
  (defined_iff (T.defined_zero_alg.mono (alg_le_padAlg _))).mp
    ((T.defined_ctr e).mono (padQ_le _))

lemma exists_defined (h : P ∈ Algebraic E) :
    ∃ K : Amb, NumberField K ∧ T.Defined K P := by
  obtain ⟨K,_,hK⟩ := T.smooth
  obtain ⟨L,_,hL⟩ := OAI.NumberTheory.ShaFiniteness.exists_defined h
  exact ⟨K ⊔ L,inferInstance, (defined_iff ((T.defined_zero.mpr hK).mono le_sup_left)).mpr
    (OAI.NumberTheory.ShaFiniteness.Defined.mono le_sup_right hL)⟩

lemma algebraic_of_finite_orbit {s : Set Pt} (hs : s.Finite)
    (h : ∀ g, Fixes g alg → T.twist g P ∈ s) :
    P ∈ Algebraic E :=
  OAI.NumberTheory.ShaFiniteness.algebraic_of_finite_orbit hs fun g hg => by
    simpa [twist,T.defined_zero.mp T.defined_zero_alg g hg] using h g hg

end OAI.NumberTheory.ShaFiniteness.Twist
