module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.Graphs
import OAI.NumberTheory.Transcendence.Groups.RSys.MixedClosure

/-!
# Graded polarizability in realization families

Polarizations have rational graphs compatible with the transitions
between lifts of the same base point. Graded polarizability is preserved
by suitable subobjects, quotients and Tate twists.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Groups PeriodRelations.Adelic.Polarization Matrix

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {T U : Type*}

@[expose] section

/-- Transition comparing the readings at s,t (taking
s-coordinates to t-coordinates). -/
def comparisonTransition (X : T → RSys ⊤ HT n) (s t : T) : GL n ℂ :=
  (X t).P⁻¹ * (X s).P

/-- Graded polarizable in a marking on T over U:
simultaneous polarizations by constant graphs L on T,
agreeing under transitions over the same base point. -/
def HasPolarizationGraphs (u : T → U) (X : T → RSys ⊤ HT n) : Prop :=
  ∀ w : ℤ, ∃ L : Lag n,
    (∀ t, Paint w ((X t).W id (w-1)) ((X t).W id w) (X t).T L) ∧
    ∀ s t, u s = u t → glSub (dup (comparisonTransition X s t) 1) L = L

/-- Graded polarizability: in fixed marking, rational ambient
form per weight, giving on W_w/W_{w-1} a polarization in each
fiber. These forms agree on W_w under transitions.
Also records constancy of the W steps and compatibility with
the transitions. -/
structure HasGradedPolarizations (u : T → U) (X : T → RSys ⊤ HT n) : Prop where
  flat (s t : T) : (X s).W id = (X t).W id
  stable (w : ℤ) (s t : T) (e : u s = u t) :
    glSub (comparisonTransition X s t) ((X s).W id w) = (X t).W id w
  forms (w : ℤ) : ∃ b : Matrix n n ℚ,
    let B := b.map (algebraMap ℚ ℂ)
    (∀ t, Form w ((X t).W id (w-1)) ((X t).W id w) (X t).T B) ∧
    ∀ s t, u s = u t →
      ∀ x ∈ (X s).W id w, ∀ y ∈ (X s).W id w,
        (comparisonTransition X s t).val *ᵥ x ⬝ᵥ B *ᵥ ((comparisonTransition X s t).val *ᵥ y) =
        x ⬝ᵥ B *ᵥ y

end

namespace HasPolarizationGraphs

variable {u : T → U} {X : T → RSys ⊤ HT n} {Y : T → RSys ⊤ HT m}

theorem hasGradedPolarizations (h : HasPolarizationGraphs u X) : HasGradedPolarizations u X where
  flat s t := by
    funext w
    obtain ⟨_, b, _⟩ := h w
    rw [← (b s).full, ← (b t).full]
  stable w s t e := by
    obtain ⟨_, b, tr⟩ := h w
    rw [← (b s).full, ← (b t).full, ← view_dup _ _ 1, tr s t e]
  forms w := by
    cases isEmpty_or_nonempty T
    · exact ⟨0, fun t => isEmptyElim t, fun t => isEmptyElim t⟩
    obtain ⟨_, b, tr⟩ := h w
    obtain ⟨B, hB⟩ := exists_shows (b (Classical.arbitrary T)).defined
    refine ⟨B, fun t => (b t).form hB, ?_⟩
    intro s t e x hx y hy
    simpa only [Units.val_one, one_mul] using (b s).compare hB (comparisonTransition X s t) 1 _
      (by rw [tr s t e]; exact hB) hx hy

lemma refine_base {V : Type*} (h : HasPolarizationGraphs u X) {v : T → V}
    (e : ∀ s t, v s = v t → u s = u t) : HasPolarizationGraphs v X := by
  intro w
  obtain ⟨L,hL,tr⟩ := h w
  exact ⟨L,hL, fun s t he => tr s t (e s t he)⟩

variable {f : Matrix m n ℂ}

lemma epi (h : HasPolarizationGraphs u X) (hX : ∀ s, (X s).IsMHS id)
    (hf : ∀ s, (X s).IsHom (Y s) f) (sur : Function.Surjective f.mulVec)
    (c : ∀ s t, u s = u t → f * (comparisonTransition X s t).val = (comparisonTransition Y s t).val * f) :
    HasPolarizationGraphs u Y := by
  intro w
  obtain ⟨L,p,tr⟩ := h w
  refine ⟨push f L, ?_, fun s t e => by rw [dup_push (c s t e), tr s t e]⟩
  intro s
  have wt := (hf s).map_W_of_epi (hX s).exhausts sur
  exact (p s).send (hf s).rat (wt _) (wt _) (hf s).comm

/-! ### Signed exchange

If L polarizes W_w/(W_{w-1}), then a suitable exchange of
coordinates polarizes the dual piece (with Tate twist). -/

section
variable {w : ℤ} {V Z : PeriodRelations.Adelic.Polarization.Sub n} {L : Lag n} {S : HT → GL n ℂ}

private def flipMatrix (n : Type) [DecidableEq n] (w : ℤ) :
    Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks 0 (((-1 : ℂ)^w) • 1) 1 0

private def flip (w : ℤ) (L : Lag n) : Lag n :=
  L.comap (flipMatrix n w).mulVecLin

private lemma mem_flip {x ξ : n → ℂ} :
    (x ⊕ᵥ ξ) ∈ flip w L ↔ (((-1 : ℂ)^w • ξ) ⊕ᵥ x) ∈ L := by
  simp [flip, flipMatrix, fromBlocks_mulVec_sumElim, smul_mulVec]

private lemma flip_defined (w : ℤ) (h : DefinedOver ℚ (SetLike.coe L)) :
    DefinedOver ℚ (SetLike.coe (flip w L)) := by
  refine h.mat_comap ?_
  intro σ _
  rw [flipMatrix, ← fromRows_fromCols_eq_fromBlocks, twist_fromRows,
    twist_fromCols, twist_fromCols, twist_zero, twist_one, twist_smul, twist_one]
  rw [show twist σ ((-1:ℂ)^w) = (-1)^w from show σ _ = _ by
    rw [map_zpow₀, map_neg, map_one]]

private lemma dup_flip (g : GL n ℂ) (a : ℂˣ) :
    glSub (dup (a • glDual g) a) (flip w L) = flip w (glSub (dup g a) L) := by
  refine msq_glSub_comap ?_ L
  simp [flipMatrix, dup, glSum_val, glDual_smul, fromBlocks_multiply]

open scoped ComplexOrder

private lemma paint_flip (h : Paint w V Z S L) :
    Paint w (dotPerp Z) (dotPerp V)
      (fun z => charge w z • glDual (S z)) (flip w L) where
  defined := flip_defined _ h.defined
  sym {x ξ y η} hx hy := by
    have e := h.sym (mem_flip.mp hy) (mem_flip.mp hx)
    rw [dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at e
    rw [dotProduct_comm ξ, dotProduct_comm η]
    exact mul_left_cancel₀ (zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) e
  bound hx := h.toInk.ann (mem_flip.mp hx)
  back {x} hx := by
    rw [mem_flip, smul_zero]
    obtain ⟨ξ,hξ⟩ := h.lift (dotPerp_anti h.toInk.le hx)
    have hz := L.sub_mem hξ (h.back ((h.rad hξ).mp hx))
    convert hz using 1
    ext i
    cases i <;> simp
  lift {ξ} hξ := by
    rw [dotPerp_dotPerp] at hξ
    simp_rw [mem_flip]
    exact mem_view.mp (h.full.symm ▸ Z.smul_mem _ hξ)
  stable z := by rw [dup_flip, h.stable]
  pos {x ξ} hx hξ := by
    rw [mem_flip] at hx
    rw [dotPerp_dotPerp] at hξ
    have ne : (-1:ℂ)^w ≠ 0 := zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have hpos := h.pos hx (mt (h.rad hx).mp (mt ((V.smul_mem_iff ne).mp) hξ))
    rw [h.sym (h.toInk.conj hx) (h.act weilParam hx)] at hpos
    -- hpos RHS = s*(s*(dualweil x · star(s ξ))). cancel s*s.
    have sq : (-1:ℂ)^w * (-1:ℂ)^w = 1 := by rw [← mul_zpow, neg_mul_neg, one_mul, _root_.one_zpow]
    rw [← mul_assoc, sq, one_mul, star_smul, star_zpow₀, star_neg, star_one,
      dotProduct_smul, smul_eq_mul, dotProduct_comm] at hpos
    exact hpos

end

lemma mono (h : HasPolarizationGraphs u Y) (hX : ∀ s, (X s).IsMHS id)
    (hf : ∀ s, (X s).IsHom (Y s) f) (inj : Function.Injective f.mulVec)
    (c : ∀ s t, u s = u t → f * (comparisonTransition X s t).val = (comparisonTransition Y s t).val * f) :
    HasPolarizationGraphs u X := by
  intro w
  obtain ⟨L,p,tr⟩ := h w
  refine ⟨flip w (push fᵀ (flip w L)), ?_, ?_⟩
  · intro s
    have wt (i) := (dotPerp_comap ((Y s).W id i) f).symm.trans
      (congrArg dotPerp ((hf s).comap_W_of_mono (hX s).exhausts inj i))
    have comm (z) :
        fᵀ * (charge w z • glDual ((Y s).T z)).val =
        (charge w z • glDual ((X s).T z)).val * fᵀ := by
      rw [gl_smul_val, gl_smul_val, Matrix.mul_smul, Matrix.smul_mul, msq_dual ((hf s).comm z)]
    simpa only [dotPerp_dotPerp, glDual_smul, glDual_glDual, smul_inv_smul] using
      paint_flip ((paint_flip (p s)).send (hf s).rat.transpose (wt _) (wt _) comm)
  · intro s t e
    have d {a : Type} [DecidableEq a] [Fintype a] (g : GL a ℂ) (L : Lag a) :=
      dup_flip (w := w) (L := L) g 1
    simp only [one_smul] at d
    rw [← glDual_glDual (comparisonTransition X s t), d, dup_push (msq_dual (c s t e)), d, tr s t e]

/-! ### Tate twist -/

lemma twist (h : HasPolarizationGraphs u X) {t : RSys ⊤ HT Unit} (ht : t.TateAction id) (a : ℤ) :
    HasPolarizationGraphs u (fun s => (X s).tateTwist t a) := by
  intro w
  obtain ⟨L,p,tr⟩ := h (w + 2*a)
  refine ⟨L, ?_, ?_⟩
  · intro s
    rw [ht.tateTwist_W, ht.tateTwist_W, sub_add_eq_add_sub]
    have sign : (-1:ℂ)^w = (-1)^(w+2*a) := by
      rw [zpow_add₀ (neg_ne_zero.mpr one_ne_zero), _root_.zpow_mul, zpow_ofNat, sq,
        neg_mul_neg, one_mul, _root_.one_zpow, mul_one]
    refine {
      (p s).toInk with
      sym := fun hx hy => by rw [sign]; exact (p s).sym hx hy
      stable := ?_
      pos := fun hx hξ => ?_
    }
    · intro z
      have ch : charge w z * (gl1 (t.T z) ^ a)⁻¹ =
          gl1 (t.T z) ^ a * charge (w+2*a) z := by
        rw [show gl1 (t.T z) = _ from ht z, charge, charge, _root_.inv_zpow,
          inv_inv, ← _root_.zpow_add, ← _root_.zpow_neg, ← _root_.zpow_add]
        congr 1
        omega
      rw [RSys.tateTwist_T, dup, glDual_smul, ← mul_smul, ch, mul_smul, glSum_smul]
      refine Eq.trans ?_ ((p s).stable z)
      ext x
      rw [mem_glSub, mem_glSub, gl_smul_inv, gl_smul_val, smul_mulVec, L.smul_mem_iff (Units.ne_zero _)]
      rfl
    · rw [sign, RSys.tateTwist_T, show t.T weilParam = 1 from ht.weil,
        map_one, _root_.one_zpow, one_smul]
      exact (p s).pos hx hξ
  · intro s v e
    rw [comparisonTransition, RSys.tateTwist_P, RSys.tateTwist_P,
      gl_smul_inv, gl_smul_mul, gl_mul_smul, inv_smul_smul]
    exact tr s v e

end HasPolarizationGraphs

lemma comparisonTransition_comm {u : T → U}
    {X : T → RSys ⊤ HT n} {Y : T → RSys ⊤ HT m}
    {f : Matrix m n ℂ} {F : U → Matrix m n ℂ}
    (c : ∀ s, (Y s).P.val * f = F (u s) * (X s).P.val)
    (s t) (e : u s = u t) :
    f * (comparisonTransition X s t).val = (comparisonTransition Y s t).val * f := by
  exact msq_mul (msq_inv (c t).symm) (by rw [← e, c])

end OAI.NumberTheory.Transcendence.IteratedPeriods
