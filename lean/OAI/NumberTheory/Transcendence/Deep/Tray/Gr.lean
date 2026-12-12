module

public import OAI.NumberTheory.Transcendence.Deep.Tray.Fil
public import OAI.NumberTheory.Transcendence.Deep.Tray.Residue

/-!
# Residue action on the associated graded

`Tray.grScalar` acts via a map into the residue ring.

As with `CDGA.scalar`, beware of Scalar diamonds if using ℤ.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tray

open CategoryTheory Function

variable {R R' : Type*} [Ring R] [Ring R']
    {i : ℕ} {n : ℤ}

namespace Frame
variable {A B : Frame}

@[expose] public section

/-- Scalars via constants (subcomplex action). -/
abbrev filScalar (A : Frame) (i : ℕ) (f : R →+* A.constants) :
    (A.fil i).cx.Scalar R :=
  letI := A.scalar f
  letI := A.stable_fil i f
  inferInstance

lemma filVal_smul (f : R →+* A.constants) (r : R) (x : (A.fil i).cx.E n) :
    letI := A.filScalar i f
    A.filVal (r • x) = f r • A.filVal x := rfl

lemma Hom.fil_semilinear (φ : A.Hom B)
    {f : R →+* A.constants} {g : R' →+* B.constants}
    (σ : R →+* R') (h : ∀ r, φ.constants (f r) = g (σ r)) (i : ℕ) :
    letI := A.filScalar i f
    letI := B.filScalar i g
    (φ.fil i).Semilinear σ :=
  letI := A.scalar f
  letI := A.stable_fil i f
  letI := B.scalar g
  letI := B.stable_fil i g
  (φ.semilinear σ h).restrict _

/-- Action by degree zero (need not be constants). -/
@[implicit_reducible] def lastDegScalar (ha : A.At i.succ) : (A.fil i).cx.Scalar A.deg0 where
  inst n := (inferInstance : Module A.deg0 ((A.F i).piece n))
  d_smul _ r x := by
    apply A.filVal_injective
    change A.d (r • A.filVal x) = r • A.d (A.filVal x)
    have hx := A.F_mul (A.d_mem_F_one r) (A.filVal_mem x)
    rw [add_comm] at hx
    rw [A.d_smul, ha.eq_zero le_rfl hx, zero_add]

lemma filVal_deg_smul (ha : A.At i.succ) (r : A.deg0) (x : (A.fil i).cx.E n) :
    letI := lastDegScalar ha
    A.filVal (r • x) = r • A.filVal x := rfl

/-- Action on associated graded, via degree zero. -/
def grAction (A : Frame) (i : ℕ) : A.deg0 →+* End (A.gr i) :=
  letI := lastDegScalar (A.cut_level i.succ)
  ((A.gr i).smulEnd _).comp (A.toCut i.succ).f0

abbrev grVal (A : Frame) : (A.gr i).E n →+ A.cut i.succ :=
  (A.cut i.succ).filVal

lemma grVal_injective (A : Frame) : Injective (A.grVal (i := i) (n := n)) :=
  (A.cut _).filVal_injective

lemma grVal_action (r : A.deg0) (x : (A.gr i).E n) :
    A.grVal ((A.grAction i r : _ ⟶ₖ _).f n x) =
      (A.toCut i.succ).f0 r • A.grVal x := rfl

lemma grAction_zero (A : Frame) (i : ℕ) (r : A.deg0) (hr : r ∈ A.J) :
    A.grAction i r = 0 := by
  refine Cx.Hom.ext fun n x => A.grVal_injective ?_
  rw [grVal_action]
  change _ = A.grVal (0 : (A.gr i).E n)
  rw [map_zero]
  have hx := (A.cut _).F_mul ((A.toCut i.succ).map_F hr) ((A.cut _).filVal_mem x)
  rw [add_comm] at hx
  exact (A.cut_level _).eq_zero le_rfl hx

end
end Frame

@[expose] public section

variable {T S : Tray}

/-- Residue action. -/
def grResAction (T : Tray) (i : ℕ) : T.res.A →+* End (T.gr i) :=
  T.resRingLift (T.grAction i) (T.grAction_zero i)

@[simp] lemma grResAction_red (T : Tray) (i : ℕ) (r : T.deg0) :
    T.grResAction i (T.red0 r) = T.grAction i r :=
  T.resRingLift_red ..

/-- Scalar action through the residue. -/
@[implicit_reducible] def grScalar (T : Tray) (i : ℕ) (f : R →+* T.res.A) :
    (T.gr i).Scalar R :=
  .ofEnd ((T.grResAction i).comp f)

lemma grVal_smul (T : Tray) {f : R →+* T.res.A} {r : R} {a : T.deg0}
    (ha : T.red0 a = f r) (x : (T.gr i).E n) :
    letI := T.grScalar i f
    T.grVal (r • x) = (T.toCut i.succ).f0 a • T.grVal x := by
  change T.grVal ((T.grResAction i (f r) : _ ⟶ₖ _).f n x) = _
  rw [← ha, grResAction_red]
  exact T.grVal_action a x

lemma Hom.gr_semilinear (φ : T.Hom S)
    {f : R →+* T.res.A} {g : R' →+* S.res.A}
    (σ : R →+* R') (h : ∀ r, φ.res.ring (f r) = g (σ r)) (i : ℕ) :
    letI := T.grScalar i f
    letI := S.grScalar i g
    (φ.gr i).Semilinear σ := by
  let := T.grScalar i f
  let := S.grScalar i g
  intro n r x
  obtain ⟨a, ha⟩ := T.red_ring_surjective (f r)
  have hb : S.red0 (φ.f0 a) = g (σ r) := by rw [← res_red_ring, ha, h]
  apply S.grVal_injective
  rw [S.grVal_smul hb]
  change (φ.cutMap le_rfl).f (T.grVal (r • x)) = _
  rw [T.grVal_smul ha, GA.Hom.map_smul, Frame.Hom.cutMap_f0]
  rfl

lemma toGr_semilinear (T : Tray)
    {f : R →+* T.constants} {g : R' →+* T.res.A}
    (σ : R →+* R') (h : ∀ r, T.red0 (f r) = g (σ r)) (i : ℕ) :
    letI := T.filScalar i f
    letI := T.grScalar i g
    (T.toGr i).Semilinear σ := by
  let := T.filScalar i f
  let := T.grScalar i g
  intro n r x
  apply T.grVal_injective
  rw [T.grVal_smul (h r)]
  exact (T.toCut i.succ).map_smul (f r : T.deg0) (T.filVal x)

lemma grScalar_eq_iff (T : Tray) (f : R →+* T.res.A) [s : (T.gr i).Scalar R] :
    T.grScalar i f = s ↔
    ∀ n r a, T.red0 a = f r → ∀ x : (T.gr i).E n,
      T.grVal (r • x) = (T.toCut i.succ).f0 a • T.grVal x := by
  constructor
  · intro e; subst s
    exact fun n _ _ h => T.grVal_smul h
  · intro h
    refine Cx.Scalar.ext (funext fun n => Module.ext' _ _ fun r x => T.grVal_injective ?_)
    obtain ⟨a, ha⟩ := T.red_ring_surjective (f r)
    exact (T.grVal_smul ha x).trans (h n r a ha x).symm

lemma grScalar_comp (T : Tray) (i : ℕ) (g : R' →+* T.res.A) (f : R →+* R') :
    T.grScalar i (g.comp f) =
      letI := T.grScalar i g
      (T.gr i).compHom f := rfl

lemma grScalar_const (T : Tray) (i : ℕ)
    (f : R →+* T.constants) (g : R →+* T.res.A)
    (h : ∀ r, T.red0 (f r) = g r) :
    T.grScalar i g =
      (T.cut i.succ).filScalar i ((T.toCut i.succ).constants.comp f) := by
  refine Cx.Scalar.ext (funext fun n => Module.ext' _ _ fun r x => T.grVal_injective ?_)
  exact T.grVal_smul (h r) x

end
end OAI.NumberTheory.Transcendence.Tray
