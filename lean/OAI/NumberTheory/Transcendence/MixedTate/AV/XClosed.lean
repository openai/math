module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.XInvariant
public import OAI.NumberTheory.Transcendence.Geo.Log.Forms
public import OAI.NumberTheory.Transcendence.Geo.Log.Kaehler

/-!
# Closedness of invariant differentials

An algebraic proof. Pull the differential back to the test-ring
of universal increments J, via three maps (increment with signs ±,
or constant). By symmetry, the sum of the two signed pullbacks equals
twice the constant one, also after differentiation. Under a graded
ring homomorphism extracting the variation in increment directions,
both signed copies contribute the same, whereas the constant copy
contributes zero.

For this argument we work with 2 invertible.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open Module KaehlerDifferential

variable {k : Type} [Field k] {G : AGp (Sp k)}
  {A B : Type} [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]
  {P : Prelog A} {Q : Prelog B}

namespace Invariant

variable (k) (E : Diff P)

/-- A theory where the ground field is constant. -/
def Relative : Prop := ∀ x, E.dx (algebraMap k A x) = 0

variable {k E}

def Relative.kaehler (h : Relative k E) : Ω[A⁄k] →ₗ[A] E.Omega :=
  (Diff.exists_ofKaehler h).choose

@[simp] lemma Relative.kaehler_D (h : Relative k E) (x) :
    h.kaehler (D k A x) = E.dx x :=
  (Diff.exists_ofKaehler h).choose_spec x

def Relative.invariant (h : Relative k E) (ℓ : Dual k G.ratLie) (p : G.pt (s k A)) : E.Forms :=
  E.ι (h.kaehler (AGp.invariant ℓ p))

@[simp] lemma Relative.invariant_add (h : Relative k E)
    (ℓ : Dual k G.ratLie) (p q : G.pt (s k A)) :
    h.invariant ℓ (p+q) = h.invariant ℓ p + h.invariant ℓ q := by
  simp [invariant, AGp.invariant_add]

lemma induction_forms {r : Ω[A⁄k] → Prop} (w)
    (single : ∀ a b : A, r (a • D k A b))
    (add : ∀ w w', r w → r w' → r (w+w')) : r w := by
  rw [← one_smul A w]
  generalize (1 : A) = c
  revert c
  refine Submodule.span_induction (p := fun w _ => ∀ c : A, r (c • w)) ?_ ?_ ?_ ?_
    (show w ∈ Submodule.span A (Set.range (D k A)) from by rw [span_range_derivation]; trivial)
  · rintro _ ⟨b,rfl⟩ c
    exact single c b
  · intro c; simpa using single c 0
  · intro w w' _ _ h h' c
    rw [smul_add]
    exact add _ _ (h c) (h' c)
  · intro a w _ h c
    rw [← mul_smul]
    exact h _

lemma induction_map (p : G.pt (s k A)) (ℓ : Dual k G.ratLie)
    {f : A →+* B} (hf : (s k A).map f = s k B)
    {r : Ω[A⁄k] → Ω[B⁄k] → Prop}
    (single : ∀ a b : A, r (a • D k A b) (f a • D k B (f b)))
    (add : ∀ x y x' y', r x y → r x' y' → r (x+x') (y+y')) :
    r (AGp.invariant ℓ p) (AGp.invariant ℓ (G.map f hf p)) := by
  let := f.toAlgebra
  have : IsScalarTower k A B := by
    apply IsScalarTower.of_algebraMap_eq
    unfold s at hf
    simp only [Sp.pt_map] at hf
    intro x
    exact DFunLike.congr_fun (by simpa using congrArg Scheme.pt.toRingHom hf.symm) x
  change r _ (AGp.invariant ℓ (G.map (algebraMap A B) hf p))
  rw [← map_invariant]
  generalize AGp.invariant ℓ p = w
  induction w using induction_forms with
  | single a b =>
    rw [map_smul, KaehlerDifferential.map_D, ← IsScalarTower.algebraMap_smul B a (D k B _)]
    exact single a b
  | add x x' h h' =>
    rw [map_add]; exact add _ _ _ _ h h'

lemma Relative.invariant_map {F : Diff Q} (h : Relative k E) (h' : Relative k F)
    {f : A →+* B} (hf : (s k A).map f = s k B)
    {φ : P.Hom Q f} (allow : E.Allows F φ)
    (ℓ : Dual k G.ratLie) (p : G.pt (s k A)) :
    h'.invariant ℓ (G.map f hf p) = allow.map.f (h.invariant ℓ p) := by
  unfold invariant
  apply induction_map p ℓ hf (r := fun x y => F.ι (h'.kaehler y) = allow.map.f (E.ι (h.kaehler x)))
  · simp [Diff.Allows.map_smul]
  · intro _ _ _ _ ha hb
    simp only [map_add, ha, hb]

attribute [local instance] opModule central

variable (k A)

def flip : JetRing k A →+* JetRing k A where
  toFun x := (x.fst, -x.snd)
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    · change -(x.snd + y.snd) = -x.snd + -y.snd
      exact (neg_add_rev x.snd y.snd).trans (add_comm _ _)
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    · change -(x.fst • y.snd + MulOpposite.op y.fst • x.snd) =
        x.fst • -y.snd + MulOpposite.op y.fst • -x.snd
      rw [smul_neg, smul_neg, neg_add_rev, add_comm]

local instance : IsLocalHom (fst k A) :=
  ⟨fun _ => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr⟩
local instance [IsLocalRing A] : IsLocalRing (JetRing k A) :=
  (fst k A).domain_isLocalRing

lemma flip_flip : (flip k A).comp (flip k A) = .id _ :=
  RingHom.ext fun _ => TrivSqZeroExt.ext rfl (neg_neg _)
lemma flip_old : (flip k A).comp (old k A) = old k A :=
  RingHom.ext fun _ => TrivSqZeroExt.ext rfl neg_zero

lemma old_s : (s k A).map (old k A) = s k (JetRing k A) := by
  rw [s,Sp.pt_map]; rfl
lemma plus_s : (s k A).map (new k A) = s k (JetRing k A) :=
  (new_s k A).trans (old_s k A)
lemma flip_s : (s k (JetRing k A)).map (flip k A) = s k (JetRing k A) := by
  rw [← old_s, Scheme.pt.map_map, flip_old]
lemma minus_s : (s k A).map ((flip k A).comp (new k A)) = s k (JetRing k A) := by
  rw [← Scheme.pt.map_map, plus_s, flip_s]

lemma fst_s : (s k (JetRing k A)).map (fst k A) = s k A := by
  rw [← old_s, Scheme.pt.map_map, fst_old, Scheme.pt.map_id]

variable {k A}

lemma sym_jet [IsLocalRing A] (h₂ : IsUnit (2 : A)) (p : G.pt (s k A)) :
    G.map _ (plus_s k A) p + G.map _ (minus_s k A) p =
      G.map _ (old_s k A) p + G.map _ (old_s k A) p := by
  have clean (x : G.pt (s k (JetRing k A))) (hx : G.map _ (flip_s k A) x = x)
      (f : G.alg.X.Raw) : (x.val.eval f).snd = 0 := by
    have xf : x.val.map (flip k A) = x.val := by rw [← val_map _ (flip_s k A), hx]
    have e := x.val.eval_map_of_support_eq (flip k A) f (by rw [xf])
    rw [xf] at e
    apply h₂.smul_eq_zero.mp
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (congrArg TrivSqZeroExt.snd e)
  have step (x y : G.pt (s k (JetRing k A)))
      (hx : G.map _ (flip_s k A) x = x)
      (hy : G.map _ (flip_s k A) y = y)
      (e : G.map _ (fst_s k A) x = G.map _ (fst_s k A) y) : x = y := by
    have h : x.val.map (fst k A) = y.val.map (fst k A) := by
      rw [← val_map _ (fst_s k A), ← val_map _ (fst_s k A), e]
    apply pt.ext
    refine Scheme.pt.eq_of_eval _ _ ?_ fun f => TrivSqZeroExt.ext ?_ ?_
    · rw [← x.val.support_map (fst k A), h, Scheme.pt.support_map]
    · change fst k A _ = fst k A _
      rw [← Scheme.pt.eval_map, h, Scheme.pt.eval_map]
    · rw [clean x hx, clean y hy]
  apply step
  · rw [map_add, add_comm]
    simp [map_map, ← RingHom.comp_assoc, flip_flip]
  · simp [map_map, flip_old]
  · have e : (fst k A).comp ((flip k A).comp (new k A)) = .id _ := RingHom.ext fun _ => rfl
    simp [map_map, e, fst_old, fst_new]

variable (k A)

abbrev jetSD := Diff.over (Prelog.triv _) (algebraMap k (JetRing k A))
abbrev jetD := (jetSD k A).ordinary

lemma jetRel : Relative k (jetD k A) :=
  fun _ => (jetD k A).dx_const ⟨_,rfl⟩

variable {k A}

lemma deriv (h : Relative k E) :
    (jetSD k A).IsOrd (fst k A) (fun j => h.kaehler j.snd) where
  add x y := map_add h.kaehler x.snd y.snd
  mul x y := by simp [TrivSqZeroExt.snd_mul, op_smul_eq_smul]; rfl
  const := by rintro _ ⟨x,rfl⟩; exact map_zero h.kaehler
  chain := False.elim

def vertical (h : Relative k E) : (jetD k A).Forms →+* E.Forms :=
  (Diff.gaMap (deriv h).ordinary.lift).f

lemma vertical_Dx (h : Relative k E) (j) :
    vertical h ((jetD k A).Dx j) = E.ι (h.kaehler j.snd) := by
  rw [vertical, ← Diff.ι_dx, Diff.gaMap_ι, Diff.IsDeriv.lift_dx]

lemma vertical_eval (h : Relative k E) (p : G.pt (s k A)) (ℓ : Dual k G.ratLie)
    {σ : A →+* JetRing k A} (hσ : (s k A).map σ = s k (JetRing k A))
    (c : A) (inc : ∀ a, (σ a).snd = c • D k A a) :
    vertical h ((jetD k A).cdga.d ((jetRel k A).invariant ℓ (G.map σ hσ p))) =
      c • c • E.cdga.d (h.invariant ℓ p) := by
  apply induction_map p ℓ hσ (r := fun x y =>
    vertical h ((jetD k A).cdga.d ((jetD k A).ι ((jetRel k A).kaehler y))) =
      c • c • E.cdga.d (E.ι (h.kaehler x)))
  · intro a b
    simp [Diff.d_smul, vertical_Dx, inc]
  · intro _ _ _ _ ha hb
    simp only [map_add, smul_add, ha, hb]

lemma Relative.closed [IsLocalRing A] (h₂ : IsUnit (2 : A))
    (h : Relative k E) (ℓ : Dual k G.ratLie) (p : G.pt (s k A)) :
    E.cdga.d (h.invariant ℓ p) = 0 := by
  have e := congrArg (fun x =>
    vertical h ((jetD k A).cdga.d ((jetRel k A).invariant ℓ x))) (sym_jet h₂ p)
  simp only [invariant_add, map_add] at e
  rw [vertical_eval _ _ _ _ 1 (fun _ => (one_smul A _).symm),
    vertical_eval _ _ _ _ (-1) (fun _ => (neg_one_smul A _).symm),
    vertical_eval _ _ _ _ 0 (fun _ => (zero_smul A _).symm)] at e
  apply h₂.smul_eq_zero.mp
  simpa [two_smul] using e

end Invariant

end OAI.NumberTheory.Transcendence.AGp
