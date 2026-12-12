module

public import OAI.NumberTheory.Transcendence.Deep.Et.Cohom
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.KummerCocycle
public import OAI.NumberTheory.Transcendence.Geo.Topos.SingleColumns

/-!
# Kummer classes

From explicit Kummer cocycles we produce classes
`KummerRoot.kummer` in étale cohomology, and characterize all
representatives (`hasKummer_iff_kummer`).
-/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

variable {X Y : Scheme.{0}}

namespace Et

variable {A : Type*} {B : Type*} [AddCommGroup A] [AddCommGroup B]

attribute [local irreducible] CxSh.Arrow.rg CxSh.Hom.rg

lemma constantE0_pull (f : X ⟶ Y) (k : (cochain A Y).E 0) :
    AbSh.constantE0 _ _ ((pull A f).f 0 k) =
      (AbSh.Arrow.const (EtSite.map f) (.id A)).d0 (AbSh.constantE0 _ _ k) := by
  rw [← AbSh.constantE0_rg]
  rfl

lemma constantE1_pull (f : X ⟶ Y) (k : (cochain A Y).E 1) :
    AbSh.constantE1 _ _ ((pull A f).f 1 k) =
      (AbSh.Arrow.const (EtSite.map f) (.id A)).d1 (AbSh.constantE1 _ _ k) := by
  rw [← AbSh.constantE1_rg]
  rfl

lemma constantE0_post (g : A →+ B) (k : (cochain A X).E 0) :
    AbSh.constantE0 _ _ ((post X g).f 0 k) =
      (AbSh.Hom.const _ g).d0 (AbSh.constantE0 _ _ k) := by
  rw [post, ← CxSh.Hom.rg_arrow, ← AbSh.Hom.arrow_d0]
  exact AbSh.constantE0_rg (.id _) g k

lemma constantE1_post (g : A →+ B) (k : (cochain A X).E 1) :
    AbSh.constantE1 _ _ ((post X g).f 1 k) =
      (AbSh.Hom.const _ g).d1 (AbSh.constantE1 _ _ k) := by
  rw [post, ← CxSh.Hom.rg_arrow, ← AbSh.Hom.arrow_d1]
  exact AbSh.constantE1_rg (.id _) g k

lemma constantE0_aug (X : Scheme.{0}) (a : A) :
    AbSh.constantE0 _ _ (aug X a) = fun _ => a := by
  rw [aug_def, augMap, Cx.Hom.comp_f, AddMonoidHom.comp_apply, AbSh.constantE0,
    CxSh.AsSingle.low0_front, CxSh.front_into]
  rfl

end Et

attribute [local irreducible] CxSh.Arrow.rg CxSh.Hom.rg

namespace KummerRoot

variable {m n : ℕ}

private lemma exists_kummer (z : On n X) (u : Γ(X, ⊤)ˣ) :
    ∃ c : Et.cohom (ZMod n) X 1, ∀ k : (Et.cochain (ZMod n) X).E 1,
      (z.HasKummer u (AbSh.constantE1 _ _ k) ↔
        (Et.cochain (ZMod n) X).Cycle k ∧ (Et.cochain (ZMod n) X).cl k = c) := by
  obtain ⟨a, ha⟩ := z.exists_hasKummer u
  obtain ⟨b, rfl⟩ := (AbSh.constantE1 (EtSite X) (ZMod n)).surjective a
  have hb := (AbSh.cycle_iff_constantE1 b).mpr ha.cycle
  refine ⟨(Et.cochain (ZMod n) X).cl b, fun k => ⟨fun h => ?_, ?_⟩⟩
  · have hk := (AbSh.cycle_iff_constantE1 k).mpr h.cycle
    refine ⟨hk, ?_⟩
    rw [Cx.cl_eq_cl hk hb, AbSh.bdry_iff_constantE1, map_sub]
    exact h.unique_mod ha
  · rintro ⟨hk, e⟩
    rw [Cx.cl_eq_cl hk hb, AbSh.bdry_iff_constantE1, map_sub] at e
    exact e.elim ha.of_boundary

/-- Kummer class of a unit, normalized by `z`. The sign convention
is that for the standard primitive root over ℂ, this class for the
coordinate on the multiplicative group evaluates to one around the
positive loop. -/
def kummer (z : On n X) (u : Γ(X, ⊤)ˣ) : Et.cohom (ZMod n) X 1 :=
  (exists_kummer z u).choose

lemma hasKummer_iff_kummer (z : On n X) (u : Γ(X, ⊤)ˣ) (k : (Et.cochain (ZMod n) X).E 1) :
    z.HasKummer u (AbSh.constantE1 _ _ k) ↔
      (Et.cochain (ZMod n) X).Cycle k ∧ (Et.cochain (ZMod n) X).cl k = z.kummer u :=
  (exists_kummer z u).choose_spec k

lemma kummer_mul (z : On n X) (u v : Γ(X, ⊤)ˣ) :
    z.kummer (u * v) = z.kummer u + z.kummer v := by
  obtain ⟨k, hk, he⟩ := Cx.cl_surj (z.kummer u)
  obtain ⟨l, hl, hf⟩ := Cx.cl_surj (z.kummer v)
  rw [← he, ← hf, ← Cx.cl_add hk hl]
  refine ((hasKummer_iff_kummer ..).mp ?_).2.symm
  rw [map_add]
  exact ((hasKummer_iff_kummer ..).mpr ⟨hk, he⟩).mul
    ((hasKummer_iff_kummer ..).mpr ⟨hl, hf⟩)

@[simp] lemma kummer_one (z : On n X) : z.kummer 1 = 0 := by
  simpa only [one_mul, left_eq_add] using z.kummer_mul 1 1

lemma kummer_inv (z : On n X) (u : Γ(X, ⊤)ˣ) :
    z.kummer u⁻¹ = -z.kummer u := by
  rw [eq_neg_iff_add_eq_zero, ← kummer_mul, inv_mul_cancel, kummer_one]

lemma kummer_pow (z : On n X) (u : Γ(X, ⊤)ˣ) (a : ℕ) :
    z.kummer (u ^ a) = a • z.kummer u := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ, kummer_mul, ih, succ_nsmul]

lemma pull_kummer (z : On n Y) (u : Γ(Y, ⊤)ˣ) (f : X ⟶ Y) :
    (Et.pull (ZMod n) f).H 1 (z.kummer u) = (z.pull f).kummer (f.unitMap u) := by
  obtain ⟨k, hk, he⟩ := Cx.cl_surj (z.kummer u)
  rw [← he, Cx.Hom.H_cl _ hk]
  refine ((hasKummer_iff_kummer ..).mp ?_).2
  rw [Et.constantE1_pull]
  exact ((hasKummer_iff_kummer ..).mpr ⟨hk, he⟩).pull f

lemma post_kummer (z : On n X) (u : Γ(X, ⊤)ˣ)
    (z' : On m X) (g : ZMod n →+ ZMod m)
    (d : ℕ) (hd : m * d = n) (hg : ∀ a, z'.exp (g a) = z.exp a ^ d) :
    (Et.post X g).H 1 (z.kummer u) = z'.kummer u := by
  obtain ⟨k, hk, he⟩ := Cx.cl_surj (z.kummer u)
  rw [← he, Cx.Hom.H_cl _ hk]
  refine ((hasKummer_iff_kummer ..).mp ?_).2
  rw [Et.constantE1_post]
  exact ((hasKummer_iff_kummer ..).mpr ⟨hk, he⟩).post z' g d hd hg

lemma kummer_lower (z : On n X) (u : Γ(X, ⊤)ˣ) (h : m ∣ n) :
    (z.lower h).kummer u =
      (Et.post X (ZMod.castHom h (ZMod m)).toAddMonoidHom).H 1 (z.kummer u) :=
  (z.post_kummer u _ _ _ (Nat.mul_div_cancel' h) (z.exp_lower h)).symm

lemma kummer_twist (z : On n X) (u : Γ(X, ⊤)ˣ) (a : (ZMod n)ˣ) :
    (z.twist a).kummer u = (↑(a⁻¹) : ZMod n) • z.kummer u := by
  rw [← Cx.smulMap_H_apply, ← Et.post_smul]
  refine (z.post_kummer u _ _ _ (Nat.mul_one n) (fun b => ?_)).symm
  change (z.twist a).exp (↑(a⁻¹) * b) = _
  rw [pow_one, exp_twist, mul_comm _ (a : ZMod n), ← mul_assoc, Units.mul_inv, one_mul]

/-- Kummer transgression at the cochain level. -/
lemma primitive (z : On n Y) (u : Γ(Y, ⊤)ˣ)
    {k : (Et.cochain (ZMod n) Y).E 1} (hk : (Et.cochain (ZMod n) Y).Cycle k)
    (he : (Et.cochain (ZMod n) Y).cl k = z.kummer u)
    (f : X ⟶ Y) (v : Γ(X, ⊤)ˣ) (hv : v ^ n = f.unitMap u) :
    ∃ b : (Et.cochain (ZMod n) X).E 0,
      (Et.cochain (ZMod n) X).d (i := 0) (j := 1) (by decide) b = (Et.pull _ f).f 1 k ∧
      ∀ (τ : X ⟶ X), τ ≫ f = f →
        ∀ a, τ.unitMap v = (z.pull f).exp a * v →
          (Et.pull _ τ).f 0 b - b = Et.aug X a := by
  obtain ⟨b, hb, hτ⟩ :=
    ((hasKummer_iff_kummer ..).mpr ⟨hk, he⟩).transgression f v hv
  obtain ⟨b, rfl⟩ := (AbSh.constantE0 (EtSite X) (ZMod n)).surjective b
  refine ⟨b, ?_, ?_⟩
  · apply (AbSh.constantE1 (EtSite X) (ZMod n)).injective
    exact (AbSh.constantE1_d b).trans (hb.trans (Et.constantE1_pull f k).symm)
  · intro τ h a ha
    apply (AbSh.constantE0 (EtSite X) (ZMod n)).injective
    rw [map_sub, Et.constantE0_pull, Et.constantE0_aug]
    exact hτ τ h a ha

end KummerRoot
end OAI.NumberTheory.Transcendence
