module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.KummerRoot
public import OAI.NumberTheory.Transcendence.Deep.Et.EtO
public import OAI.NumberTheory.Transcendence.Deep.Integral.GroupsSh
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbArrow

/-! # Kummer cocycles

Concrete cocycle-level Kummer theory for the small étale site.

Given a primitive `n`-th root over `X`, we map a global unit `u` to the
class of **minus** the differential of an `n`-th root in discontinuous
sections. Here we stay at the cocycle level, with
`z.HasKummer u k` the predicate expressing that `k` is such a cocycle.
We prove existence, uniqueness up to boundaries, and functoriality for
pullback and change of roots or coefficients.

The sign is chosen for positive monodromy. We include a transgression lemma:
when pullback along `f` makes `u` an exact power, `f*k` has a primitive
whose change under a deck transformation is the corresponding exponent
of the chosen root.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.KummerRoot

variable {X Y Z : Scheme.{0}} {m n : ℕ}

/-- Kummer data on a scheme. -/
abbrev On (n : ℕ) (X : Scheme.{0}) := KummerRoot n Γ(X, ⊤)

def pull (z : On n Y) (f : X ⟶ Y) : On n X := z.map f.appTop.hom

lemma ζ_pull (z : On n Y) (f : X ⟶ Y) : (z.pull f).ζ = f.appTop z.ζ := rfl

lemma exp_pull (z : On n Y) (f : X ⟶ Y) (a : ZMod n) :
    (z.pull f).exp a = f.unitMap (z.exp a) :=
  z.exp_map f.appTop.hom a

@[simp] lemma pull_id (z : On n X) : z.pull (𝟙 X) = z := rfl

lemma pull_comp (z : On n Z) (f : X ⟶ Y) (g : Y ⟶ Z) :
    z.pull (f ≫ g) = (z.pull g).pull f := rfl

lemma lower_pull (z : On n Y) (f : X ⟶ Y) (h : m ∣ n) :
    (z.pull f).lower h = (z.lower h).pull f :=
  (z.map_lower ..).symm

lemma twist_pull (z : On n Y) (f : X ⟶ Y) (u : (ZMod n)ˣ) :
    (z.pull f).twist u = (z.twist u).pull f :=
  (z.map_twist ..).symm

section
variable {R S : Type} [CommRing R] [CommRing S]

def sp (z : KummerRoot n R) : On n (Sp R) :=
  z.map Sp.global.toRingHom

lemma ζ_sp (z : KummerRoot n R) : z.sp.ζ = Sp.global z.ζ := rfl

lemma pull_sp (z : KummerRoot n R) (f : R →+* S) :
    z.sp.pull (Sp.map f) = (z.map f).sp :=
  KummerRoot.ext (Sp.appTop_map_global ..)

lemma lower_sp (z : KummerRoot n R) (h : m ∣ n) :
    z.sp.lower h = (z.lower h).sp :=
  (z.map_lower ..).symm

lemma twist_sp (z : KummerRoot n R) (u : (ZMod n)ˣ) :
    z.sp.twist u = (z.twist u).sp :=
  (z.map_twist ..).symm

end

/-- The units sheaf (additive). -/
abbrev UnitsSh (X : Scheme.{0}) := (EtO X).unitsAb

abbrev Const (n : ℕ) (X : Scheme.{0}) := AbSh.const (EtSite X) (ZMod n)

def unitsArrow (f : X ⟶ Y) : (UnitsSh Y).Arrow (UnitsSh X) :=
  .ofHom (EtSite.map f) (EtO.map f).unitsAb

abbrev constArrow (n : ℕ) (f : X ⟶ Y) : (Const n Y).Arrow (Const n X) :=
  .const (EtSite.map f) (.id _)

def unitD0 (u : Γ(X, ⊤)ˣ) : (UnitsSh X).D0 :=
  fun x => Additive.ofMul (Units.map x.germ.toMonoidHom u)

lemma unitD0_global (u : Γ(X, ⊤)ˣ) :
    (UnitsSh X).sheets.Global (unitD0 u) :=
  EtO.global_germ (X := X) u.val

@[simp] lemma δ0_unitD0 (u : Γ(X, ⊤)ˣ) : (UnitsSh X).δ0 (unitD0 u) = 0 :=
  (AbSh.δ0_zero_iff ..).mpr (unitD0_global u)

@[simp] lemma unitD0_one : unitD0 (1 : Γ(X, ⊤)ˣ) = 0 :=
  funext fun x => congrArg Additive.ofMul (map_one (Units.map x.germ.toMonoidHom))

lemma unitD0_mul (u v : Γ(X, ⊤)ˣ) : unitD0 (u * v) = unitD0 u + unitD0 v :=
  funext fun x => congrArg Additive.ofMul (map_mul (Units.map x.germ.toMonoidHom) u v)

lemma unitD0_pow (u : Γ(X, ⊤)ˣ) (n : ℕ) : unitD0 (u ^ n) = n • unitD0 u :=
  funext fun x => congrArg Additive.ofMul (map_pow (Units.map x.germ.toMonoidHom) u n)

lemma unitsArrow_unitD0 (f : X ⟶ Y) (u : Γ(Y, ⊤)ˣ) :
    (unitsArrow f).d0 (unitD0 u) = unitD0 (f.unitMap u) := by
  funext x
  apply Additive.toMul.injective
  apply Units.ext
  exact x.germ_naturality f u

lemma unitsArrow_comp_d0 (f : X ⟶ Y) (g : Y ⟶ Z) (s : (UnitsSh Z).D0) :
    (unitsArrow (f ≫ g)).d0 s = (unitsArrow f).d0 ((unitsArrow g).d0 s) := by
  funext x
  apply Additive.toMul.injective
  apply Units.ext
  exact DFunLike.congr_fun (x.mapO_comp f g) ((s (x.push (f ≫ g)) : Additive _).toMul.val)

/-- Sheaf inclusion of the constant cyclic group by the chosen root. -/
def expSh (z : On n X) : (Const n X).Hom (UnitsSh X) :=
  ⟨fun x => {
    toFun := fun a => unitD0 (z.exp a) x
    map_zero' := by rw [exp_zero, unitD0_one]; rfl
    map_add' := fun a b => by rw [exp_add, unitD0_mul]; rfl
  }, Sheets.map_from_const fun a => unitD0_global (z.exp a)⟩

lemma expSh_app (z : On n X) (x : X.GeomPt) (a : ZMod n) :
    z.expSh.app x a = Additive.ofMul ((z.map x.germ).exp a) := by
  rw [exp_map]
  rfl

def powSh (X : Scheme.{0}) (n : ℕ) : (UnitsSh X).Hom (UnitsSh X) :=
  n • AbSh.Hom.id _

lemma powSh_app (x : X.GeomPt) (n : ℕ) (a : (UnitsSh X).stalk x) :
    (powSh X n).app x a = n • a := rfl

lemma powSh_d0 (s : (UnitsSh X).D0) (n : ℕ) :
    (powSh X n).d0 s = n • s := rfl

lemma expSh_injective (z : On n X) (x : X.GeomPt) :
    Function.Injective (z.expSh.app x) := by
  intro a b h
  rw [expSh_app, expSh_app] at h
  exact (z.map x.germ).exp_injective (Additive.ofMul.injective h)

lemma expSh_exact (z : On n X) (x : X.GeomPt) :
    Function.Exact (z.expSh.app x) ((powSh X n).app x) := by
  intro u
  rw [powSh_app]
  change (Additive.toMul (α := x.Oˣ) u)^n = 1 ↔ _
  constructor
  · intro hu
    obtain ⟨a, ha⟩ := (z.map x.germ).exists_exp _ hu
    exact ⟨a, by rw [expSh_app, ha]; rfl⟩
  · rintro ⟨a, rfl⟩
    rw [expSh_app]
    exact (z.map x.germ).exp_pow a

lemma powSh_surjective (z : On n X) (x : X.GeomPt) :
    Function.Surjective ((powSh X n).app x) := by
  intro u
  obtain ⟨v, hv⟩ := pow_surjective (z.map x.germ).invertible (Additive.toMul u)
  exact ⟨Additive.ofMul v, congrArg Additive.ofMul hv⟩

/-- `k` is a Kummer cocycle for `u`, with **negative** differential convention. -/
def HasKummer (z : On n X) (u : Γ(X, ⊤)ˣ) (k : (Const n X).D1) : Prop :=
  z.expSh.Connecting (powSh X n) (unitD0 u) (-k)

lemma hasKummer_iff (z : On n X) (u : Γ(X, ⊤)ˣ) (k : (Const n X).D1) :
    z.HasKummer u k ↔
      ∃ s, n • s = unitD0 u ∧ z.expSh.d1 k = -(UnitsSh X).δ0 s := by
  simp only [HasKummer, AbSh.Hom.Connecting, powSh_d0, map_neg, neg_eq_iff_eq_neg]

lemma exists_hasKummer (z : On n X) (u : Γ(X, ⊤)ˣ) :
    ∃ k, z.HasKummer u k := by
  obtain ⟨k, hk⟩ := z.expSh.exists_connecting (powSh X n)
    z.powSh_surjective z.expSh_exact _ (unitD0_global u)
  exact ⟨-k, by rwa [HasKummer, neg_neg]⟩

lemma HasKummer.cycle {z : On n X} {u : Γ(X, ⊤)ˣ} {k : (Const n X).D1}
    (h : z.HasKummer u k) : (Const n X).δ1 k = 0 := by
  have := AbSh.Hom.Connecting.cycle h z.expSh_injective
  rwa [map_neg, neg_eq_zero] at this

lemma HasKummer.unique_mod {z : On n X} {u : Γ(X, ⊤)ˣ} {k k' : (Const n X).D1}
    (h : z.HasKummer u k) (h' : z.HasKummer u k') :
    ∃ b, (Const n X).δ0 b = k - k' := by
  simpa only [neg_sub_neg] using
    AbSh.Hom.Connecting.unique_mod h' h z.expSh_injective z.expSh_exact

lemma HasKummer.mul {z : On n X} {u v : Γ(X, ⊤)ˣ} {k l : (Const n X).D1}
    (h : z.HasKummer u k) (h' : z.HasKummer v l) :
    z.HasKummer (u * v) (k + l) := by
  rw [hasKummer_iff] at *
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨t, ht, h'⟩ := h'
  refine ⟨s + t, by rw [smul_add, hs, ht, unitD0_mul], ?_⟩
  rw [map_add, h, h', map_add, neg_add]

lemma hasKummer_pow (z : On n X) (u : Γ(X, ⊤)ˣ) :
    z.HasKummer (u ^ n) 0 := by
  rw [hasKummer_iff]
  exact ⟨unitD0 u, (unitD0_pow ..).symm, by simp⟩

lemma nsmul_expSh_d0 (z : On n X) (b : (Const n X).D0) :
    n • z.expSh.d0 b = 0 :=
  (z.expSh.d0_exact (powSh X n) z.expSh_exact (z.expSh.d0 b)).mpr ⟨b, rfl⟩

lemma hasKummer_δ0 (z : On n X) (b : (Const n X).D0) :
    z.HasKummer 1 ((Const n X).δ0 b) := by
  rw [hasKummer_iff]
  refine ⟨-z.expSh.d0 b, ?_, ?_⟩
  · rw [smul_neg, nsmul_expSh_d0, neg_zero, unitD0_one]
  · rw [map_neg, neg_neg, AbSh.Hom.δ0_d0]

lemma HasKummer.of_boundary {z : On n X} {u : Γ(X, ⊤)ˣ} {k k' : (Const n X).D1}
    (h : z.HasKummer u k) (b : (Const n X).D0) (e : (Const n X).δ0 b = k' - k) :
    z.HasKummer u k' := by
  simpa only [one_mul, e, sub_add_cancel] using (z.hasKummer_δ0 b).mul h

lemma expSh_pull (z : On n Y) (f : X ⟶ Y) :
    (z.pull f).expSh.arrow.comp (constArrow n f) =
      (unitsArrow f).comp z.expSh.arrow := by
  refine AbSh.Arrow.ext_apply ?_ ?_
  · exact (Geom.comp_id _).trans (Geom.id_comp _).symm
  intro x _ a
  change unitD0 ((z.pull f).exp a) x =
    (unitsArrow f).d0 (unitD0 (z.exp a)) x
  rw [exp_pull, unitsArrow_unitD0]

lemma expSh_pull_d0 (z : On n Y) (f : X ⟶ Y) (b : (Const n Y).D0) :
    (z.pull f).expSh.d0 ((constArrow n f).d0 b) =
      (unitsArrow f).d0 (z.expSh.d0 b) := by
  rw [← AbSh.Hom.arrow_d0, ← AbSh.Arrow.comp_d0, expSh_pull]
  rfl

lemma expSh_pull_d1 (z : On n Y) (f : X ⟶ Y) (k : (Const n Y).D1) :
    (z.pull f).expSh.d1 ((constArrow n f).d1 k) =
      (unitsArrow f).d1 (z.expSh.d1 k) := by
  rw [← AbSh.Hom.arrow_d1, ← AbSh.Arrow.comp_d1, expSh_pull,
    AbSh.Arrow.comp_d1, AbSh.Hom.arrow_d1]

lemma HasKummer.pull {z : On n Y} {u : Γ(Y, ⊤)ˣ} {k : (Const n Y).D1}
    (h : z.HasKummer u k) (f : X ⟶ Y) :
    (z.pull f).HasKummer (f.unitMap u) ((constArrow n f).d1 k) := by
  rw [hasKummer_iff] at h ⊢
  obtain ⟨s, hs, h⟩ := h
  refine ⟨(unitsArrow f).d0 s, ?_, ?_⟩
  · rw [← map_nsmul, hs, unitsArrow_unitD0]
  · rw [expSh_pull_d1, h, map_neg, AbSh.Arrow.δ0_d0]

lemma HasKummer.post {z : On n X} {u : Γ(X, ⊤)ˣ} {k : (Const n X).D1}
    (h : z.HasKummer u k)
    (z' : On m X) (g : ZMod n →+ ZMod m)
    (d : ℕ) (hd : m * d = n) (hg : ∀ a, z'.exp (g a) = z.exp a ^ d) :
    z'.HasKummer u ((AbSh.Hom.const _ g).d1 k) := by
  have e : z'.expSh.comp (AbSh.Hom.const _ g) = (powSh X d).comp z.expSh := by
    refine AbSh.Hom.ext (funext fun x => AddMonoidHom.ext fun a => ?_)
    change unitD0 (z'.exp (g a)) x = d • unitD0 (z.exp a) x
    rw [hg, unitD0_pow]
    rfl
  rw [hasKummer_iff] at h ⊢
  obtain ⟨s, hs, h⟩ := h
  refine ⟨(powSh X d).d0 s, ?_, ?_⟩
  · rw [powSh_d0, ← mul_smul, hd, hs]
  · rw [← AbSh.Hom.comp_d1, e, AbSh.Hom.comp_d1, h, map_neg, AbSh.Hom.δ0_d0]

lemma HasKummer.lower {z : On n X} {u : Γ(X, ⊤)ˣ} {k : (Const n X).D1}
    (h : z.HasKummer u k) (hm : m ∣ n) :
    (z.lower hm).HasKummer u
      ((AbSh.Hom.const _ (ZMod.castHom hm (ZMod m)).toAddMonoidHom).d1 k) :=
  h.post _ _ _ (Nat.mul_div_cancel' hm) (z.exp_lower hm)

lemma HasKummer.untwist {z : On n X} {u : Γ(X, ⊤)ˣ} {k : (Const n X).D1}
    {a : (ZMod n)ˣ} (h : (z.twist a).HasKummer u k) :
    z.HasKummer u ((AbSh.Hom.const _ (AddMonoidHom.mulLeft (a : ZMod n))).d1 k) := by
  refine h.post _ _ 1 (Nat.mul_one n) (fun b => ?_)
  change z.exp (a * b) = _
  rw [mul_comm, pow_one, exp_twist]

/-- Transgression of Kummer cocycles. -/
lemma HasKummer.transgression {z : On n Y} {u : Γ(Y, ⊤)ˣ} {k : (Const n Y).D1}
    (h : z.HasKummer u k)
    (f : X ⟶ Y) (v : Γ(X, ⊤)ˣ) (hv : v ^ n = f.unitMap u) :
    ∃ b : (Const n X).D0,
      (Const n X).δ0 b = (constArrow n f).d1 k ∧
      ∀ (τ : X ⟶ X), τ ≫ f = f →
        ∀ a, τ.unitMap v = (z.pull f).exp a * v →
          (constArrow n τ).d0 b - b = (fun _ => a) := by
  obtain ⟨s, hs, h⟩ := (hasKummer_iff ..).mp h
  obtain ⟨b, hb⟩ := ((z.pull f).expSh.d0_exact (powSh X n) (z.pull f).expSh_exact
    (unitD0 v - (unitsArrow f).d0 s)).mp (by
      rw [powSh_d0, smul_sub, ← unitD0_pow, hv,
        ← map_nsmul, hs, unitsArrow_unitD0, sub_self])
  refine ⟨b, ?_, ?_⟩
  · apply (z.pull f).expSh.d1_injective (z.pull f).expSh_injective
    rw [← AbSh.Hom.δ0_d0, hb, map_sub, δ0_unitD0, AbSh.Arrow.δ0_d0,
        zero_sub, expSh_pull_d1, h, map_neg]
  · intro τ hτ a ha
    have e : (z.pull f).pull τ = z.pull f := by rw [← pull_comp, hτ]
    have hb' := expSh_pull_d0 (z.pull f) τ b
    rw [e] at hb'
    apply (z.pull f).expSh.d0_injective (z.pull f).expSh_injective
    rw [map_sub, hb', hb, map_sub, ← unitsArrow_comp_d0, hτ,
      unitsArrow_unitD0, ha, unitD0_mul, sub_sub_sub_cancel_right, add_sub_cancel_right]
    rfl

end OAI.NumberTheory.Transcendence.KummerRoot
