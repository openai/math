module

public import OAI.NumberTheory.Transcendence.Arith.Adele.Norm
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import OAI.NumberTheory.Transcendence.Arith.Place.BaseField
import OAI.NumberTheory.Transcendence.Arith.Cyclo.Rat
import OAI.NumberTheory.Transcendence.Arith.Adele.Global

/-!
# Cyclotomic idèle character

Defined on ℚ then pulled back by norm. On finite units × arch at
base ℚ, take sign at ∞ divided by p-component, then extend
trivially on principal idèles. Arithmetic convention:
uniformizers at v not dividing p map to N(v).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Idele

open NumberField Place.Infinity

variable (p : ℕ) [Fact p.Prime]

namespace CycloRat

private def inf : InfinitePlace ℚ := Classical.ofNonempty

private def sgn : Idele ℚ →* ℚ_[p]ˣ :=
  (Units.map (Int.castRingHom _).toMonoidHom).comp ((sign inf).comp (eval (.inf inf)))

variable {p}

private def proj (v : PPlace ℚ p) : Idele ℚ →* ℚ_[p]ˣ :=
  (Units.map v.ratEquiv.toMonoidHom).comp (eval v.place)

private lemma proj_eq (v : PPlace ℚ p) (x : Idele ℚ) :
    (proj v x : ℚ_[p]) = v.ratEquiv (x v.place) := rfl

private lemma proj_diag (v : PPlace ℚ p) (a : ℚˣ) :
    (proj v (diag a) : ℚ_[p]) = ((a : ℚ) : ℚ_[p]) :=
  v.ratEquiv_algebraMap _

variable (p)

private lemma sgn_eq (x : Idele ℚ) :
    (sgn p x : ℚ_[p]) = ((sign inf (x (.inf inf)) : ℤ) : ℚ_[p]) := rfl

private def ratio : restricted ℚ ∅ →* ℚ_[p]ˣ :=
  (sgn p / proj Classical.ofNonempty).comp (restricted ℚ ∅).subtype

private lemma ratio_diag (a : ℚˣ) (ha : diag a ∈ restricted ℚ ∅) :
    ratio p ⟨diag a, ha⟩ = 1 := by
  change sgn p (diag a) / proj _ (diag a) = 1
  rw [div_eq_one]
  rcases pm_of_diag_restricted_rat ha with rfl | rfl
  · simp
  · apply Units.ext
    have hm : diag (-1) (.inf inf) = -1 := by ext; simp
    rw [sgn_eq, hm, sign_neg_one, proj_diag]
    · simp
    · exact ⟨inf.embedding, ComplexEmbedding.isReal_iff.mpr (Subsingleton.elim _ _), inf.mk_embedding⟩

private def rat : Idele ℚ →* ℚ_[p]ˣ :=
  extend clears_rat_empty.clearsPow (ratio p) (ratio_diag p)

private lemma rat_diag (a : ℚˣ) : rat p (diag a) = 1 := extend_diag ..

private lemma continuous_rat : Continuous (rat p) := by
  refine continuous_extend _ _ _ ?_
  have hs : Continuous (sgn p) := by
    unfold sgn
    exact (Units.continuous_map continuous_of_discreteTopology).comp
      ((continuous_sign _).comp (continuous_eval _))
  have hp (v : PPlace ℚ p) : Continuous (proj v) :=
    (Units.continuous_map (f := v.ratEquiv.toMonoidHom) v.isometry_ratEquiv.continuous).comp
      (continuous_eval _)
  exact (hs.div' (hp Classical.ofNonempty)).comp continuous_subtype_val

variable {p}

private lemma via (v : PPlace ℚ p) (x : Idele ℚ) (hx : x ∈ restricted ℚ ∅) :
    rat p x = sgn p x / proj v x := by
  rw [Subsingleton.elim v Classical.ofNonempty]
  exact (extend_apply clears_rat_empty.clearsPow (ratio p) (ratio_diag p) ⟨x,hx⟩).trans (pow_one _)

variable (p)

private lemma norm_rat (x : Idele ℚ) : ‖(rat p x : ℚ_[p])‖ = 1 := by
  obtain ⟨y, hy, a, rfl⟩ := clears_rat_empty.factor x
  let v : PPlace ℚ p := Classical.ofNonempty
  rw [map_mul, rat_diag, mul_one, via v y hy, Units.val_div_eq_div_val, norm_div,
    proj_eq, sgn_eq, v.norm_ratEquiv]
  have h : ‖(y v.place : v.place.Completion)‖ = 1 :=
    (Place.mem_subgroup_fin ..).mp (mem_level.mp hy v.place (by simp [PPlace.place]))
  rw [h, div_one]
  rcases Int.units_eq_one_or (sign inf (y (.inf inf))) with h | h <;> simp [h]

private lemma rat_inf (w : InfinitePlace ℚ) (x : (Place.inf w).Completionˣ) :
    (rat p (single _ x) : ℚ_[p]) = ((sign w x : ℤ) : ℚ_[p]) := by
  have he : w = inf := Place.inf.inj (Place.rat_base_injective rfl)
  subst w
  rw [via (v := Classical.ofNonempty), Units.val_div_eq_div_val, proj_eq, sgn_eq, single_same,
    single_ne (by intro h; cases h), Units.val_one, map_one, div_one]
  exact (single_mem_level _).mpr fun _ => by simp

private lemma sgn_base (v : FinPlace ℚ) : sgn p (diag (base v)) = 1 := by
  ext
  have h : sign inf (diag (base v) (.inf inf)) = 1 := by
    rw [Place.Infinity.sign_eq_one_iff]
    intro hv
    rw [diag_apply_val, base, Units.val_mk0, map_natCast, map_natCast]
    exact_mod_cast v.resPrime.property.pos
  simp [sgn_eq, h]

variable {p}

private lemma rat_fin (v : FinPlace ℚ) (x : v.place.Completionˣ) (w : PPlace ℚ p) :
    (rat p (single _ x) : ℚ_[p]) =
      (v.asIdeal.absNorm : ℚ_[p]) ^ v.ord x / proj w (single _ x) := by
  have hs : sgn p (single _ x) = 1 := by
    apply Units.ext
    rw [sgn_eq, single_ne (by simp), map_one]
    simp
  have h := via w _ (unitized v x)
  rw [map_div, rat_diag, div_one, map_div, hs, map_div, map_zpow, map_zpow, sgn_base, one_zpow,
    div_one, one_div, inv_div] at h
  rw [h, Units.val_div_eq_div_val, map_zpow, Units.val_zpow_eq_zpow_val, proj_diag,
    base, Units.val_mk0, Rat.cast_natCast, absNorm]

end CycloRat

open CycloRat

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

private def atRat : Idele K →* ℚ_[p]ˣ :=
  (rat p).comp (normMap (algebraMap ℚ K))

private def unitVal : Idele K →* ℤ_[p] where
  toFun x := ⟨atRat p x, (norm_rat p _).le⟩
  map_one' := Subtype.ext (congrArg Units.val (map_one (atRat p (K := K))))
  map_mul' x y := Subtype.ext (congrArg Units.val (map_mul (atRat p) x y))

/-- Cyclotomic idèle character, arithmetic convention. -/
def cyclo : Idele K →* ℤ_[p]ˣ := (unitVal p).toHomUnits

private lemma cyclo_eq (x : Idele K) :
    ((cyclo p x : ℤ_[p]) : ℚ_[p]) =
      rat p (normMap (algebraMap ℚ K) x) := rfl

lemma continuous_cyclo : Continuous (cyclo p (K := K)) := by
  have hv : Continuous (unitVal p (K := K)) :=
    ((Units.continuous_val.comp (continuous_rat p)).comp (continuous_normMap _)).subtype_mk _
  exact Units.continuous_iff.mpr ⟨hv,hv.comp continuous_inv⟩

lemma cyclo_eq_one_of_norm (x : Idele K) (h : normMap (algebraMap ℚ K) x ∈ diag.range) :
    cyclo p x = 1 := by
  obtain ⟨a, ha⟩ := h
  apply Units.ext; apply Subtype.ext
  rw [cyclo_eq, ← ha, rat_diag]; rfl

@[simp] lemma cyclo_diag (x : Kˣ) : cyclo p (diag x) = 1 :=
  cyclo_eq_one_of_norm p _ (by rw [normMap_diag]; exact ⟨_, rfl⟩)

lemma cyclo_normMap (f : K →+* L) (x : Idele L) :
    cyclo p (normMap f x) = cyclo p x := by
  apply Units.ext; apply Subtype.ext
  rw [cyclo_eq, cyclo_eq, ← MonoidHom.comp_apply (normMap _), ← normMap_comp,
    Subsingleton.elim (f.comp _) (algebraMap ℚ L)]

lemma cyclo_inf (v : InfinitePlace K) (x : (Place.inf v).Completionˣ) :
    (cyclo p (single _ x) : ℤ_[p]) = (sign v x : ℤ) := by
  apply Subtype.ext
  rw [cyclo_eq, normMap_single (Place.comap_inf _ _), rat_inf, sign_normMap,
    PadicInt.coe_intCast]

lemma cyclo_inf_neg_one {v : InfinitePlace K} (hv : v.IsReal) :
    cyclo p (single (.inf v) (-1)) = -1 := by
  apply Units.ext
  rw [cyclo_inf, sign_neg_one hv]
  simp

variable {p}

private lemma cyclo_fin_aux (u : PPlace ℚ p) {w : FinPlace ℚ} {v : FinPlace K}
    (h : v.place.comap (algebraMap ℚ K) = w.place) (x : v.place.Completionˣ) :
    ((cyclo p (single _ x) : ℤ_[p]) : ℚ_[p]) =
      (v.asIdeal.absNorm : ℚ_[p]) ^ v.ord x /
        u.ratEquiv (single _ (Place.normMap h x) u.place) := by
  have hw : v.comap (algebraMap ℚ K) = w := Place.fin.inj h
  rw [cyclo_eq, normMap_single h, rat_fin _ _ u, proj_eq, FinPlace.ord_normMap,
      FinPlace.absNorm_relF hw, Nat.cast_pow, zpow_mul, zpow_natCast]

lemma cyclo_away {v : FinPlace K} (hv : v.resPrime.val ≠ p) (x : v.place.Completionˣ) :
    ((cyclo p (single _ x) : ℤ_[p]) : ℚ_[p]) =
      (v.asIdeal.absNorm : ℚ_[p]) ^ v.ord x := by
  let u : PPlace ℚ p := Classical.ofNonempty
  have h : u.place ≠ (v.comap (algebraMap ℚ K)).place := by
    intro e
    have eu : u.val = _ := Place.fin.inj e
    exact hv (by simpa [eu] using u.property)
  rw [cyclo_fin_aux u (Place.comap_fin _ _), single_ne h, Units.val_one, map_one, div_one]

lemma cyclo_p (v : PPlace K p) (x : v.place.Completionˣ) :
    ((cyclo p (single _ x) : ℤ_[p]) : ℚ_[p]) =
      (v.val.asIdeal.absNorm : ℚ_[p]) ^ v.val.ord x /
        Algebra.norm ℚ_[p] (x : v.place.Completion) := by
  let u : PPlace ℚ p := Classical.ofNonempty
  erw [cyclo_fin_aux u (v := v.val) (w := u.val) (u.rat_comap v), single_same,
    PPlace.ratEquiv_normMap (u.rat_comap v)]

end OAI.NumberTheory.Transcendence.Arith.Idele
