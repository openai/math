module

public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
Ideals under base change and division by a regular element.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip


variable {R S R' S' : Type*} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']

lemma map_principal (f : R →+* S) (x : R) :
    Ideal.map f (Ideal.span {x}) = Ideal.span {f x} := by
  rw [Ideal.map_span, Set.image_singleton]

lemma fg_principal (x : R) : (Ideal.span {x}).FG := Submodule.fg_span_singleton x

lemma ker_le_comap (f : R →+* S) (I : Ideal S) : RingHom.ker f ≤ I.comap f :=
  fun _ hx => Ideal.mem_comap.mpr ((RingHom.mem_ker.mp hx).symm ▸ I.zero_mem)

lemma fg_comap {f : R →+* S} (hs : Function.Surjective f) (hk : (RingHom.ker f).FG)
    {I : Ideal S} (hi : I.FG) : (I.comap f).FG := by
  apply Ideal.fg_of_fg_map_of_fg_inf_ker_of_surjective _ _ hs
  · rwa [Ideal.map_comap_of_surjective f hs]
  · rwa [inf_eq_right.mpr (ker_le_comap f I)]

/-- Base change of a quotient. -/
lemma map_comap {f : R →+* S} {g : R' →+* S'}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (a : R →+* R') (b : S →+* S') (h : g.comp a = b.comp f)
    (hk : Ideal.map a (RingHom.ker f) = RingHom.ker g) (I : Ideal S) :
    Ideal.map a (I.comap f) = (Ideal.map b I).comap g := by
  calc
    _ = (Ideal.map g (Ideal.map a (I.comap f))).comap g := by
      symm
      rw [Ideal.comap_map_of_surjective' _ hg, ← hk]
      exact sup_eq_left.mpr (Ideal.map_mono (ker_le_comap f I))
    _ = _ := by
      rw [Ideal.map_map, h, ← Ideal.map_map, Ideal.map_comap_of_surjective _ hf]

abbrev Modulo (x : R) := R ⧸ Ideal.span {x}
abbrev reduce (x : R) : R →+* Modulo x := Ideal.Quotient.mk _

lemma reduce_surj (x : R) : Function.Surjective (reduce x) :=
  Ideal.Quotient.mk_surjective

lemma reduce_ker (x : R) : RingHom.ker (reduce x) = Ideal.span {x} :=
  Ideal.ext fun _ => RingHom.mem_ker.trans Ideal.Quotient.eq_zero_iff_mem

lemma reduce_zero {x y : R} : reduce x y = 0 ↔ x ∣ y :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

def modLift (f : R →+* S) {x : R} (hx : f x = 0) : Modulo x →+* S :=
  Ideal.Quotient.lift _ f
    (show Ideal.span {x} ≤ RingHom.ker f from (Ideal.span_singleton_le_iff_mem _).mpr hx)

lemma modLift_reduce (f : R →+* S) {x : R} (hx : f x = 0) (y : R) :
    modLift f hx (reduce _ y) = f y := rfl

lemma fg_unmod {x : R} {I : Ideal (Modulo x)} (h : I.FG) :
    (I.comap (reduce x)).FG :=
  fg_comap (reduce_surj x) (by rw [reduce_ker]; exact fg_principal x) h

lemma map_unmod (a : R →+* S) {x : R} {y : S} (hxy : Ideal.span {a x} = Ideal.span {y})
    (b : Modulo x →+* Modulo y) (h : ∀ z, b (reduce x z) = reduce y (a z))
    (I : Ideal (Modulo x)) :
    Ideal.map a (I.comap (reduce x)) = (Ideal.map b I).comap (reduce y) :=
  map_comap (reduce_surj _) (reduce_surj _) _ _ (RingHom.ext fun z => (h z).symm)
    (by rw [reduce_ker, reduce_ker, map_principal, hxy]) I

lemma regular_of_dvd {x y : R} (hy : IsLeftRegular y) (h : x ∣ y) :
    IsLeftRegular x := by
  obtain ⟨z, rfl⟩ := h
  rw [mul_comm] at hy
  exact hy.of_mul

lemma regular_of_dvd_pow {x y : R} {n : ℕ} (hy : IsLeftRegular y) (h : x ∣ y^n) :
    IsLeftRegular x :=
  regular_of_dvd (hy.pow _) h

def times (x : R) : R →ₗ[R] R where
  toFun y := x * y
  map_add' := mul_add x
  map_smul' y z := mul_left_comm x y z

/-- Colon by the principal ideal `(x)`. -/
def residual (x : R) (I : Ideal R) : Ideal R := Submodule.comap (times x) I

lemma mem_residual {x y : R} {I : Ideal R} :
    y ∈ residual x I ↔ x * y ∈ I := Iff.rfl

lemma prod_residual {x : R} {I : Ideal R} (h : I ≤ Ideal.span {x}) :
    Ideal.span {x} * residual x I = I := by
  ext y
  rw [Ideal.mem_span_singleton_mul]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hy
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp (h hy)
    exact ⟨z, hy, rfl⟩

lemma residual_prod {x : R} (hx : IsLeftRegular x) (I : Ideal R) :
    residual x (Ideal.span {x} * I) = I := by
  ext y
  rw [mem_residual, Ideal.mem_span_singleton_mul]
  exact ⟨fun ⟨_,hz,e⟩ => hx e ▸ hz, fun hy => ⟨_,hy,rfl⟩⟩

lemma fg_residual {x : R} {I : Ideal R} (hx : IsLeftRegular x)
    (h : I ≤ Ideal.span {x}) (hi : I.FG) : (residual x I).FG := by
  apply Submodule.fg_of_fg_map_injective (times x) hx
  have : Submodule.map (times x) (residual x I) = Ideal.span {x} * residual x I :=
    Submodule.ext fun _ => Ideal.mem_span_singleton_mul.symm
  rwa [this, prod_residual h]

lemma map_residual (a : R →+* S) {x : R} {y : S} {I : Ideal R}
    (h : I ≤ Ideal.span {x}) (hxy : Ideal.span {a x} = Ideal.span {y})
    (hy : IsLeftRegular y) :
    Ideal.map a (residual x I) = residual y (Ideal.map a I) := by
  have := congrArg (Ideal.map a) (prod_residual h)
  rw [Ideal.map_mul, map_principal, hxy] at this
  rw [← this, residual_prod hy]

lemma comap_principal {f : R →+* S} (hf : Function.Surjective f) (x : R) :
    (Ideal.span {f x}).comap f = Ideal.span {x} ⊔ RingHom.ker f := by
  rw [← map_principal, Ideal.comap_map_of_surjective' _ hf]

/-- Abstract multiplicative map with isomorphism modulo a parameter.
Here and in this folder, the convention is that `t` maps to `lift t`. -/
structure Ferry {R : Type*} [CommRing R] (t : R) (S : Type*) [CommRing S] where
  lift : R →*₀ S
  residue : S →+* Modulo t
  round (x : R) : residue (lift x) = reduce t x
  ker : RingHom.ker residue = Ideal.span {lift t}

namespace Ferry
variable {t : R} (f : Ferry t S)

lemma residue_surj : Function.Surjective f.residue := by
  intro y
  obtain ⟨x,rfl⟩ := reduce_surj t y
  exact ⟨_, f.round x⟩

/-- Pullback ideal over the common quotient. -/
def land (J : Ideal S) : Ideal R :=
  (Ideal.map f.residue J).comap (reduce t)

lemma land_fg {J : Ideal S} (hj : J.FG) : (f.land J).FG :=
  fg_unmod (Ideal.FG.map hj _)

lemma mem_land {J : Ideal S} {x : R} :
    x ∈ f.land J ↔ f.lift x ∈ J ⊔ Ideal.span {f.lift t} := by
  rw [← f.ker, ← Ideal.comap_map_of_surjective' _ f.residue_surj]
  rw [Ideal.mem_comap, f.round]
  rfl

lemma land_mem (J : Ideal S) : t ∈ f.land J :=
  f.mem_land.mpr (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))

lemma central {J : Ideal S} {b : R} (h : f.land J = Ideal.span {b}) :
    J ⊔ Ideal.span {f.lift t} = Ideal.span {f.lift b} := by
  have ht := f.land_mem J
  rw [h, Ideal.mem_span_singleton] at ht
  have hh := congrArg (Ideal.map (reduce t)) h
  rw [land, Ideal.map_comap_of_surjective _ (reduce_surj t), map_principal, ← f.round] at hh
  rw [← f.ker, ← Ideal.comap_map_of_surjective' _ f.residue_surj, hh,
      comap_principal f.residue_surj, f.ker, sup_eq_left, Ideal.span_singleton_le_span_singleton]
  exact map_dvd f.lift ht

lemma natural_residue {t' : R'} (g : Ferry t' S')
    (a : R →+* R') (b : S →+* S') (ht : a t = t')
    (h : ∀ x, g.lift (a x) = b (f.lift x)) :
    ∃ c : Modulo t →+* Modulo t', (∀ x, c (reduce _ x) = reduce _ (a x)) ∧
      c.comp f.residue = g.residue.comp b := by
  let k := g.residue.comp b
  have hf : RingHom.ker f.residue ≤ RingHom.ker k := by
    rw [f.ker, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change g.residue (b (f.lift t)) = _
    rw [← h, g.round, reduce_zero, ht]
  let c := RingHom.liftOfSurjective f.residue f.residue_surj ⟨k,hf⟩
  have hc (x : S) : c (f.residue x) = g.residue (b x) :=
    RingHom.liftOfSurjective_comp_apply _ _ _ x
  refine ⟨c, fun x => ?_, RingHom.ext hc⟩
  rw [← f.round, hc, ← h, g.round]

lemma map_land {t' : R'} (g : Ferry t' S')
    (a : R →+* R') (b : S →+* S') (ht : a t = t')
    (h : ∀ x, g.lift (a x) = b (f.lift x)) (J : Ideal S) :
    Ideal.map a (f.land J) = g.land (Ideal.map b J) := by
  obtain ⟨c,hc,he⟩ := f.natural_residue g a b ht h
  rw [land, map_unmod a (by rw [ht]) c hc, Ideal.map_map, he, land, Ideal.map_map]

lemma detect {x y : R} (hx : x ∣ t) (h : f.lift x ∣ f.lift y) : x ∣ y := by
  have h' := map_dvd f.residue h
  rw [f.round, f.round, ← Ideal.mem_span_singleton, ← Ideal.mem_comap,
      comap_principal (reduce_surj _), reduce_ker,
      sup_eq_left.mpr (Ideal.span_singleton_le_span_singleton.mpr hx),
      Ideal.mem_span_singleton] at h'
  exact h'

lemma detect_pow (ht : IsLeftRegular (f.lift t)) {x y : R} (hx : x ∣ t)
    (n : ℕ) (h : f.lift x ^ n ∣ f.lift y) : x^n ∣ y := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at h ⊢
    have hd := f.detect hx ((dvd_mul_right _ _).trans h)
    obtain ⟨z,rfl⟩ := hd
    rw [map_mul] at h
    obtain ⟨w,hw⟩ := h
    rw [mul_assoc] at hw
    have hz := regular_of_dvd ht (map_dvd f.lift hx) hw
    exact mul_dvd_mul_left _ (ih (y := z) ⟨w,hz⟩)

end Ferry

namespace Ferry
variable {t : R} (f : Ferry t S)

/-- State invariant for clipping. `K` is the ideal to principalize,
`d` is the current thickness, `i` the number of steps remaining. -/
structure Approx (K : Ideal S) (d : R) (i : ℕ) : Prop where
  le : K ≤ Ideal.span {f.lift d}
  mem : f.lift d * f.lift t ^ i ∈ K

def center (K : Ideal S) (d : R) : Ideal R :=
  f.land (residual (f.lift d) K)

variable {f} {K : Ideal S} {d : R} {i : ℕ}

lemma approx_one (h : f.lift t ^ i ∈ K) : f.Approx K 1 i := by
  constructor
  · rw [map_one, Ideal.span_singleton_one]
    exact le_top
  · rwa [map_one, one_mul]

lemma Approx.exactly (h : f.Approx K d 0) : K = Ideal.span {f.lift d} := by
  apply h.le.antisymm
  rw [Ideal.span_singleton_le_iff_mem]
  simpa using h.mem

lemma Approx.fg (h : f.Approx K d i) (hd : IsLeftRegular (f.lift d))
    (hk : K.FG) : (f.center K d).FG :=
  f.land_fg (fg_residual hd h.le hk)

lemma center_mem (f : Ferry t S) (K : Ideal S) (d : R) : t ∈ f.center K d :=
  f.land_mem _

lemma mem_center {x : R} (hx : f.lift (d * x) ∈ K) : x ∈ f.center K d := by
  rw [map_mul, ← mem_residual] at hx
  exact f.mem_land.mpr (Ideal.mem_sup_left hx)

lemma Approx.map_center (h : f.Approx K d i) {t' : R'} (g : Ferry t' S')
    (a : R →+* R') (b : S →+* S') (ht : a t = t')
    (hab : ∀ x, g.lift (a x) = b (f.lift x))
    {d' : R'} (he : Ideal.span {a d} = Ideal.span {d'}) (hd : IsLeftRegular (g.lift d')) :
    Ideal.map a (f.center K d) = g.center (Ideal.map b K) d' := by
  have he' : Ideal.span {b (f.lift d)} = Ideal.span {g.lift d'} := by
    rw [← hab]
    rw [le_antisymm_iff, Ideal.span_singleton_le_span_singleton,
      Ideal.span_singleton_le_span_singleton] at he ⊢
    exact ⟨map_dvd g.lift he.1, map_dvd g.lift he.2⟩
  rw [center, f.map_land g a b ht hab, map_residual b h.le he' hd]
  rfl

lemma Approx.step (h : f.Approx K d (i+1)) {b : R}
    (hb : f.center K d = Ideal.span {b}) :
    f.Approx K (d*b) i := by
  let J := residual (f.lift d) K
  have eq : J ⊔ Ideal.span {f.lift t} = Ideal.span {f.lift b} := f.central hb
  constructor
  · rw [map_mul, ← Ideal.span_singleton_mul_span_singleton]
    calc
      _ = Ideal.span {f.lift d} * J := (prod_residual h.le).symm
      _ ≤ _ := mul_le_mul_right (by rw [← eq]; exact le_sup_left) _
  · rw [map_mul, mul_assoc]
    change f.lift b * f.lift t ^ i ∈ J
    have ht : f.lift t ^ (i+1) ∈ J := h.mem
    have hb' : f.lift b ∈ J ⊔ Ideal.span {f.lift t} :=
      eq.symm ▸ Ideal.mem_span_singleton_self _
    obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp hb'
    obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hy
    rw [← hxy, add_mul]
    apply J.add_mem (J.mul_mem_right _ hx)
    rw [mul_right_comm, ← pow_succ']
    exact J.mul_mem_right _ ht

end Ferry
