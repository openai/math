module

public import OAI.NumberTheory.Transcendence.Modularity.Def.Chart
public import OAI.NumberTheory.Transcendence.Modularity.Def.SelmerSelect
public import OAI.NumberTheory.Transcendence.Modularity.CNL.Tangent

/-!
# Relative tangent bound

Let a strict base D map to a gadget, and suppose that at each place the
chart realization reads the local representation (twisted and framed)
through D. From any relative tangent to dual numbers we produce
Selmer tangents, by differentiating entries and projecting the derivative
coordinate back down to the prime field. Local triviality properties
come from vanishing on D. Conversely, the Selmer parameters read off
the gadget generators, so we can bound the relative tangent.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def

open Arith Local Filter Topology IsLocalRing Matrix
open scoped Classical

variable {p : Nat.Primes} {ρ : Res p} {F : CoeffField p} {S Q : Finset Nat.Primes}
variable {P : (q : Nat.Primes) → GR (GQp q) (OBar p) → Prop}
variable {B : CNL (integers F)}

open Selmer CNL TrivSqZeroExt
variable {D : CNL (integers F)}
variable {f : D →ₐ[integers F] B} {h : D.Strict}
variable (G : Gadget ρ S Q P B)
variable (t : relativeTangent f h)
variable (L : res F →ₗ[ZMod p] ZMod p)

/-- An additive map out of the gadget giving a prime-field derivative.
We only require Leibniz when the inputs have prime-field reduction. -/
structure Jet (f : D →ₐ[integers F] B) where
  d : B →+ ZMod p
  continuous : Continuous d
  base (x) : d (f x) = 0
  rule {x y : B} {a b : ZMod p} :
    G.strict.aug x = algebraMap _ _ a →
    G.strict.aug y = algebraMap _ _ b →
    d (x * y) = d x * b + a * d y

private lemma fst_tangent (x) : fst (t.val x) = G.strict.aug x :=
  (G.strict.aug_unique ((fstHom _ _ _).comp t.val) x).symm

private lemma snd_rule {k : Type} [CommRing k] [Algebra (ZMod p) k]
    (L : k →ₗ[ZMod p] ZMod p) {u v : DualNumber k} {a b : ZMod p}
    (hx : fst u = algebraMap _ _ a) (hy : fst v = algebraMap _ _ b) :
    L (snd (u * v)) = L (snd u) * b + a * L (snd v) := by
  rw [snd_mul, hx, hy, map_add, add_comm]
  rw [op_smul_eq_smul, smul_eq_mul, smul_eq_mul, ← Algebra.smul_def,
    ← Algebra.smul_def, map_smul, map_smul, mul_comm _ b]
  rfl

/-- Jet from a relative tangent. -/
def jet [FiniteDimensional ℚ_[p] F] : Jet G f where
  d := { toFun := fun a => L (snd (t.val a))
         map_zero' := by simp
         map_add' := by simp }
  continuous := by
    let : TopologicalSpace (DualNumber (res F)) := ⊥
    have : DiscreteTopology (DualNumber (res F)) := ⟨rfl⟩
    exact (continuous_of_discreteTopology (f := L ∘ snd)).comp (CNL.continuous t.val)
  base x := by
    change L (snd (t.val (f x))) = 0
    rw [t.property]
    exact map_zero L
  rule {x y a b} hx hy := by
    change L (snd (t.val (x * y))) = _
    rw [map_mul]
    exact snd_rule L ((fst_tangent G t x).trans hx) ((fst_tangent G t y).trans hy)


def RedMatrix (A : Matrix (Fin 2) (Fin 2) B) (A₀ : M p) : Prop :=
  ∀ i j, G.strict.aug (A i j) = algebraMap _ _ (A₀ i j)

lemma redMatrix_x (g) : RedMatrix G (G.x g).val (ρ g).val :=
  fun i j => congrArg (fun r => r g i j) G.reduce

lemma redMatrix_frame (s) : RedMatrix G (G.frame s).val 1 := by
  intro i j
  refine (congrArg (fun M => M i j) (G.red_frame s)).trans ?_
  by_cases i = j <;> simp [Matrix.one_apply, *]

lemma redMatrix_smul {A A₀} (ha : RedMatrix G A A₀) {x}
    (hx : G.strict.aug x = 1) : RedMatrix G (x • A) A₀ := by
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, hx, one_mul, ha i j]

namespace Jet
variable {G} (j : Jet G f)

lemma one : j.d 1 = 0 := (map_one f) ▸ j.base 1

def m (A : Matrix (Fin 2) (Fin 2) B) : M p :=
  A.map j.d

lemma m_one : j.m 1 = 0 := by
  ext
  simp [m, Matrix.one_apply, apply_ite j.d, j.one]

lemma m_mul {A B A₀ B₀} (ha : RedMatrix G A A₀) (hb : RedMatrix G B B₀) :
    j.m (A * B) = j.m A * B₀ + A₀ * j.m B := by
  ext i k
  simp only [m, map_apply, mul_apply, map_sum, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun l _ => j.rule (ha i l) (hb l k))


lemma m_smul {A A₀} (ha : RedMatrix G A A₀) {x} (hx : G.strict.aug x = 1) :
    j.m (x • A) = j.d x • A₀ + j.m A := by
  ext i k
  simp only [m, map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
  rw [j.rule (hx.trans (map_one _).symm) (ha i k), one_mul]

lemma det {A A₀} (ha : RedMatrix G A A₀)
    {Z} (hz : j.m A = Z * A₀) :
    j.d A.det = Z.trace * A₀.det := by
  rw [det_fin_two, map_sub, j.rule (ha _ _) (ha _ _), j.rule (ha _ _) (ha _ _)]
  have derived (i k) : j.d (A i k) = (Z * A₀) i k := congrArg (fun M => M i k) hz
  simp only [det_fin_two, derived, mul_apply, Fin.sum_univ_two, trace_fin_two]
  ring

lemma prod {ι : Type*} (s : Finset ι) (x : ι → B)
    (hx : ∀ i, G.strict.aug (x i) = 1) :
    j.d (∏ i ∈ s, x i) = ∑ i ∈ s, j.d (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [j.one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      j.rule (a := 1) (b := 1) (by simp [hx]) (by simp [hx]), one_mul, mul_one, ih]


/-- The associated cocycle. -/
def z (g : GQ) : M p :=
  j.m (G.x g).val * (ρ g)⁻¹.val

lemma mz (g) : j.m (G.x g).val = j.z g * (ρ g).val := (Units.mul_inv_eq_iff_eq_mul _).mp rfl

lemma det_z (g) (ht : p.val = 2) :
    j.d (G.x.det g).val = (j.z g).trace := by
  have hr : (ρ g).val.det = 1 := by
    have h := congrArg (·.det g) G.reduce
    rw [GR.det_map, GR.det_map] at h
    apply (algebraMap (ZMod p) (res F)).injective
    rw [map_one, ← G.red_det ht g]
    exact congrArg Units.val h.symm
  exact (j.det (redMatrix_x G g) (j.mz g)).trans (by rw [hr, mul_one])

lemma obs_z (y : Roots Q) (ht : p.val = 2) :
    j.d (y.sumDet G.x).val = obs y j.z := by
  rw [Roots.sumDet, Units.coe_prod, j.prod _ _ (fun _ => G.red_det ht _)]
  exact Finset.sum_congr rfl (fun _ _ => j.det_z _ ht)

lemma z_mul (a b) :
    j.z (a * b) = j.z a + (ρ a).val * j.z b * (ρ a)⁻¹.val := by
  rw [z, Units.mul_inv_eq_iff_eq_mul, map_mul, map_mul, Units.val_mul, Units.val_mul,
    j.m_mul (redMatrix_x G _) (redMatrix_x G _), j.mz, j.mz]
  simp only [add_mul, mul_assoc, Units.inv_mul_cancel_left]

lemma continuous_z (hc : ρ.Good) : Continuous j.z :=
  ((Units.continuous_val.comp G.continuous).matrix_map j.continuous).mul
    (Units.continuous_val.comp hc.continuous.inv)


def frame (s : S) : M p := j.m (G.frame s).val

def raw : Raw p S := (j.z, j.frame)

end Jet

/-- Local representations read from the base. -/
def Reads (y : Roots Q) (f : D →ₐ[integers F] B) : Prop :=
  ∀ s : S, ∃ u : Twist G y s, ∀ g i k, ∃ a, f a = u.rep g i k

namespace Jet
variable {G} (j : Jet G f) {y : Roots Q}

lemma z_loc {s : S} (u : Twist G y s)
    (hu : ∀ g i k, ∃ a, f a = u.rep g i k) (g) :
    j.z (loc s.val g) =
      (ρ (loc s.val g)).val * j.frame s * (ρ (loc s.val g))⁻¹.val -
      j.frame s + (-j.d (u.χ g).val) • 1 := by
  have hm : j.m (u.rep g).val = 0 := by
    ext i k
    obtain ⟨a, ha⟩ := hu g i k
    exact (congrArg j.d ha.symm).trans (j.base a)
  have red : RedMatrix G (u.rep g).val (ρ (loc s.val g)).val :=
    fun i k => congrArg (fun r => r g i k) u.red_rep
  have e : (u.rep g).val * (G.frame s).val =
      ((u.χ g).val • (G.frame s).val) * (G.x (loc s.val g)).val := by
    rw [Twist.rep, GR.twist_apply_val, GR.change_apply, smul_mul_assoc, smul_mul_assoc,
      ← Units.val_mul, inv_mul_cancel_right, Units.val_mul]
    rfl
  replace e := congrArg j.m e
  have r := redMatrix_frame G s
  rw [j.m_mul red r, j.m_mul (redMatrix_smul G r (u.residue g)) (redMatrix_x G _),
    hm, j.m_smul r (u.residue g), mul_one, zero_add, one_mul] at e
  rw [z, frame, Units.mul_inv_eq_iff_eq_mul, neg_smul, add_mul, neg_mul, sub_mul,
    Units.inv_mul_cancel_right, e, add_mul]
  abel

lemma z_frob (hr : Reads G y f) (s : S) :
    j.z (FrobQ s.val) = (ρ (FrobQ s.val)).val * j.frame s * (ρ (FrobQ s.val))⁻¹.val -
      j.frame s + (-j.d (G.twistValue y s)) • 1 := by
  obtain ⟨u, hu⟩ := hr s
  rw [← u.frob]
  exact j.z_loc u hu _

lemma tangent (hc : ρ.Good) (hr : Reads G y f) : Tangent ρ y j.raw where
  continuous := j.continuous_z hc
  mul := j.z_mul
  away s hs ht g hg := by
    change j.z _ = 0
    have hx : G.x (loc s g) = 1 := G.away hc s hs ht g hg
    rw [z, hx, Units.val_one, j.m_one, zero_mul]
  inert s g hg := by
    obtain ⟨u, hu⟩ := hr s
    have := j.z_loc u hu g
    rw [u.inertia _ hg, Units.val_one, j.one, neg_zero, zero_smul, add_zero] at this
    exact this
  frob s := by
    refine ⟨_, fun ht => ?_, j.z_frob hr s⟩
    have : CharP (ZMod p) 2 := ht ▸ inferInstanceAs (CharP (ZMod p) p.val)
    rw [CharTwo.neg_eq, Gadget.twistValue, ite_eq_left ht]
    split
    · exact j.obs_z y ht
    · exact j.one


variable (j' : Jet G f) (he : j.raw = j'.raw)
include he

lemma eq_x (g i k) : j.d (G.x g i k) = j'.d (G.x g i k) := by
  suffices j.m (G.x g).val = j'.m (G.x g).val from congrArg (fun M => M i k) this
  rw [j.mz, j'.mz, show j.z = j'.z from congrArg Prod.fst he]

lemma eq_frame (s i k) : j.d (G.frame s i k) = j'.d (G.frame s i k) :=
  congrArg (fun z => z.2 s i k) he

lemma eq_scalar (hr : Reads G y f) (ho : p.val ≠ 2) (s) :
    j.d (G.scalar s) = j'.d (G.scalar s) := by
  have e : j.z (FrobQ s.val) = j'.z (FrobQ s.val) := congrArg (fun z => z.1 (FrobQ s.val)) he
  rw [j.z_frob hr s, j'.z_frob hr s, show j.frame = j'.frame from congrArg Prod.snd he,
    Gadget.twistValue, ite_eq_right ho] at e
  simpa using congrArg (fun M => M 0 0) (add_left_cancel e)

end Jet

variable [FiniteDimensional ℚ_[p] F] {y : Roots Q}

lemma tangent_ext (hr : Reads G y f) {ι : Type}
    (b : Module.Basis ι (ZMod p) (res F)) (t t' : relativeTangent f h)
    (he : ∀ i, (jet G t (b.coord i)).raw = (jet G t' (b.coord i)).raw) :
    t = t' := by
  have ext (x) (hx : ∀ i, (jet G t (b.coord i)).d x = (jet G t' (b.coord i)).d x) :
      t.val x = t'.val x :=
    TrivSqZeroExt.ext ((fst_tangent G _ _).trans (fst_tangent G _ _).symm) (b.ext_elem hx)
  let : TopologicalSpace (DualNumber (res F)) := ⊥
  have : DiscreteTopology (DualNumber (res F)) := ⟨rfl⟩
  refine Subtype.ext (G.detect (CNL.of _ (DualNumber (res F))) t.val t'.val ?_ ?_ ?_)
  · exact GR.ext fun g a k => ext _ (fun i => Jet.eq_x _ _ (he i) g a k)
  · exact fun s a k => ext _ (fun i => Jet.eq_frame _ _ (he i) s a k)
  · exact fun ho s => ext _ (fun i => Jet.eq_scalar _ _ (he i) hr ho s)

lemma card_relative (hc : ρ.Good) (hr : Reads G y f)
    (n : ℕ)
    (hf : Finite {x : Raw p S | Tangent ρ y x})
    (hb : Nat.card {x : Raw p S | Tangent ρ y x} ≤ p.val ^ n) :
    Nat.card (relativeTangent f h) ≤ Nat.card (res F) ^ n := by
  let b := Module.finBasis (ZMod p) (res F)
  let φ (t : relativeTangent f h) (i) : {x : Raw p S | Tangent ρ y x} :=
    ⟨_, (jet G t (b.coord i)).tangent hc hr⟩
  have hi : Function.Injective φ :=
    fun _ _ e => tangent_ext G hr b _ _ fun i => congrArg Subtype.val (congrFun e i)
  refine (Nat.card_le_card_of_injective φ hi).trans ?_
  rw [Nat.card_fun, Nat.card_fin, Module.natCard_eq_pow_finrank (K := ZMod p) (V := res F),
    Nat.card_eq_fintype_card (α := ZMod p), ZMod.card, pow_right_comm p.val]
  exact Nat.pow_le_pow_left hb _

end OAI.NumberTheory.Transcendence.Modularity.Def
