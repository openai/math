module
public import OAI.NumberTheory.RankCircuits.LT.Base.Basis

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

private def orbitSetoid (K : Type) [Field K] (r : Row) : Setoid (Emb K) where
  r a b := ∃ g, airLoc r g • a = b
  iseqv := {
    refl a := ⟨1, by simp⟩
    symm := by rintro a _ ⟨g,rfl⟩; exact ⟨g⁻¹, by simp⟩
    trans := by rintro a _ _ ⟨g,rfl⟩ ⟨h,rfl⟩; exact ⟨h*g, by simp [mul_smul]⟩ }

def Spot (K : Type) [Field K] [NumberField K] (r : Row) : Type :=
  Quotient (orbitSetoid K r)

namespace Spot
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}

def of (r : Row) : Emb K → Spot K r := Quotient.mk _
def rep (v : Spot K r) : Emb K := Quotient.out v

@[simp] lemma of_rep (v : Spot K r) : of r v.rep = v := Quotient.out_eq v

lemma of_surjective : Function.Surjective (of r (K:=K)) := fun v => ⟨_, v.of_rep⟩

instance : Fintype (Spot K r) := Fintype.ofSurjective _ of_surjective
instance : Nonempty (Spot K r) := ⟨of r (Classical.arbitrary _)⟩

lemma of_eq {a b : Emb K} : of r a = of r b ↔ ∃ g, airLoc r g • a = b :=
  Quotient.eq

@[simp] lemma of_smul (g : GalAir r) (a : Emb K) : of r (airLoc r g • a) = of r a :=
  (of_eq.mpr ⟨g,rfl⟩).symm

variable (v : Spot K r)

def fiber : Finset (Emb K) := Finset.univ.filter fun a => of r a = v

@[simp] lemma mem_fiber (a : Emb K) : a ∈ v.fiber ↔ of r a = v := by simp [fiber]

@[expose] def deg : ℕ := v.fiber.card
lemma deg_pos : 0 < v.deg := Finset.card_pos.mpr ⟨v.rep, by simp⟩

lemma sum_deg (K : Type) [Field K] [NumberField K] (r : Row) :
    ∑ v : Spot K r, v.deg = Module.finrank ℚ K := by
  simp only [deg, fiber, Finset.card_filter]
  rw [Finset.sum_comm]; simp [Emb.card]

lemma deg_le : v.deg ≤ Module.finrank ℚ K := by
  rw [← Emb.card]; exact Finset.card_le_univ _

def under (f : K →+* L) (w : Spot L r) : Spot K r := of r (w.rep.comp f)

@[simp] lemma under_of (r : Row) (f : K →+* L) (a : Emb L) :
    (of r a).under f = of r (a.comp f) := by
  obtain ⟨g,h⟩ := of_eq.mp (of_rep (of r a))
  exact of_eq.mpr ⟨g, (Emb.smul_comp _ _ _).symm.trans (congrArg (·.comp f) h)⟩

@[simp] lemma under_id : v.under (RingHom.id _) = v := v.of_rep

lemma under_surjective (f : K →+* L) : Function.Surjective (under (r:=r) f) := by
  rintro v
  obtain ⟨b,h⟩ := v.rep.extend f
  exact ⟨of r b, by rw [under_of,h,of_rep]⟩

lemma under_comp {M : Type} [Field M] [NumberField M] (f : K →+* L) (g : L →+* M)
    (w : Spot M r) : w.under (g.comp f) = (w.under g).under f :=
  (under_of r f (w.rep.comp g)).symm

private def layer : IntermediateField (Ground r) (Air r) :=
  Subalgebra.IsAlgebraic.toIntermediateField (S :=
    ({B.eval r v.rep with commutes' := fun _ => B.algebraMap_apply ..} :
      B K r →ₐ[Ground r] Air r).range) (fun _ _ => Algebra.IsAlgebraic.isAlgebraic _)

def F : Type := layer v

@[no_expose] instance : NormedField v.F := inferInstanceAs (NormedField (layer v))
@[no_expose] instance : NormedAlgebra (Ground r) v.F :=
  inferInstanceAs (NormedAlgebra (Ground r) (layer v))

def embed : v.F →+* Air r := (layer v).val.toRingHom

def read : B K r →+* v.F := (B.eval r v.rep).codRestrict (layer v) (fun x => ⟨x,rfl⟩)

lemma embed_read (x : B K r) : v.embed (v.read x) = x v.rep := by rfl
lemma norm_embed (x : v.F) : ‖v.embed x‖ = ‖x‖ := by rfl

lemma read_surjective : Function.Surjective v.read := by
  intro y
  obtain ⟨x,h⟩ := y.2
  exact ⟨x, Subtype.ext h⟩

lemma embed_isometry : Isometry v.embed :=
  Isometry.of_dist_eq fun _ _ => by rw [dist_eq_norm, ← map_sub, norm_embed, ← dist_eq_norm]

lemma embed_algebraMap (c : Ground r) :
    v.embed (algebraMap _ _ c) = algebraMap _ _ c := by rfl

lemma read_algebraMap (c : Ground r) :
    v.read (algebraMap _ _ c) = algebraMap _ _ c :=
  v.embed.injective (by rw [embed_read, embed_algebraMap, B.algebraMap_apply])

instance : CharZero v.F := v.embed.charZero

instance : NontriviallyNormedField v.F where
  non_trivial := by
    obtain ⟨c,h⟩ := NormedField.exists_one_lt_norm (Ground r)
    exact ⟨algebraMap (Ground r) v.F c, by simpa⟩

instance : FiniteDimensional (Ground r) v.F :=
  .of_surjective ({v.read with commutes' := v.read_algebraMap} :
    B K r →ₐ[Ground r] v.F).toLinearMap v.read_surjective

instance : ProperSpace v.F := FiniteDimensional.proper (Ground r) _
instance : MeasurableSpace v.F := borel _
instance : BorelSpace v.F := ⟨rfl⟩

@[fun_prop] lemma continuous_embed : Continuous v.embed := v.embed_isometry.continuous
@[fun_prop] lemma continuous_read : Continuous v.read :=
  ({v.read with commutes' := v.read_algebraMap} : B K r →ₐ[Ground r] v.F).toLinearMap.continuous_of_finiteDimensional

variable {p : Nat.Primes}
instance (v : Spot K (some p)) : IsUltrametricDist v.F :=
  ⟨fun x y z => IsUltrametricDist.dist_triangle_max (v.embed x) (v.embed y) (v.embed z)⟩

instance (v : Spot K none) : NormedAlgebra ℝ v.F := instNormedAlgebraGroundF v
instance (v : Spot K (some p)) : NormedAlgebra ℚ_[p] v.F := instNormedAlgebraGroundF v
instance (v : Spot K none) : FiniteDimensional ℝ v.F := instFiniteDimensionalGroundF v
instance (v : Spot K (some p)) : FiniteDimensional ℚ_[p] v.F := instFiniteDimensionalGroundF v

def diag : K →+* v.F := v.read.comp (B.diag r)

@[simp] lemma read_diag (x : K) : v.read (B.diag r x) = v.diag x := by rfl
lemma embed_diag (x : K) : v.embed (v.diag x) = liftAir r (v.rep x) := by
  rw [← read_diag, embed_read, B.diag_apply]

lemma dense : DenseRange v.diag :=
  v.read_surjective.denseRange.comp (B.dense K r) v.continuous_read

variable {v} in
lemma norm_read {a : Emb K} (h : of r a = v) (x : B K r) :
    ‖v.read x‖ = ‖x a‖ := by
  obtain ⟨g, hg⟩ := of_eq.mp ((of_rep v).trans h.symm)
  rw [← norm_embed, embed_read, ← hg, x.equiv, norm_galAir]
