module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.WeightLattice
public import OAI.NumberTheory.Transcendence.Modularity.Pat.Fixed
import OAI.NumberTheory.Transcendence.Modularity.Closed
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmSimple

/-!
# Graph algebra for changing weight

An integral tuple on a family of entries belongs to this algebra
if for every compact open level K and every finite subfamily its
scalar action on K-invariants can be realized simultaneously by a
tame integral operator (depends on K and the subfamily).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local Filter Topology
open Nat (Primes)

namespace Pat.Weight

section

variable {I : Type*}

def simultaneous (p : Primes) (E : I → Entry) (K : Subgroup GLAd) :
    Subalgebra (OBar p) (I → OBar p) where
  carrier := {x | ∃ z ∈ moves p, ∀ i, ∀ v ∈ (E i).gl.Fixed K,
    act (E i).gl z v = oToC p (x i) • v}
  add_mem' := by
    rintro x y ⟨z, hz, h⟩ ⟨w, hw, k⟩
    refine ⟨z+w, add_mem hz hw, fun i v hv => ?_⟩
    rw [map_add, Pi.add_apply, map_add, add_smul, LinearMap.add_apply, h _ _ hv, k _ _ hv]
  mul_mem' := by
    rintro x y ⟨z, hz, h⟩ ⟨w, hw, k⟩
    refine ⟨z*w, mul_mem hz hw, fun i v hv => ?_⟩
    rw [map_mul, Pi.mul_apply, map_mul, Module.End.mul_apply, k _ _ hv,
      map_smul, h _ _ hv, smul_smul, mul_comm]
  algebraMap_mem' r := by
    refine ⟨oToC p r • 1, smul_mem_moves (integral_oToC _) (one_mem _), fun i v hv => ?_⟩
    rw [map_smul, map_one]
    rfl

def graph (p : Primes) (E : I → Entry) : Subalgebra (OBar p) (I → OBar p) :=
  ⨅ K, ⨅ (_ : K.IsCO), ⨅ s : Set I, ⨅ (_ : s.Finite),
    (simultaneous p (s.domRestrict E) K).comap (AlgHom.pi fun i => Pi.evalAlgHom _ _ i.val)

variable {p : Primes} {E : I → Entry}

lemma mem_graph {x} :
    x ∈ graph p E ↔
      ∀ K, K.IsCO → ∀ s : Set I, s.Finite → s.domRestrict x ∈ simultaneous p (s.domRestrict E) K := by
  simp only [graph, Algebra.mem_iInf, Subalgebra.mem_comap]
  rfl

lemma isClosed_simultaneous [Finite I] (K : Subgroup GLAd) :
    IsClosed (simultaneous p E K : Set (I → OBar p)) :=
  isClosed_module_int (simultaneous p E K).toSubmodule

private lemma inv_mem {R : Type*} [CommRing R] [Finite I] (A : Subalgebra R (I → R))
    {x y : I → R} (hx : x ∈ A) (hy : x * y = 1) : y ∈ A := by
  have : Module.Finite A (I → R) := Module.Finite.of_restrictScalars_finite R _ _
  have : IsUnit (⟨x, hx⟩ : A) := (isUnit_map_iff (algebraMap A (I → R)) _).mp
    (isUnit_iff_exists_inv.mpr ⟨_, hy⟩)
  obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp this
  have he : y = z.val := left_inv_eq_right_inv ((mul_comm ..).trans hy) (congrArg Subtype.val hz)
  exact he.symm ▸ z.prop

lemma unit_graph (x : graph p E) (hx : ∀ i, IsUnit (x.val i)) : IsUnit x := by
  let y (i : I) := (hx i).unit⁻¹.val
  have hy : y ∈ graph p E := by
    refine mem_graph.mpr fun K hK s hs => ?_
    have := hs.to_subtype
    exact inv_mem _ (mem_graph.mp x.prop K hK s hs) (funext fun i => (hx _).unit.mul_inv)
  exact isUnit_iff_exists_inv.mpr
    ⟨⟨y, hy⟩, Subtype.ext <| funext fun i => (hx i).unit.mul_inv⟩

end

variable {p : Primes}

abbrev TwoPt (ρ : Res p) :=
  {f : NF 0 // (two f).Residual ρ}

abbrev Pt (ρ : Res p) := Option (TwoPt ρ)

abbrev entries (e : Entry) (ρ : Res p) (i : Pt ρ) : Entry :=
  i.elim e (fun f => two f.val)

/-- The ring mediating interpolation. -/
abbrev Hub (e : Entry) (ρ : Res p) :=
  ↥(graph p (entries e ρ))

variable {e : Entry} {ρ : Res p}

def value (i : Pt ρ) : Hub e ρ →+* OBar p :=
  (Pi.evalRingHom _ i).comp (graph p (entries e ρ)).val.toRingHom

def point (i : Pt ρ) : Hub e ρ →+* ℂ :=
  (oToC p).comp (value i)

lemma point_def (i : Pt ρ) (x : Hub e ρ) : point i x = oToC p (value i x) := rfl

lemma exists_move [Packets] (x : Hub e ρ) {K : Subgroup GLAd} (hK : K.IsCO) :
    ∃ z ∈ moves p, ∀ i, ∀ v ∈ (entries e ρ i).gl.Fixed K,
      act (entries e ρ i).gl z v = point i x • v := by
  let s := {f : TwoPt ρ | (two f.val).gl.Fixed K ≠ ⊥}
  have hs : s.Finite :=
    (packets_fixed_finite 0 0 K hK.isOpen).preimage Subtype.val_injective.injOn
  obtain ⟨z, hz, h⟩ := mem_graph.mp x.prop K hK _ ((hs.image some).insert none)
  refine ⟨z, hz, fun i v hv => ?_⟩
  by_cases he : (entries e ρ i).gl.Fixed K = ⊥
  · rw [he, Submodule.mem_bot] at hv
    rw [hv, map_zero, smul_zero]
  refine h ⟨i, ?_⟩ v hv
  cases i with
  | none => exact Set.mem_insert _ _
  | some f => exact Set.mem_insert_of_mem _ ⟨f, he, rfl⟩

variable [Packets] [Lattice]

/-- Transfer a scalar identity from the weight-two packets at all depths.
`z` and `w` needn't be integral: their denominators are fixed. -/
lemma transfer (hρ : ρ.Good) (he : e.Residual ρ)
    (x : Hub e ρ) {z w : Op} (hz : z ∈ tame p) (hw : w ∈ tame p)
    {U : Subgroup GLAd} (hU : ∀ b : ℕ, U ≤ GLAd.Kp (p.val ^ b))
    {v : e.gl} (hv : v ∈ e.gl.Fixed U) (hne : v ≠ 0)
    {c : ℂ} (hc : act e.gl (point none x • z - w) v = c • v)
    (hf : ∀ f : TwoPt ρ, ∀ u ∈ (two f.val).gl.Fixed U,
      act (two f.val).gl (point (some f) x • z - w) u = 0) :
    c = 0 := by
  obtain ⟨n, hzn, hwn⟩ := ((eventually_mem_moves hz).and (eventually_mem_moves hw)).exists
  let d := (p : ℂ)^n
  by_contra hn
  have hd : d ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr p.prop.ne_zero)
  have hpos : 0 < pnorm p (d * c) := (pnorm p).pos (mul_ne_zero hd hn)
  have lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)
  obtain ⟨b, hb, hlt⟩ := ((eventually_ge_atTop 2).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) lt).eventually
      (gt_mem_nhds hpos))).exists
  let K := GLAd.Kp (p.val ^ b) ⊓ e.gl.stab v
  have hle : U ≤ K := le_inf (hU b) (Rep.le_stab.mpr hv)
  have hvK : v ∈ e.gl.Fixed K := Rep.le_stab.mp inf_le_right
  have hK : K.IsCO := (GLAd.co_Kp _).of_le
    ((GLAd.co_Kp _).isOpen.inter (e.gl_ai.smooth.stab_isOpen v)) inf_le_left
  obtain ⟨t, ht, ha⟩ := exists_move x hK
  have hz' : d • z * t - d • w ∈ moves p := sub_mem (mul_mem hzn ht) hwn
  have k (i) (u) (hu : u ∈ (entries e ρ i).gl.Fixed K) :
      act (entries e ρ i).gl (d • z * t - d • w) u =
      d • (act (entries e ρ i).gl (point i x • z - w) u) := by
    simp only [map_sub, map_mul, map_smul, LinearMap.sub_apply, Module.End.mul_apply,
      ha _ _ hu, LinearMap.smul_apply, smul_sub]
    rw [smul_comm]
  refine hlt.not_ge (Lattice.small hρ he hb hK inf_le_left hz' ?_ hne hvK ?_)
  · intro f h u hu
    refine (k (some ⟨f, h⟩) u hu).trans ?_
    change d • (act (two f).gl _ u) = (0 : (two f).gl)
    rw [hf ⟨f, h⟩ u ((two f).gl.Fixed_anti hle hu), smul_zero]
  · exact (k none v hvK).trans ((congrArg (d • ·) hc).trans (smul_smul ..))

lemma separated (hρ : ρ.Good) (he : e.Residual ρ) (x y : Hub e ρ)
    (h : ∀ f, point (some f) x = point (some f) y) : x = y := by
  suffices hh : point none x = point none y by
    exact Subtype.ext (funext fun i => oToC_injective p <| show point i x = _ from
      Option.rec (motive := fun i => point i x = point i y) hh h i)
  have := e.gl_ai.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : e.gl)
  rw [← sub_eq_zero]
  refine transfer hρ he (x-y) (one_mem _) (zero_mem _) (fun _ => bot_le)
    (Rep.le_stab.mp bot_le) hv ?_ ?_
  · rw [sub_zero, map_sub, map_smul, map_one]
    rfl
  · intro f u hu
    rw [sub_zero, map_sub, h, sub_self, zero_smul, map_zero, LinearMap.zero_apply]


end Pat.Weight
end OAI.NumberTheory.Transcendence.Modularity
