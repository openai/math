module

public import OAI.NumberTheory.Langlands.LAG.SimpleEigenAPI
import OAI.NumberTheory.Langlands.LAG.Cone
import OAI.NumberTheory.Langlands.LAG.Solitary
import OAI.NumberTheory.Langlands.LAG.IrredSubgroup
import OAI.NumberTheory.Langlands.Linear
import OAI.NumberTheory.Langlands.RootsBase
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Exposing a simple eigenvalue on a prescribed tensor power

For use in P8 Forward.

The assertion on the tensor power is Zariski open on all endomorphisms;
it holds at every rank-one projector. But there is such a projector in
the closed cone over the group's image (`Cone`).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LAG

open Set Module

variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Group G]

/-- Test endomorphisms: rank-one projectors. -/
private def Projector (a : Module.End k V) : Prop :=
  a * a = a ∧ LinearMap.trace k V a = 1

private lemma projector_tensor {W : Type} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {a : Module.End k V} {b : Module.End k W} (ha : Projector a) (hb : Projector b) :
    Projector (TensorProduct.map a b) :=
  ⟨by rw [← TensorProduct.map_mul, ha.1, hb.1],
    by rw [LinearMap.trace_tensorProduct', ha.2, hb.2, one_mul]⟩

private lemma projector_smulRight {x : V} {f : V →ₗ[k] k} (hx : f x = 1) :
    Projector (f.smulRight x) := by
  refine ⟨?_, (LinearMap.trace_smulRight f x).trans hx⟩
  ext y
  simp [hx]

-- Extending the action on the d-th tensor power to a homogeneous map on End(V).
private lemma tensor_pow_extension (X : FRep k G) (d : ℕ) :
    ∃ (Y : FRep k G) (r : Module.End k X → Module.End k Y),
      Y.cl = X.cl ^ d ∧ Regular k r ∧
        (∀ (c : k) g, r (c • X.ρ g) = c ^ d • Y.ρ g) ∧
        ∀ a, Projector a → Projector (r a) := by
  induction d with
  | zero =>
    refine ⟨1, fun _ => 1, by rw [FRep.cl_one, pow_zero], regular_const, fun c g => ?_,
      fun _ _ => ?_⟩
    · rw [pow_zero, one_smul]; rfl
    · change Projector (1 : Module.End k k)
      exact ⟨one_mul _, by simp⟩
  | succ d ih =>
    obtain ⟨Y, r, hy, hr, hρ, hp⟩ := ih
    refine ⟨Y.tensor X, (fun a => TensorProduct.map (r a) a),
      by rw [FRep.cl_tensor, hy, pow_succ],
      hr.bilinear regular_id (TensorProduct.mapBilinear (.id k) Y X Y X),
      fun c g => ?_, fun a h => projector_tensor (hp a h) h⟩
    change TensorProduct.map _ _ = _ • TensorProduct.map (Y.ρ g) (X.ρ g)
    rw [hρ, pow_succ, TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_smul]

section Spectrum
variable [IsAlgClosed k] [DecidableEq k]

private def HasSimple (a : Module.End k V) : Prop :=
  ∃ t, a.charpoly.roots.count t = 1

private lemma simple_of_smul {a : Module.End k V} {c : k}
    (h : HasSimple (c • a)) : HasSimple a := by
  obtain ⟨t, ht⟩ := h
  rw [LinearMap.roots_charpoly_smul _ (IsAlgClosed.splits _)] at ht
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp (ht.symm ▸ Nat.one_pos))
  refine ⟨x, ?_⟩
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hx
  rw [hs, Multiset.map_cons, Multiset.count_cons_self] at ht
  rw [hs, Multiset.count_cons_self, Multiset.count_eq_zero.mpr (show x ∉ s from ?_)]
  exact fun hx => Multiset.count_eq_zero.mp (by omega : (s.map (c * ·)).count (c * x) = 0)
    (Multiset.mem_map.mpr ⟨x, hx, rfl⟩)

private lemma projector_simple [CharZero k] {a : Module.End k V}
    (ha : Projector a) : HasSimple a := by
  have eig (t : k) (h : t ∈ a.charpoly.roots) : t = 0 ∨ t = 1 := by
    have ht : a.HasEigenvalue t :=
      (End.hasEigenvalue_iff_isRoot_charpoly ..).mpr (Polynomial.isRoot_of_mem_roots h)
    obtain ⟨x, hx⟩ := ht.exists_hasEigenvector
    have eq := DFunLike.congr_fun ha.1 x
    rw [End.mul_apply, hx.apply_eq_smul, map_smul, hx.apply_eq_smul, smul_smul] at eq
    by_cases hz : t = 0
    · exact Or.inl hz
    · have he : t * t = t := smul_left_injective k hx.2 eq
      exact Or.inr (mul_left_cancel₀ hz (he.trans (mul_one _).symm))
  have aux (s : Multiset k) (hs : ∀ t ∈ s, t = 0 ∨ t = 1) :
      (s.count 1 : k) = s.sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons t s ih =>
      specialize ih fun t ht => hs t (Multiset.mem_cons_of_mem ht)
      rcases hs t (Multiset.mem_cons_self ..) with rfl | rfl <;>
        simp [ih, add_comm]
  refine ⟨1, Nat.cast_injective (R := k) ?_⟩
  rw [aux _ eig, Nat.cast_one, ← End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  exact ha.2

end Spectrum

variable [IsAlgClosed k] [CharZero k]

omit [CharZero k] in
private lemma hit_projector (X : FRep k G) (h : Solitary X)
    (hz : ZIrred k (range X.ρ))
    (bad : Set (Module.End k X)) (closed : ZClosed k bad)
    (good : ∀ a, Projector a → a ∉ bad) :
    ∃ (c : k) (g : G), c • X.ρ g ∉ bad := by
  have := Module.finrank_pos_iff.mp h.dim
  let S := (fun z : k × Module.End k X => z.1 • z.2) '' (univ ×ˢ range X.ρ)
  let M := zClosure k S
  have irred : ZIrred k M :=
    ((zIrred_scalar.prod hz).image (regular_fst.smul regular_snd)).zClosure
  have mem (c : k) (g : G) : c • X.ρ g ∈ S :=
    ⟨(c, X.ρ g), ⟨mem_univ _, mem_range_self _⟩, rfl⟩
  have mem' (g : G) : X.ρ g ∈ M :=
    subset_zClosure (by simpa only [one_smul] using mem 1 g)
  have smul (c : k) : MapsTo (c • ·) M M := by
    refine (regular_const.smul regular_id).mapsTo_zClosure ?_
    rintro _ ⟨⟨c', _⟩, ⟨-, g, rfl⟩, rfl⟩
    simpa only [mul_smul] using mem (c * c') g
  have mul : MapsTo (fun p => p.1 * p.2) (M ×ˢ M) M := by
    unfold M
    rw [← zClosure_prod]
    refine (regular_mul_end k X).mapsTo_zClosure ?_
    rintro ⟨a, b⟩ ⟨⟨⟨c, _⟩, ⟨-, g, rfl⟩, ha⟩, ⟨⟨d, _⟩, ⟨-, j, rfl⟩, hb⟩⟩
    change c • X.ρ g = a at ha
    change d • X.ρ j = b at hb
    subst a b
    change (c • _) * (d • _) ∈ S
    rw [smul_mul_assoc, mul_smul_comm, ← map_mul, smul_smul]
    exact mem _ _
  obtain ⟨x, f, hx, hm⟩ := exists_rank_one M zClosed_zClosure irred
    (by simpa only [map_one] using mem' 1) (fun c _ h => smul c h)
    (fun a b ha hb => @mul (a, b) ⟨ha, hb⟩)
    (by
      intro L hm ne
      have comm (f : X.Hom X) x : f (L x) = L (f x) := by
        let a := f.toLinearMap
        suffices a * L = L * a from DFunLike.congr_fun this x
        have hc : ZClosed k {T | a * T = T * a} :=
          zClosed_eq ((regular_mul_end k X).comp (regular_const.prodMk regular_id))
            ((regular_mul_end k X).comp (regular_id.prodMk regular_const))
        refine zClosure_minimal ?_ hc hm
        rintro _ ⟨⟨c,_⟩,⟨-,g,rfl⟩,rfl⟩
        change a * (c • X.ρ g) = (c • X.ρ g) * a
        rw [mul_smul_comm,smul_mul_assoc]
        exact congrArg _ (show a * X.ρ g = X.ρ g * a from f.isIntertwining' g)
      obtain ⟨v,f,hv,hf⟩ := h.pulse L comm ne
      exact ⟨v,f,hv,Submodule.span_mono (range_subset_iff.mpr mem') hf⟩)
  by_contra! hab
  have sub : S ⊆ bad := by
    rintro _ ⟨⟨c, _⟩, ⟨-, g, rfl⟩, rfl⟩
    exact hab c g
  exact good _ (projector_smulRight hx) (zClosure_minimal sub closed hm)

private lemma both [DecidableEq k] [TopologicalSpace k] [IsTopologicalRing k] [T1Space k]
    [TopologicalSpace G] [IsTopologicalGroup G]
    (X : FRep k G) (hc : X.IsContinuous) (d : ℕ) :
    let s := {g : G | ∃ a : k, ((X.cl ^ d).roots g).count a = 1}
    IsOpen s ∧ ((∀ H : Subgroup G, IsOpen (H : Set G) → H.FiniteIndex →
      Solitary (X.comp H.subtype)) → s.Nonempty) := by
  intro s
  obtain ⟨Y, r, hy, hr, hρ, hp⟩ := tensor_pow_extension X d
  have roots : (X.cl ^ d).roots = Y.roots :=
    (congrArg FRep.Class.roots hy.symm).trans Y.out_cl.roots
  have mem (g : G) : g ∈ s ↔ HasSimple (Y.ρ g) := by
    change (∃ a : k, ((X.cl ^ d).roots g).count a = 1) ↔ _
    rw [roots]; rfl
  let bad := {a | ¬ HasSimple (r a)}
  have closed : ZClosed k bad := (zClosed_no_simple k Y).preimage hr
  let := coordTopology k (Module.End k X)
  have cont : Continuous X.ρ := continuous_linearMap hc
  constructor
  · have eq : s = (X.ρ ⁻¹' bad)ᶜ := by
      ext g
      change g ∈ s ↔ ¬¬ HasSimple (r (X.ρ g))
      have he := hρ 1 g
      rw [one_smul, one_pow, one_smul] at he
      rw [mem, not_not, he]
    rw [eq]
    exact (closed.isClosed.preimage cont).isOpen_compl
  · intro hi
    obtain ⟨H, h₁, h₂, h₃⟩ := exists_irred_subgroup (regular_mul_end k X) _ cont
    have hz : ZIrred k (range (X.comp H.subtype).ρ) := by
      change ZIrred k (range (X.ρ ∘ (Subtype.val : H → G)))
      rwa [range_comp, Subtype.range_val]
    obtain ⟨c, g, h⟩ := hit_projector _ (hi H h₁ h₂) hz bad closed
      (fun a ha hn => hn (projector_simple (hp a ha)))
    change ¬¬ HasSimple (r (c • X.ρ g)) at h
    rw [not_not, hρ] at h
    exact ⟨g, (mem g).mpr (simple_of_smul h)⟩

public theorem simpleEigenAPI : SimpleEigenAPI where
  exists_simple X hc hi d := (both X hc d).2 fun H o i => solitary (hi H o i)
  exists_solo X hc hi d := (both X hc d).2 hi
  isOpen_simple X hc d := (both X hc d).1

end OAI.NumberTheory.Langlands.LAG
