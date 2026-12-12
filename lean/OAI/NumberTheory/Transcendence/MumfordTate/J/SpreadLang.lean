module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.SpreadEtale
import OAI.NumberTheory.Transcendence.Groups.Affine.Null
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Lang surjectivity

For any two Frobenius-twisted conjugacy classes we find a common element:
orbit maps are étale, hence flat. Thus their product over the target
is nonempty (integral target) and we can take a point.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Model
open Matrix Groups

variable {K : Type} [Field K]

open TensorProduct in
private theorem overlap [IsAlgClosed K] {D A B : Type}
    [CommRing D] [CommRing A] [CommRing B] [Algebra K D] [Algebra K A] [Algebra K B]
    [Algebra.FiniteType K D] [IsDomain D] [Nontrivial A] [Nontrivial B]
    (φ : D →ₐ[K] A) (ψ : D →ₐ[K] B) (h : φ.toRingHom.Etale) (h' : ψ.toRingHom.Etale) :
    ∃ (f : A →ₐ[K] K) (g : B →ₐ[K] K), f.comp φ = g.comp ψ := by
  let := φ.toRingHom.toAlgebra
  let := ψ.toRingHom.toAlgebra
  have : IsScalarTower K D A := .of_algebraMap_eq fun x => (φ.commutes x).symm
  have : IsScalarTower K D B := .of_algebraMap_eq fun x => (ψ.commutes x).symm
  change Algebra.Etale D A at h
  change Algebra.Etale D B at h'
  have := Algebra.Smooth.flat D A
  have := Algebra.Smooth.flat D B
  have : Nontrivial (A ⊗[D] B) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left _ _ _
      (FaithfulSMul.algebraMap_injective D B)
  have : Algebra.FiniteType K (A ⊗[D] B) := by
    have : Algebra.FiniteType K A := .trans (S := D) inferInstance inferInstance
    exact .trans (S := A) inferInstance inferInstance
  obtain ⟨m,hm⟩ := Ideal.exists_maximal (A ⊗[D] B)
  obtain ⟨q,_⟩ := exists_algHom_ker K K hm
  let i : A →ₐ[D] (A ⊗[D] B) := Algebra.TensorProduct.includeLeft (B := B)
  let j : B →ₐ[D] (A ⊗[D] B) := Algebra.TensorProduct.includeRight (A := A)
  exact ⟨q.comp (i.restrictScalars K), q.comp (j.restrictScalars K),
    AlgHom.ext fun x => congrArg q ((i.commutes x).trans (j.commutes x).symm)⟩

namespace Lang

local notation "GLm" => GeneralLinearGroup.map

variable (K) (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    {S T : Type} [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
    {n : Type} [Fintype n] [DecidableEq n] {G : Model n}

-- Same trick as Shared/SchemeFrobenius (not importing schemes here).
include K in
private def F : S →+* S where
  toFun x := x^p
  map_one' := one_pow _
  map_zero' := zero_pow hp.out.ne_zero
  map_mul' x y := mul_pow _ _ _
  map_add' x y := by
    nontriviality S
    have := CharP.of_ringHom_of_ne_zero (algebraMap K S) p hp.out.ne_zero
    exact add_pow_char x y p

private lemma F_eq (π : S →ₐ[K] T) (hs : (RingHom.ker π)^2 = ⊥)
    {v w : GL n S} (h : GLm π.toRingHom v = GLm π.toRingHom w) :
    GLm (F K p) v = GLm (F K p) w := by
  refine Units.ext (Matrix.ext fun i j => sub_eq_zero.mp ?_)
  change F K p (v.val i j) - F K p (w.val i j) = 0
  rw [← map_sub]
  have hmem : v.val i j - w.val i j ∈ RingHom.ker π := by
    rw [RingHom.mem_ker, map_sub]
    exact sub_eq_zero.mpr (congrArg (fun z : GL n T => Units.val z i j) h)
  change (_ - _)^p ∈ (⊥ : Ideal S)
  rw [← hs]
  exact Ideal.pow_le_pow_right hp.out.two_le (Ideal.pow_mem_pow hmem _)

variable {K} (g : GL n K)

private def twistMap (v : GL n S) : GL n S :=
  v⁻¹ * (GLm (algebraMap K S) g * GLm (F K p) v)

private lemma natural (φ : S →ₐ[K] T) (v : GL n S) :
    GLm φ.toRingHom (twistMap p g v) = twistMap p g (GLm φ.toRingHom v) := by
  have e₁ : GLm φ.toRingHom (GLm (algebraMap K S) g) = GLm (algebraMap K T) g :=
    Units.ext (Matrix.ext fun _ _ => φ.commutes _)
  have e₂ : GLm φ.toRingHom (GLm (F K p) v) =
      GLm (F K p) (GLm φ.toRingHom v) :=
    Units.ext (Matrix.ext fun _ _ => map_pow φ _ _)
  unfold twistMap
  rw [map_mul, map_inv, map_mul, e₁, e₂]

private lemma correct (hg : g ∈ G.pts K)
    (π : S →ₐ[K] T) (hs : (RingHom.ker π)^2 = ⊥) (hG : G.IsGroup S)
    {x w} (hx : x ∈ G.pts S) (hw : w ∈ G.pts S)
    (h : GLm π.toRingHom (twistMap p g w) = GLm π.toRingHom x) :
    ∃! y, y ∈ G.pts S ∧ GLm π.toRingHom y = GLm π.toRingHom w ∧ twistMap p g y = x := by
  let b := GLm (algebraMap K S) g * GLm (F K p) w
  have hb : b ∈ G.pts S := hG.mul_mem (G.map_mem _ hg) (G.map_mem _ hw)
  have e : GLm π.toRingHom (b * x⁻¹) = GLm π.toRingHom w := by
    change GLm π.toRingHom (w⁻¹ * b) = _ at h
    rw [map_mul, map_inv, ← h, map_mul _ w⁻¹ b, map_inv]
    group
  have key {y : GL n S} (hey : GLm π.toRingHom y = GLm π.toRingHom w) :
      twistMap p g y = x ↔ y = b * x⁻¹ := by
    unfold twistMap
    rw [F_eq K p π hs hey, inv_mul_eq_iff_eq_mul]
    exact eq_comm.trans eq_mul_inv_iff_mul_eq.symm
  exact ⟨_, ⟨hG.mul_mem hb (hG.inv_mem hx), e, (key e).mpr rfl⟩, fun _ hy =>
    (key hy.2.1).mp hy.2.2⟩

variable (hd : G.ClosureIdeal K) (group : ∀ {S : Type} [CommRing S] [Algebra K S], G.IsGroup S)
    [Algebra.FormallySmooth K (G.Coord K)]

include group

private lemma exists_map (hg : g ∈ G.pts K) :
    ∃ φ : G.Coord K →ₐ[K] G.Coord K, φ.toRingHom.Etale ∧
      GLm φ.toRingHom hd.universal = twistMap p g hd.universal := by
  have tm : twistMap p g hd.universal ∈ G.pts (G.Coord K) :=
    group.mul_mem (group.inv_mem hd.universal_mem)
      (group.mul_mem (G.map_mem _ hg) (G.map_mem _ hd.universal_mem))
  refine ⟨evalPoint K tm, ?_, hd.eval_universal tm⟩
  apply etale_of_correct hd hd _ (fun _ => twistMap p g)
  · intro S _ _ y
    change _ = GLm y.toRingHom (GLm (evalPoint K tm).toRingHom _)
    rw [hd.eval_universal, natural]
  · intro S T _ _ _ _ π hs
    exact fun hx hw h => correct p g hg π hs group hx hw h

include hd in
theorem surjective [IsAlgClosed K] [IsDomain (G.Coord K)] (hg : g ∈ G.pts K) :
    ∃ y ∈ G.pts K, y⁻¹ * GLm (frobenius K p) y = g := by
  have := G.coord_fp K
  obtain ⟨φ,hφ,eφ⟩ := exists_map p 1 hd group group.one_mem
  obtain ⟨ψ,hψ,eψ⟩ := exists_map p g hd group hg
  obtain ⟨u,v,e⟩ := overlap φ ψ hφ hψ
  let a := GLm u.toRingHom hd.universal
  let b := GLm v.toRingHom hd.universal
  have e₁ : GLm u.toRingHom (GLm φ.toRingHom hd.universal) =
      GLm v.toRingHom (GLm ψ.toRingHom hd.universal) :=
    congrArg (fun f : G.Coord K →ₐ[K] K => GLm f.toRingHom hd.universal) e
  rw [eφ,eψ,natural,natural] at e₁
  let L : GL n K →* GL n K := GLm (frobenius K p)
  change a⁻¹ * (1 * L a) = b⁻¹ * (g * L b) at e₁
  refine ⟨a * b⁻¹, group.mul_mem (G.map_mem _ hd.universal_mem)
    (group.inv_mem (G.map_mem _ hd.universal_mem)), ?_⟩
  change _ * L _ = _
  rw [one_mul] at e₁
  rw [map_mul, map_inv, _root_.mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc a⁻¹, e₁]
  group

end Lang
end OAI.NumberTheory.Transcendence.MumfordTate.J.Model
