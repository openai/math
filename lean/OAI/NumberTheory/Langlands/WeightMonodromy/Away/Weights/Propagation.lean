module

public import OAI.NumberTheory.Langlands.RootsBasic
public import OAI.NumberTheory.Langlands.FRep.FRepSimple
public import OAI.NumberTheory.Langlands.WDSize
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import OAI.NumberTheory.Langlands.RootsExact
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic

/-!
# A spectral propagation lemma

Alternative to the manuscript's elliptic primes argument.

Suppose X simple; at a *single* group element g all roots are bounded by r
(in the algebraic AllNormLe sense). Suppose Z semisimple with all roots
at g bounded by 1/r. If X⊗Z has eigenvalue 1 on a set with finitely
many translates covering G, **every** root of X at g has every conjugate
of modulus r.

Proof: multiply shifted determinant equations. This expresses 1 as a
coefficient of X⊗Y with Y in the same spectral cone as Z. Then X^∨
embeds Y, providing the opposite bound.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

namespace Propagation

open Extensions

variable {k G : Type} [Field k] [Group G] {X Y Z : FRep k G}

def Coeff (X : FRep k G) (f : G → k) : Prop :=
  ∃ (v : X) (L : Module.Dual k X), ∀ g, L (X.ρ g v) = f g

variable {f d : G → k}

theorem Coeff.iso (h : Coeff X f) (e : X.Iso Y) : Coeff Y f := by
  obtain ⟨v,L,h⟩ := h
  obtain ⟨e⟩ := e
  refine ⟨e v, L.comp e.toLinearEquiv.symm.toLinearMap, fun g => ?_⟩
  rw [show Y.ρ g (e v) = e (X.ρ g v) from (e.isIntertwining _ _ g v).symm]
  change L (e.toLinearEquiv.symm (e.toLinearEquiv _)) = _
  rw [LinearEquiv.symm_apply_apply]
  exact h g

theorem Coeff.add (h : Coeff X f) (t : Coeff Y d) : Coeff (X.prod Y) (f+d) := by
  obtain ⟨v,L,h⟩ := h
  obtain ⟨w,M,t⟩ := t
  exact ⟨(v,w), L.coprod M, fun g => congrArg₂ _ (h g) (t g)⟩

open scoped TensorProduct

theorem Coeff.mul (h : Coeff X f) (t : Coeff Y d) : Coeff (X.tensor Y) (f*d) := by
  obtain ⟨v,L,h⟩ := h
  obtain ⟨w,M,t⟩ := t
  refine ⟨v ⊗ₜ[k] w, (TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map L M),
    fun g => ?_⟩
  change (TensorProduct.lid k k) (TensorProduct.map L M
    (TensorProduct.map (X.ρ g) (Y.ρ g) (v ⊗ₜ[k] w))) = _
  simp [h, t]

theorem Coeff.constant (h : Coeff X 1) : (1 : FRep k G).IsSubquotient X := by
  obtain ⟨v,L,h⟩ := h
  let T : Submodule k X := {
    carrier := {x | ∀ g, L (X.ρ g x) = L x}
    add_mem' := fun ha hb g => by simp [ha g,hb g]
    smul_mem' := fun c _ ha g => by simp [ha g]
    zero_mem' := fun g => by simp }
  let S : X.Subrep := ⟨T,fun g x hx z => by
    rw [← Module.End.mul_apply, ← map_mul, hx (z*g), hx g]⟩
  let p : (X.sub S).Hom 1 := ⟨L.comp T.subtype, fun g => LinearMap.ext fun x => x.property g⟩
  have hv : L v = 1 := by simpa using h 1
  let v' : X.sub S := ⟨v,fun g => (h g).trans hv.symm⟩
  refine ⟨S,p,fun (x : k) => ⟨x • v', ?_⟩⟩
  change L (x • v) = x
  simp [hv]

variable [IsAlgClosed k] [CharZero k]

structure Band (g : G) (r : ℝ) (X : FRep k G) : Prop where
  ss : X.Semisimple
  bound : ∀ x ∈ X.roots g, AllNormLe x r

def TensorLaw (k G : Type) [Field k] [Group G] : Prop :=
  ∀ X Y : FRep k G, X.Semisimple → Y.Semisimple → (X.tensor Y).Semisimple

variable {g : G} {r s : ℝ}

omit [IsAlgClosed k] in
theorem Band.prod (h : Band g r X) (t : Band g r Y) : Band g r (X.prod Y) := by
  refine ⟨h.ss.prod t.ss, fun x hx => ?_⟩
  rw [FRep.roots_prod, Multiset.mem_add] at hx
  exact hx.elim (h.bound x) (t.bound x)

theorem Band.tensor (law : TensorLaw k G) (h : Band g r X) (t : Band g s Y) :
    Band g (r*s) (X.tensor Y) := by
  refine ⟨law _ _ h.ss t.ss, fun x hx => ?_⟩
  rw [FRep.roots_tensor, Multiset.mem_tensor] at hx
  obtain ⟨a,ha,b,hb,rfl⟩ := hx
  exact (h.bound a ha).mul (t.bound b hb)

structure Frame (X : FRep k G) where
  g : G
  r : ℝ
  rp : 0 < r
  upper : Band g r X
  tensor : TensorLaw k G

variable (D : Frame X)

def Cone (f : G → k) := ∃ Y, Band D.g D.r⁻¹ Y ∧ Coeff (X.tensor Y) f

variable {D}

omit [IsAlgClosed k] in
theorem cone_zero : Cone D 0 :=
  ⟨0, ⟨by simp, by simp⟩, 0, 0, by simp⟩

omit [IsAlgClosed k] in
theorem Cone.add (h : Cone D f) (t : Cone D d) : Cone D (f+d) := by
  obtain ⟨Y,hy,h⟩ := h
  obtain ⟨Z,hz,t⟩ := t
  exact ⟨_,hy.prod hz,(h.add t).iso (X.tensor_prod ..).symm⟩

omit [IsAlgClosed k] in
theorem Cone.smul (h : Cone D f) (a : k) : Cone D (a • f) := by
  obtain ⟨Y,hy,v,L,h⟩ := h
  exact ⟨Y,hy,v,a • L,fun z => by simp [h]⟩

theorem Cone.mul (h : Cone D f) (t : Cone D d) : Cone D (f*d) := by
  obtain ⟨Y,hy,h⟩ := h
  obtain ⟨Z,hz,t⟩ := t
  refine ⟨Y.tensor (X.tensor Z), ?_, (h.mul t).iso (X.tensor_assoc ..)⟩
  simpa [D.rp.ne'] using hy.tensor D.tensor (D.upper.tensor D.tensor hz)

variable (D)

/-- At `none` the constant term; values elsewhere differ by a cone coefficient. -/
def ring : Subring (Option G → k) where
  carrier := {p | Cone D (fun x => p (some x) - p none)}
  zero_mem' := by
    change Cone D _
    simp
    exact cone_zero
  one_mem' := by
    change Cone D _
    simp
    exact cone_zero
  add_mem' := by
    intro p q hp hq
    change Cone D _ at hp hq ⊢
    convert hp.add hq using 1
    ext; simp; ring
  neg_mem' := by
    intro p hp
    change Cone D _ at hp ⊢
    convert hp.smul (-1) using 1
    ext; simp; ring
  mul_mem' := by
    intro p q hp hq
    change Cone D _ at hp hq ⊢
    convert ((hp.mul hq).add (hp.smul (q none))).add (hq.smul (p none)) using 1
    ext; simp; ring

def ev (x : Option G) : ring D →+* k :=
  (Pi.evalRingHom (fun _ => k) x).comp (ring D).subtype

variable {D}

theorem determinant (hz : Band D.g D.r⁻¹ Z) (c : G) :
    ∃ p : ring D, ev D none p = 1 ∧
      ∀ x, 1 ∈ (X.tensor Z).roots (x*c) → ev D (some x) p = 0 := by
  let Y := X.tensor Z
  let b := Module.finBasis k Y
  let A (o : Option G) := LinearMap.toMatrix b b (o.elim 0 (fun x => Y.ρ (x*c)))
  have mem i j : (fun o => A o i j) ∈ ring D := by
    change Cone D _
    refine ⟨Z,hz,Y.ρ c (b j), b.coord i, fun x => ?_⟩
    change b.coord i (Y.ρ x _) = _
    simp [A, LinearMap.toMatrix_apply]
  let M := Matrix.of fun i j => (⟨_, mem i j⟩ : ring D)
  have eqn o : ev D o (1-M).det = (1 - A o).det := by
    rw [RingHom.map_det, map_sub, map_one]
    rfl
  refine ⟨(1-M).det, ?_, fun x hx => ?_⟩
  · simp [eqn,A]
  · rw [eqn]
    have hz : (Y.ρ (x*c)).charpoly.eval 1 = 0 := Polynomial.isRoot_of_mem_roots hx
    rw [LinearMap.eval_charpoly, map_one, ← LinearMap.det_toMatrix b, map_sub,
      LinearMap.toMatrix_one] at hz
    exact hz

theorem dual_bound (sim : X.Simple)
    (hz : Band D.g D.r⁻¹ Z) {s : Finset G}
    (cover : ∀ x, ∃ c ∈ s, 1 ∈ (X.tensor Z).roots (x*c)) :
    ∀ y ∈ X.dual.roots D.g, AllNormLe y D.r⁻¹ := by
  choose p hp h using determinant hz
  let P := ∏ c ∈ s, p c
  have n : ev D none P = 1 := by simp [P,hp]
  have z x : ev D (some x) P = 0 := by
    obtain ⟨c,hc,hh⟩ := cover x
    unfold P
    rw [map_prod]
    exact Finset.prod_eq_zero hc (h _ _ hh)
  have goal : Cone D 1 := by
    have t : Cone D (fun x => ev D (some x) P - ev D none P) := P.property
    convert t.smul (-1) using 1
    ext; simp [z,n]
  obtain ⟨Y,hy,c⟩ := goal
  have e := c.constant.embeds ((D.upper.tensor D.tensor hy).ss)
  rw [FRep.simple_one.embeds_iff, FRep.homDim_tensor_right,
    (X.dual.one_tensor).homDim (FRep.Iso.refl Y), ← sim.dual.embeds_iff] at e
  obtain ⟨W,we⟩ := e.exists_ses
  intro y mem
  apply hy.bound y
  rw [we.roots, Multiset.mem_add]
  exact .inl mem

omit [IsAlgClosed k] in
theorem equal_bound (hr : 0 < r) (x : k) (hx : x ≠ 0) (a : AllNormLe x r)
    (b : AllNormLe x⁻¹ r⁻¹) : HasAllNorm x r := by
  have : @Algebra.IsAlgebraic ℚ (algebraicClosure ℚ k) _ _ (DivisionRing.toRatAlgebra) :=
    algebraicClosure.isAlgebraic ℚ k
  let i := (algebraicClosure ℚ k).val
  lift x to algebraicClosure ℚ k using mem_algebraicClosure_iff.mpr a.1
  apply (hasAllNorm_map_iff (x := x) i).mpr
  refine hasAllNorm_iff.mpr fun σ => le_antisymm
    (allNormLe_iff.mp ((allNormLe_map_iff i).mp a) σ) ?_
  have t := allNormLe_iff.mp ((allNormLe_map_iff (x := x⁻¹) i).mp b) σ
  rw [map_inv₀, norm_inv] at t
  have nz : x ≠ 0 := fun eq => hx (by simp [eq])
  exact (inv_le_inv₀ (norm_pos_iff.mpr ((map_ne_zero σ).mpr nz)) hr).mp t

theorem propagate (law : TensorLaw k G) (sim : X.Simple)
    (hr : 0 < r) (hx : ∀ x ∈ X.roots g, AllNormLe x r)
    (hz : Band g r⁻¹ Z) {s : Finset G}
    (cover : ∀ x, ∃ c ∈ s, 1 ∈ (X.tensor Z).roots (x*c)) :
    ∀ x ∈ X.roots g, HasAllNorm x r := by
  let D : Frame X := ⟨g,r,hr,⟨sim.semisimple,hx⟩,law⟩
  intro x h
  have ne : x ≠ 0 := by rintro rfl; simp at h
  refine equal_bound hr x ne (hx x h) (dual_bound (D := D) sim hz cover _ ?_)
  rw [FRep.roots_dual]
  exact Multiset.mem_map.mpr ⟨_,h,rfl⟩

end Propagation
end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
