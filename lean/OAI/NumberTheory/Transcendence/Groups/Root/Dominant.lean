module

public import OAI.NumberTheory.Transcendence.Groups.Root.Triangular
import Mathlib.Algebra.Lie.Weights.Basic

/-!
# Dominant weights

For each simple-positive root, take the corresponding sl₂-triple.
In a highest weight model for a dominant β, the lowering operator f
is locally nilpotent: a suitable iterate on the vacuum is killed by
all positive roots, hence zero. By cyclicity we can propagate
local nilpotence.

This gives the needed reflection invariance. Thus the module is
finite-dimensional. Now read off the separating representation
by starting with a dominant detecting functional.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.Root

attribute [local instance 100] LieRing.ofAssociativeRing

open Matrix Function

variable {n : Type} [Fintype n] [DecidableEq n]
variable {G L T : Subgroup (GL n ℂ)}

namespace Chamber

open LieModule

variable {C : Chamber L T}
variable {χ ψ : T →* ℂˣ} {h : cocharacters T}
variable {e f x : lieOf L}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  [LieRingModule (lieOf L) V] [LieModule ℂ (lieOf L) V]
variable {β η : Weight T} {u : V}

lemma Eigen.shift_pow (hu : C.Eigen η u) (he : InWeight L χ e.val) (k : ℕ) :
    C.Eigen (η + (k : ℂ) • diff χ) ((toEnd ℂ (lieOf L) V e ^ k) u) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Nat.cast_succ,add_smul,one_smul,← add_assoc,pow_succ',Module.End.mul_apply,
      toEnd_apply_apply]
    exact ih.shift he

private lemma reflects_nat (ht : IsSl2Triple (C.hIn (incl h)) e f)
    (he : InWeight L χ e.val) (hf : InWeight L χ⁻¹ f.val) (hr : Regular χ)
    (hn : ∀ u, ∃ k : ℕ, (toEnd ℂ (lieOf L) V e ^ k) u = 0)
    (ho : C.Occurs V η) (ha : ∃ a : ℕ, η (incl h) = a) :
    C.Occurs V (dualMirror χ h η) := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨u,hu,hne⟩ := ho
  obtain ⟨k,hk,hk'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (by simpa) (hn u)
  have hp : ht.HasPrimitiveVectorWith ((toEnd ℂ (lieOf L) V e ^ k) u)
      (η (incl h) + 2 * (k : ℂ)) :=
    ⟨hk,ht.lie_h_pow_toEnd_e (hu _) k,(IsSl2Triple.lie_e_pow_toEnd_e k).trans hk'⟩
  have hnat : η (incl h) + 2 * (k : ℂ) = (↑(a + 2*k) : ℂ) := by simp [ha]
  refine ⟨_,?_,hp.pow_toEnd_f_ne_zero_of_eq_nat hnat (i := a+k) (by omega)⟩
  have heig := (hu.shift_pow he k).shift_pow hf (a+k)
  rw [diff_inv hr,Nat.cast_add,smul_neg,add_smul,neg_add_rev, ← add_assoc,
    add_neg_cancel_right] at heig
  rw [dualMirror,ha,sub_eq_add_neg]
  exact heig

private lemma reflects_int (ht : IsSl2Triple (C.hIn (incl h)) e f)
    (he : InWeight L χ e.val) (hf : InWeight L χ⁻¹ f.val) (hr : Regular χ)
    (hen : ∀ u, ∃ k : ℕ, (toEnd ℂ (lieOf L) V e ^ k) u = 0)
    (hfn : ∀ u, ∃ k : ℕ, (toEnd ℂ (lieOf L) V f ^ k) u = 0)
    (ho : C.Occurs V η) (ha : η (incl h) ∈ ints) :
    C.Occurs V (dualMirror χ h η) := by
  obtain ⟨a,ha⟩ := ha
  change (a : ℂ) = _ at ha
  obtain hp|hn := le_total 0 a
  · apply reflects_nat ht he hf hr hen ho
    exact ⟨a.toNat, by rw [← ha]; exact_mod_cast (Int.toNat_of_nonneg hp).symm⟩
  · have ht' : IsSl2Triple (C.hIn (incl (-h))) f e := by
      rw [map_neg,map_neg]
      exact ht.symm
    have heq : dualMirror χ⁻¹ (-h) η = dualMirror χ h η := by
      simp [dualMirror,diff_inv hr]
    rw [← heq]
    have hfin : InWeight L (χ⁻¹)⁻¹ e.val := by rwa [inv_inv χ]
    apply reflects_nat ht' hf hfin hr.inv hfn ho
    exact ⟨(-a).toNat, by
      rw [map_neg,map_neg,← ha]
      exact_mod_cast (Int.toNat_of_nonneg (neg_nonneg.mpr hn)).symm⟩

lemma Simple.stable [TorusTheory] (hs : C.Simple χ) (hp : C.Positive ψ)
    (hf : InWeight L χ⁻¹ f.val) (hx : InWeight L ψ x.val)
    (hz : (x.val * f.val).trace = 0) (hne : ⁅x,f⁆ ≠ 0) :
    C.Positive (ψ * χ⁻¹) ∧ (⁅x,f⁆.val * f.val).trace = 0 := by
  have hd : ψ ≠ χ := by
    rintro rfl
    exact hne (Subtype.ext (C.bracket_zero hx hf hz))
  have hr : IsRoot L (ψ * χ⁻¹) :=
    ⟨fun h => hd ((mul_inv_eq_one (a := ψ) (b := χ)).mp h), hp.regular.mul hs.regular.inv,
     _, fun h => hne (Subtype.ext h), hx.bracket hf⟩
  constructor
  · refine ⟨hr,?_⟩
    by_contra! hn
    have hi : C.Positive ((ψ * χ⁻¹)⁻¹) := ⟨C.root_inv hr, by
      rw [C.height_inv hr.regular]
      exact neg_pos.mpr (lt_of_le_of_ne hn (C.height_ne_zero hr))⟩
    exact hs.indec hp hi (by rw [mul_inv_rev ψ,inv_inv χ,mul_comm χ,mul_inv_cancel_left])
  · change (⁅x.val,f.val⁆ * f.val).trace = 0
    rw [LieRing.of_associative_ring_bracket,sub_mul,trace_sub,trace_mul_cycle x.val,
      sub_self]

namespace Model

variable (M : C.Model β V)

lemma perp [TorusTheory] (hs : C.Simple χ) (hf : InWeight L χ⁻¹ f.val)
    (hp : C.Positive ψ) (hx : InWeight L ψ x.val) (hz : (x.val * f.val).trace = 0)
    (k : ℕ) :
    ⁅x,(toEnd ℂ (lieOf L) V f ^ k) M.v⁆ = 0 := by
  induction k generalizing ψ x with
  | zero => simpa using M.high hp x hx
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,toEnd_apply_apply,leibniz_lie,
      ih hp hx hz, lie_zero,add_zero]
    obtain he|hne := eq_or_ne ⁅x,f⁆ 0
    · rw [he,zero_lie]
    · obtain ⟨hp',hz'⟩ := hs.stable hp hf hx hz hne
      exact ih hp' (hx.bracket hf) hz'

lemma annihilate [TorusTheory] (hs : C.Simple χ)
    (ht : IsSl2Triple (C.hIn (incl h)) e f)
    (he : InWeight L χ e.val) (hf : InWeight L χ⁻¹ f.val)
    (k : ℕ) (hk : β (incl h) = k) :
    (toEnd ℂ (lieOf L) V f ^ (k+1)) M.v = 0 := by
  have hprim : ht.HasPrimitiveVectorWith M.v (k : ℂ) :=
    ⟨M.nonzero,by rw [M.highest,hk],M.high hs.toPositive e he⟩
  apply M.vanishes
  · rw [pow_succ',Module.End.mul_apply,toEnd_apply_apply,M.low hs.toPositive _ hf]
  intro ψ hp x hx
  by_cases heq : ψ = χ
  case neg =>
    exact M.perp hs hf hp hx
      (hx.trace_orthogonal hf (fun he => heq (inv_injective he.symm))) _
  subst ψ
  have htr : (e.val * f.val).trace ≠ 0 := by
    intro hz
    apply ht.h_ne_zero
    rw [← ht.lie_e_f]
    exact Subtype.ext (C.bracket_zero he hf hz)
  let a := (x.val * f.val).trace / (e.val * f.val).trace
  have hw : InWeight L χ (x - a • e).val := by
    rw [← mem_adjWeight C.torus.le]
    exact sub_mem ((mem_adjWeight _ _ _).mpr hx) ((mem_adjWeight _ _ _).mpr (he.smul _))
  have hz : ((x - a • e).val * f.val).trace = 0 := by
    change ((x.val - a • e.val) * f.val).trace = 0
    rw [sub_mul,trace_sub,smul_mul_assoc,trace_smul,smul_eq_mul,
      div_mul_cancel₀ _ htr,sub_self]
  have h := M.perp hs hf hp hw hz (k+1)
  rwa [sub_lie,smul_lie,hprim.lie_e_pow_succ_toEnd_f,
    sub_self,mul_zero,zero_smul,smul_zero,sub_zero] at h

lemma nilpotent [TorusTheory] (hr : IsRoot L χ) (he : InWeight L χ e.val)
    (hv : ∃ k : ℕ, (toEnd ℂ (lieOf L) V e ^ k) M.v = 0) :
    ∀ u, ∃ k : ℕ, (toEnd ℂ (lieOf L) V e ^ k) u = 0 := by
  have hn : IsNilpotent (toEnd ℂ (lieOf L) (lieOf L) e) := by
    obtain ⟨z,hz⟩ := C.exists_diff_ne_zero hr
    apply nilpotent_shift (x := toEnd ℂ (lieOf L) (lieOf L) (C.hIn z)) hz
    rw [← LieHom.map_lie,C.h_lie he,map_smul]
  suffices ∀ u, u ∈ (toEnd ℂ (lieOf L) V e).maxGenEigenspace 0 from by
    simpa only [Module.End.mem_maxGenEigenspace,zero_smul,sub_zero]
  refine M.cyclic _ ?_ ?_
  · simpa only [Module.End.mem_maxGenEigenspace,zero_smul,sub_zero]
  intro x u hu
  rw [← zero_add (0 : ℂ)]
  refine lie_mem_maxGenEigenspace_toEnd ?_ hu
  obtain ⟨k,hk⟩ := hn
  rw [Module.End.mem_maxGenEigenspace]
  exact ⟨k,by rw [zero_smul,sub_zero,hk,LinearMap.zero_apply]⟩

include M

lemma finite_of_dominant [TorusTheory] (hd : C.Dominant β) :
    FiniteDimensional ℂ V := by
  apply M.finite_dim
  intro χ h hs hh η ho
  obtain ⟨e,f,he,hf,ht⟩ := hh.triple
  obtain ⟨k,hk⟩ := hd hs hh
  let e' : lieOf L := ⟨e,he.mem⟩
  let f' : lieOf L := ⟨f,hf.mem⟩
  have ht' : IsSl2Triple (C.hIn (incl h)) e' f' :=
    (TorusTheory.triple_iff (lieOf L).incl Subtype.val_injective ..).mp ht
  refine reflects_int ht' he hf hs.regular ?_ ?_ ho ?_
  · refine M.nilpotent hh.root he ⟨1,?_⟩
    rw [pow_one,toEnd_apply_apply,M.high hs.toPositive e' he]
  · exact M.nilpotent (C.root_inv hh.root) hf ⟨_, M.annihilate hs ht' he hf k hk⟩
  · have hi : β (incl h) ∈ ints := ⟨k, by rw [hk]; exact Int.cast_natCast k⟩
    simpa using ints.sub_mem hi ((M.weight_bound ho).2.2 h)

end Model
end Chamber

theorem LieSeparator.assemblyStep [RootBasics] : LieSeparator where
  witness {n} _ _ {L T} b D hle x hx := by
    obtain ⟨C⟩ := b.exists_chamber
    obtain ⟨β,hb,hd⟩ := C.exists_dominant D hle x hx
    obtain ⟨V,_,_,_,_,⟨M⟩⟩ := C.exists_model β
    have := M.finite_of_dominant hd
    obtain ⟨a,w,hw⟩ := exists_basis_of_iSup (C.eigenspace V) M.span (Module.finBasis ℂ V)
    have he (i) : C.Eigen (w i) (a i) := hw i
    have hcon (i) (y : cocharacters T) : β (incl y) - w i (incl y) ∈ ints :=
      (M.weight_bound ⟨_,he i,a.ne_zero i⟩).2.2 y
    have : Nontrivial V := ⟨_,_,M.nonzero⟩
    refine ⟨_, _, _, ⟨⟨0, Module.finrank_pos⟩⟩,
      (LinearMap.toMatrixAlgEquiv a).toAlgHom.toLieHom.comp
        (LieModule.toEnd ℂ (lieOf L) V), w, ?_⟩
    constructor
    · intro y
      ext i j
      change LinearMap.toMatrix a a (LieModule.toEnd ℂ (lieOf L) V (C.hIn y)) i j = _
      rw [LinearMap.toMatrix_apply,LieModule.toEnd_apply_apply,he j y]
      obtain rfl|hne := eq_or_ne i j
      · simp
      · simp [hne]
    · intro i j y
      have hr := ints.sub_mem (hcon j y) (hcon i y)
      simpa using hr
    · exact fun y hy i => (hb.transfer (hcon i)).integral y hy
    · exact fun i => (hb.transfer (hcon i)).separates
    · intro y
      obtain ⟨d,hd',hi⟩ := hb.denom y
      exact ⟨d,hd',fun i => by simpa using ints.sub_mem hi (hcon i (d • y))⟩

end OAI.NumberTheory.Transcendence.Groups.Root
