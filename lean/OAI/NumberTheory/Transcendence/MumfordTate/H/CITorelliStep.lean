module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.IHomTwist
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Contract
public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgEqns
public import Mathlib.Basic.Complex.Basic


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Torelli

open ModSh Function

variable {X : Type} [TopologicalSpace X] {R : RingSh.{_,0} (TopSite X)}

abbrev ShM (R : RingSh.{_,0} (TopSite X)) := ModSh.{_,0,0} R

variable (P : Format) (L : LineBundle R)

abbrev weightN : P.I → ℤ := fun i ↦ P.d i
abbrev weightA : P.J → ℤ := fun _ ↦ 1
abbrev N := L.negSum (weightN P)
abbrev A := L.negSum (weightA P)

/-- The Jac presentation. -/
structure Jac (C : ShM R) where
  j : (N P L).Hom (A P L)
  q : (A P L).Hom C
  ses : ShortExact j q
  vb : C.VBOfRank (P.m+1)


/-- Wedge twist. -/
abbrev W (E : ShM R) (p : ℕ) (t : ℤ) : ShM R :=
  (E.exterior p).twistBy L t

/-- Cohomology of a wedge twist. -/
abbrev T (E : ShM R) (p : ℕ) (t n : ℤ) := (W L E p t).H n

variable {P} {L} {C E : ShM R} {p : ℕ} {t u n n' : ℤ}

namespace Jac

variable (J : Jac P L C)

/-- Stalk values of q on standard basis. -/
def dx (j : P.J) (x : X) : C x :=
  J.q x (show P.J → R x from Pi.single j 1)

/-- InternalHom(C,M). -/
abbrev Borrow (M : ShM R) : ShM R := J.vb.fp.ihom M

/-- Short exact sequence for InternalHom(-,M). -/
lemma borrowSES (M : ShM R) :
    ShortExact ((L.fp_negSum _).precomp J.vb.fp M J.q)
      ((L.fp_negSum _).precomp (L.fp_negSum _) M J.j) :=
  J.ses.precomp _ _ J.vb.vb M

/-- Wedge curried. -/
def insertW (p : ℕ) (t : ℤ) :
    (W L C p t).Hom (J.Borrow (W L C (p+1) t)) :=
  (J.vb.fp.ihomTwist _ (L^t)).symm.toHom.comp
    ((J.vb.fp.curry (C.wedgeLeft p).flip).tw L t)

@[simp]
lemma insertW_stalk (p : ℕ) (t : ℤ) (x) :
    J.insertW p t x = (Wedge.prepend p).flip := rfl

/-- Contract the borrowed factor. -/
def traceW (f : E.Hom C) (p : ℕ) (t : ℤ) :
    (J.Borrow (W L E (p+1) t)).Hom (W L E p t) :=
  ((J.vb.vb.contractHom p f).tw L t).comp
    (J.vb.fp.ihomTwist _ (L^t)).toHom

@[simp]
lemma traceW_stalk (f : E.Hom C) (p : ℕ) (t : ℤ) (x) :
    letI := (J.vb.vb x).free
    letI := (J.vb.vb x).finite
    J.traceW f p t x = Wedge.contractHom p (f x) := rfl

/-- Left-wedge by dxⱼ, as operator on twists. -/
def dxW (j : P.J) (p : ℕ) (t : ℤ) :
    (W L C p t).Hom (W L C (p+1) (t+1)) :=
  (L.fromNegHom (weightA P) _ t j _ rfl).comp <|
    ((L.fp_negSum _).precomp J.vb.fp _ J.q).comp
      (J.insertW p t)

lemma dxW_stalk (j : P.J) (p : ℕ) (t : ℤ) (x) :
    J.dxW j p t x = Wedge.prepend p (J.dx j x) := rfl

def jump (i : P.I) (M : ShM R) (ht : t+P.d i = u) (hn : n+1 = n') :
    (M.twistBy L u).H n →+ (J.Borrow (M.twistBy L t)).H n' :=
  ((J.borrowSES (M.twistBy L t)).conn hn).comp
    ((L.intoNegHom (weightN P) M t i u ht).H n)

/-- The κ operator. -/
def kappa (f : E.Hom C) (i : P.I) (p : ℕ) (ht : t+P.d i = u) (hn : n+1 = n') :
    T L E (p+1) u n →+ T L E p t n' :=
  ((J.traceW f p t).H n').comp (J.jump i _ ht hn)

lemma kappa_apply (f : E.Hom C) (i : P.I) (ht : t+P.d i = u) (hn : n+1 = n')
    (a : T L E (p+1) u n) :
    J.kappa f i p ht hn a = (J.traceW f p t).H n' (J.jump i _ ht hn a) := rfl

/-- Naturality with respect to any map on twists. -/
lemma jump_nat {M M' : ShM R} {t' u' : ℤ}
    (i : P.I) (ht : t+P.d i = u) (ht' : t'+P.d i = u') (hn : n+1 = n')
    (s : (M.twistBy L t).Hom (M'.twistBy L t'))
    (v : (M.twistBy L u).Hom (M'.twistBy L u'))
    (h : ∀ x w, s x w = v x w) (a) :
    (J.vb.fp.postcomp s).H n' (J.jump i M ht hn a) =
      J.jump i M' ht' hn (v.H n a) := by
  simp only [jump, AddMonoidHom.comp_apply]
  rw [← (J.borrowSES _).conn_natural (J.borrowSES _) _
    ((L.fp_negSum _).postcomp s) ((L.fp_negSum _).postcomp s) rfl rfl]
  congr 1
  refine Hom.H_square_of_stalk (fun x w ↦ LinearMap.ext fun z ↦ ?_) _
  change s x ((show R x from z i) • w) = _
  rw [map_smul, h]; rfl

lemma kappa_map (f : E.Hom C) (i : P.I) (ht : t+P.d i = u) (hn : n+1 = n')
    (a : T L E (p+1) u n) :
    ((f.exterior p).tw L t).H n' (J.kappa f i p ht hn a) =
      J.kappa (.id C) i p ht hn (((f.exterior (p+1)).tw L u).H n a) := by
  rw [kappa_apply, kappa_apply,
    ← J.jump_nat i ht ht hn ((f.exterior _).tw L t) _ (fun _ _ ↦ rfl)]
  refine Hom.H_square_of_stalk (fun x w ↦ ?_) _
  have := (J.vb.vb x).free
  have := (J.vb.vb x).finite
  exact Wedge.map_contractHom (f x) LinearMap.id w

lemma kappa_twistMul (f : E.Hom C) {t' u' d : ℤ} {s : R.Raw} (hs : (L^d).Reg s)
    (i : P.I) (ht : t+P.d i = u) (ht' : t'+P.d i = u')
    (et : d+t = t') (eu : d+u = u') (hn : n+1 = n') (a : T L E (p+1) u n) :
    ((E.exterior p).twistMul L t t' hs et).H n' (J.kappa f i p ht hn a) =
      J.kappa f i p ht' hn (((E.exterior _).twistMul L u u' hs eu).H n a) := by
  rw [kappa_apply,kappa_apply,← J.jump_nat i ht ht' hn (twistMul
    (E.exterior _) L _ _ hs et) _ (fun _ _ ↦ rfl)]
  exact Hom.H_square_of_stalk (fun x w ↦ (map_smul (J.traceW f p t x) (s x) w).symm) _

lemma kappa_contract (f : E.Hom C) (η : E.Hom R.self)
    (i : P.I) (ht : t+P.d i = u) (hn : n+1 = n')
    (a : T L E (p+2) u n) :
    ((η.contract p).tw L t).H n' (J.kappa f i (p+1) ht hn a) =
      -(J.kappa f i p ht hn (((η.contract (p+1)).tw L u).H n a)) := by
  rw [kappa_apply,kappa_apply,
    ← J.jump_nat i ht ht hn ((η.contract (p+1)).tw L t) _ (fun _ _ ↦ rfl)]
  conv_rhs => rw [← Hom.evalH_apply, ← map_neg, Hom.evalH_apply]
  refine Hom.H_square_of_stalk (fun x w ↦ ?_) _
  have := (J.vb.vb x).free
  have := (J.vb.vb x).finite
  exact Wedge.contract_contractHom (η x) (f x) w

/-! ## The step -/

end Jac

lemma H_eq_zsmul {M : ShM R} {f : M.Hom M} (z : ℤ)
    (h : ∀ x w, f x w = z • w) (a : M.H n) :
    f.H n a = z • a := by
  have hf : f = z • Hom.id M := by
    refine Hom.ext <| funext fun x ↦ ?_
    change _ = Hom.stalkAddHom x (z • Hom.id M)
    rw [map_zsmul]
    exact LinearMap.ext (h x)
  rw [hf,← Hom.evalH_apply,map_zsmul,Hom.evalH_apply,Hom.id_H]; rfl


lemma zsmul_H_bijective (α : ℂ →+* R.Sections)
    {z : ℤ} (hz : z ≠ 0) (M : ShM R) (n : ℤ) :
    Bijective (fun a : M.H n ↦ z • a) := by
  let := M.scalar α
  have : (z : ℂ) ≠ 0 := by exact_mod_cast hz
  rw [show (fun a : M.H n ↦ z • a) = (fun a ↦ (z : ℂ) • a) by
    funext; rw [Int.cast_smul_eq_zsmul]]
  exact (MulAction.toPerm (β := M.H n) (Units.mk0 _ this)).bijective

namespace Jac
variable (J : Jac P L C)

lemma trace_insert (x : T L C p t n) :
    (J.traceW (.id C) p t).H n ((J.insertW p t).H n x) =
      ((P.m:ℤ) + 1 - p) • x := by
  rw [Hom.H_comp_apply]
  refine H_eq_zsmul _ (fun y w ↦ ?_) _
  have := (J.vb.vb y).free
  have := (J.vb.vb y).finite
  obtain ⟨b⟩ := J.vb.exists_basis y
  change Wedge.contractHom p LinearMap.id ((Wedge.prepend p).flip w) = _
  rw [Wedge.contractHom_prepend b, ← Int.cast_smul_eq_zsmul (R y)]
  simp

lemma insert_boundary (hn : n+1 = n') (x : T L C p t n')
    (hx : ∀ j, (J.dxW j p t).H n' x = 0) :
    ∃ β, (J.borrowSES (W L C (p+1) t)).conn hn β = (J.insertW p t).H n' x := by
  apply ((J.borrowSES _).les.left hn _).mp
  refine (L.negHom_decomp (weightA P) t (fun _ ↦ t+1) (fun _ ↦ rfl) n' (M := C.exterior (p+1)) _).symm.trans ?_
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj := hx j
  rw [dxW, ← Hom.H_comp_apply, ← Hom.H_comp_apply] at hj
  rw [hj,map_zero]

/-- Key step: below top exterior degree, κ images generate everything
annihilated by wedging on the left by the coordinate differentials. -/
theorem step (α : ℂ →+* R.Sections) (hp : p < P.m + 1)
    (hn : n+1 = n') (x : T L C p t n')
    (hx : ∀ j, (J.dxW j p t).H n' x = 0) :
    ∃ y : ∀ i, T L C (p+1) (t + P.d i) n,
      x = ∑ i, J.kappa (.id C) i p (t := t) rfl hn (y i) := by
  have hz : (P.m:ℤ) + 1 - p ≠ 0 := by omega
  obtain ⟨x,rfl⟩ := (zsmul_H_bijective α hz _ _).2 x
  obtain ⟨β,hβ⟩ := J.insert_boundary hn x fun j ↦ by
    exact (zsmul_H_bijective α hz _ _).1 (by simpa using hx j)
  beta_reduce
  rw [← J.trace_insert x, ← hβ, ← L.negHom_decomp (weightN P) t
    (fun i ↦ t + P.d i) (fun _ ↦ rfl) n (M := C.exterior (p+1)) β, map_sum, map_sum]
  exact ⟨fun i ↦ (L.fromNegHom (weightN P) _ t i _ rfl).H n β, rfl⟩

end Jac
end OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Torelli
