module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Quilt.Frame
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Horrocks for local unique factorization domains

The local theorem used for patching (`horrocks`), hence also the
consequence `monic_trivial` over nonlocal UFDs via Quillen patching.

Matrix-idempotent version. Suppose a projective module E over the polynomial
ring is free after inverting a monic. Take a rectangular frame and coframe,
composing either way to multiplication by a monic. Rank one is easy by gcd
(`free_one`). Otherwise the first column c pairs with first row v to that monic.
We can construct a second column b independent after specialization (using the
second coframe row, made primitive after specialization). Then d = c times a
high power of X plus b is unimodular: v(d) monic, and d is unimodular after
specialization. The complement of d in E remains free off a monic by matrix
arithmetic (`Collar.complement`), so we can induct.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Quilt

open Matrix

variable {R : Type} [CommRing R] {I J : Type} [Fintype I] [Fintype J]

lemma free_one [IsDomain R] [UniqueFactorizationMonoid R]
    {E : Matrix I I R} {f : R} (nz : f ≠ 0) (fr : Framed E f 1) : FreeMat E := by
  let : NormalizedGCDMonoid R := Classical.arbitrary _
  obtain ⟨U,V,a,b⟩ := fr
  let g := Finset.univ.gcd (V 0)
  have : ∀ i, f ∣ U i 0 * g := by
    intro i
    refine dvd_trans (Finset.dvd_gcd (fun j _ => ?_)) (Finset.gcd_mul_left' ..).dvd
    have := congrArg (fun M => M i j) a
    simp [Matrix.mul_apply] at this
    rw [this]; exact dvd_mul_right ..
  choose u hu using this
  choose v hv using (show ∀ j, g ∣ V 0 j from fun _ => Finset.gcd_dvd (Finset.mem_univ _))
  let W := Matrix.of (fun i (_ : Fin 1) => u i)
  let D := Matrix.of (fun (_ : Fin 1) j => v j)
  have we : g • U = f • W := by
    ext i j; have : j = 0 := Subsingleton.elim ..; subst j
    exact (mul_comm ..).trans (hu i)
  have de : V = g • D := by
    ext i j; have : i = 0 := Subsingleton.elim ..; subst i
    exact hv j
  refine ⟨1,W,D, ?_, ?_⟩ <;> rw [one_smul] <;> apply cancel nz
  · rw [← a, de, Matrix.mul_smul, ← Matrix.smul_mul, ← we, Matrix.smul_mul]

  · rw [← b, de, Matrix.smul_mul, ← Matrix.mul_smul, ← we, Matrix.mul_smul]

abbrev Needle (I R : Type) := Matrix I (Fin 1) R
abbrev Wire (I R : Type) := Matrix (Fin 1) I R

variable {r : ℕ} {f : R} {E : Matrix I I R}

def packCol (c : Needle I R) (M : Matrix I (Fin r) R) : Matrix I (Fin (r+1)) R :=
  Matrix.of fun i => Fin.cons (c i 0) (M i)

def packRow (d : Wire I R) (N : Matrix (Fin r) I R) : Matrix (Fin (r+1)) I R :=
  Matrix.of <| Fin.cons (d 0) (fun j => N j)

omit [Fintype I] in
lemma pack_out (c : Needle I R) (M : Matrix I (Fin r) R) (d : Wire I R) (N : Matrix (Fin r) I R) :
    packCol c M * packRow d N = c*d + M*N := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [packCol,packRow,Matrix.mul_apply]

lemma pack_in {c : Needle I R} {M : Matrix I (Fin r) R} {d : Wire I R} {N : Matrix (Fin r) I R} :
    packRow d N * packCol c M = f • 1 ↔
      d*c = f • 1 ∧ N*M = f • 1 ∧ d*M = 0 ∧ N*c = 0 := by
  simp [← Matrix.ext_iff, forall_and, Matrix.mul_apply,Fin.forall_fin_succ, packRow, packCol,
    Matrix.one_apply, show ∀ i : Fin r, 0 ≠ i.succ from fun _ => Ne.symm (Fin.succ_ne_zero _)]
  tauto

structure Collar (E : Matrix I I R) (f : R) (r : ℕ) where
  c : Needle I R
  v : Wire I R
  M : Matrix I (Fin r) R
  N : Matrix (Fin r) I R
  outer : c*v + M*N = f • E
  vc : v*c = f • 1
  nm : N*M = f • 1
  vm : v*M = 0
  nc : N*c = 0

lemma Framed.collar (h : Framed E f (r+1)) : Nonempty (Collar E f r) := by
  obtain ⟨U,V,a,b⟩ := h
  obtain ⟨c,M,rfl⟩ : ∃ c M, packCol c M = U := by
    refine ⟨Matrix.of fun i _ => U i 0, Matrix.of fun i j => U i j.succ, ?_⟩
    ext i j; cases j using Fin.cases <;> simp [packCol]
  obtain ⟨v,N,rfl⟩ : ∃ v N, packRow v N = V := by
    refine ⟨Matrix.of fun _ i => V 0 i, Matrix.of fun j i => V j.succ i, ?_⟩
    ext j i; cases j using Fin.cases <;> simp [packRow]
  obtain ⟨p,q,s,t⟩ := pack_in.mp b
  exact ⟨⟨c,v,M,N,(pack_out ..).symm.trans a,p,q,s,t⟩⟩


namespace Collar
variable [IsDomain R] (p : Collar E f r) (nz : f ≠ 0)
include nz

lemma ec : E * p.c = p.c := by
  apply cancel nz
  rw [← Matrix.smul_mul, ← p.outer, Matrix.add_mul, Matrix.mul_assoc, p.vc, Matrix.mul_assoc,
    p.nc, Matrix.mul_zero, add_zero, Matrix.mul_smul, Matrix.mul_one]

lemma em : E * p.M = p.M := by
  apply cancel nz
  rw [← Matrix.smul_mul, ← p.outer, Matrix.add_mul, Matrix.mul_assoc, p.vm, Matrix.mul_assoc,
    p.nm, Matrix.mul_zero, zero_add, Matrix.mul_smul, Matrix.mul_one]

lemma ve : p.v * E = p.v := by
  apply cancel nz
  rw [← Matrix.mul_smul, ← p.outer, Matrix.mul_add, ← Matrix.mul_assoc, p.vc,
    ← Matrix.mul_assoc, p.vm, Matrix.zero_mul, add_zero, Matrix.smul_mul, Matrix.one_mul]

lemma ne : p.N * E = p.N := by
  apply cancel nz
  rw [← Matrix.mul_smul, ← p.outer, Matrix.mul_add, ← Matrix.mul_assoc, p.nc,
    ← Matrix.mul_assoc, p.nm, Matrix.zero_mul, zero_add, Matrix.smul_mul, Matrix.one_mul]

lemma complement (ee : E * E = E) (d : Needle I R) (ed : E * d = d) (w : Wire I R)
    (wd : w * d = 1) {g : R} (vd : p.v * d = g • 1) :
    ∃ F : Matrix I I R, F * F = F ∧ Framed F (f*g) r ∧ (FreeMat F → FreeMat E) := by
  obtain ⟨w,we,wd⟩ : ∃ w : Wire I R, w * E = w ∧ w * d = 1 :=
    ⟨w*E, by rw [Matrix.mul_assoc, ee], by rw [Matrix.mul_assoc, ed, wd]⟩
  let F := E - d*w
  let G := g • E - d*p.v
  have fe : F*E = F := by unfold F; rw [Matrix.sub_mul, ee, Matrix.mul_assoc, we]
  have ge : G*E = G := by
    unfold G; rw [Matrix.sub_mul, Matrix.smul_mul, ee, Matrix.mul_assoc, p.ve nz]
  have fd : F*d = 0 := by
    rw [show F = E - d*w from rfl, Matrix.sub_mul, ed, Matrix.mul_assoc, wd, Matrix.mul_one, sub_self]
  have gd : G*d = 0 := by
    unfold G
    rw [Matrix.sub_mul, Matrix.smul_mul, ed, Matrix.mul_assoc, vd, Matrix.mul_smul,
      Matrix.mul_one, sub_self]
  have wf : w * F = 0 := by
    unfold F; rw [Matrix.mul_sub, we, ← Matrix.mul_assoc, wd, Matrix.one_mul, sub_self]
  have vg : p.v * G = 0 := by
    unfold G
    rw [Matrix.mul_sub, Matrix.mul_smul, p.ve nz, ← Matrix.mul_assoc, vd, Matrix.smul_mul,
      Matrix.one_mul, sub_self]
  have fg : F*G = g • F := by
    rw [show G = g • E - d*p.v from rfl, Matrix.mul_sub, Matrix.mul_smul, fe, ← Matrix.mul_assoc, fd,
      Matrix.zero_mul, sub_zero]
  have gf : G*F = G := by
    rw [show F = E - d*w from rfl, Matrix.mul_sub, ge, ← Matrix.mul_assoc, gd, Matrix.zero_mul,
      sub_zero]
  refine ⟨F, ?_, ⟨F*p.M, p.N*G, ?_, ?_⟩, ?_⟩
  · change F * (E - d*w) = F
    rw [Matrix.mul_sub, fe, ← Matrix.mul_assoc, fd, Matrix.zero_mul, sub_zero]
  · have t := (eq_sub_iff_add_eq'.mpr p.outer)
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc p.M, t, Matrix.sub_mul (f • E),
      Matrix.mul_assoc p.c, vg,
      Matrix.mul_zero, sub_zero, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, fe, fg,
      smul_smul]
  · have gm : G*p.M = g • p.M := by
      unfold G
      rw [Matrix.sub_mul, Matrix.smul_mul, p.em nz, Matrix.mul_assoc, p.vm, Matrix.mul_zero,
        sub_zero]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc G, gf, gm, Matrix.mul_smul, p.nm, smul_smul,
      mul_comm g f]
  · rintro ⟨s,U,V,a,b⟩
    obtain ⟨m,n⟩ := on_range one_ne_zero a b
    refine ⟨s+1, packCol d U, packRow w V, ?_, pack_in.mpr ⟨by simpa, b, ?_, ?_⟩⟩
    · rw [pack_out, a, one_smul, one_smul, add_comm]; exact sub_add_cancel ..
    · rw [← m, ← Matrix.mul_assoc, wf, Matrix.zero_mul]
    · rw [← n, Matrix.mul_assoc, fd, Matrix.mul_zero]

end Collar

lemma free_zero [IsDomain R] (nz : f ≠ 0) (fr : Framed E f 0) : FreeMat E := by
  obtain ⟨U,V,a,b⟩ := fr
  have h : U * V = 0 := by ext; simp [Matrix.mul_apply]
  refine ⟨0,U,V,?_, ?_⟩
  · rw [one_smul,h]; apply cancel nz; rw [smul_zero, ← a, h]
  · ext i; exact Fin.elim0 i

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Quilt

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Quilt

open Matrix

variable {R : Type} [CommRing R] {I J : Type} [Fintype I] [Fintype J]

private def fuzz (d : Needle I R) : Ideal R where
  carrier := {x | ∃ w : Wire I R, w * d = x • 1}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨u,p⟩ ⟨v,q⟩
    exact ⟨u+v, by rw [Matrix.add_mul,p,q,add_smul]⟩
  smul_mem' := by
    rintro x y ⟨u,p⟩
    exact ⟨x • u, by rw [Matrix.smul_mul,p,smul_smul,smul_eq_mul]⟩

private lemma fuzz_entry (d : Needle I R) (i : I) : d i 0 ∈ fuzz d := by
  classical
  refine ⟨Matrix.of (fun _ j => if i=j then 1 else 0), ?_⟩
  ext s t
  have : s = 0 := Subsingleton.elim ..; subst s
  have : t = 0 := Subsingleton.elim ..; subst t
  simp [Matrix.mul_apply]

variable {r : ℕ} {E : Matrix I I R} {f : R}

open Matrix

open Submodule.IsPrincipal in
private lemma emerging [IsDomain R] [IsPrincipalIdealRing R]
    (p : Collar E f (r+1)) (nz : f ≠ 0) :
    ∃ (y : Needle I R) (w : Wire I R), w * p.c = 0 ∧ w * (E * y) = 1 := by
  let q : Wire I R := Matrix.of fun _ j => p.N 0 j
  have qc : q * p.c = 0 := by
    ext i j
    exact congrArg (fun M => M 0 j) p.nc
  have qe : q * E = q := by
    ext i j
    exact congrArg (fun M => M 0 j) (p.ne nz)
  have qnz : q ≠ 0 := by
    have : (q*p.M) 0 0 = f := by
      change (p.N*p.M) 0 0 = _
      rw [p.nm]; simp
    intro h
    rw [h, Matrix.zero_mul] at this
    exact nz this.symm
  let g := generator (fuzz qᵀ)
  obtain ⟨v,hv⟩ := generator_mem (fuzz qᵀ)
  have qv : q * vᵀ = g • 1 := by
    simpa using congrArg transpose hv
  choose t ht using fun j => (mem_iff_eq_smul_generator _).mp (fuzz_entry qᵀ j)
  let w : Wire I R := Matrix.of fun _ j => t j
  have e : g • w = q := by
    ext i j
    exact (mul_comm ..).trans (ht j).symm
  have gn : g ≠ 0 := by
    intro h; rw [h, zero_smul] at e; exact qnz e.symm
  refine ⟨vᵀ, w, cancel gn ?_, cancel gn ?_⟩
  · rw [← Matrix.smul_mul,e,qc,smul_zero]
  · rw [← Matrix.smul_mul,e, ← Matrix.mul_assoc,qe,qv]

omit [Fintype I] in
private lemma mapId {S : Type} [CommRing S] (φ : R →+* S) (f : R) [DecidableEq I] :
    (f • (1 : Matrix I I R)).map φ = φ f • 1 := by
  ext i j; by_cases e : i = j <;> simp [e]

private def Collar.map {S : Type} [CommRing S] (φ : R →+* S)
    (p : Collar E f r) : Collar (E.map φ) (φ f) r where
  c := p.c.map φ
  v := p.v.map φ
  M := p.M.map φ
  N := p.N.map φ
  outer := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add, p.outer]
    · ext; simp
    · exact _root_.map_add φ
  vc := by rw [← Matrix.map_mul, p.vc, mapId]
  nm := by rw [← Matrix.map_mul, p.nm, mapId]
  vm := by rw [← Matrix.map_mul, p.vm]; ext; simp
  nc := by rw [← Matrix.map_mul, p.nc]; ext; simp

open Polynomial IsLocalRing
variable [IsLocalRing R]

private abbrev res (R : Type) [CommRing R] [IsLocalRing R] :
    R[X] →+* (ResidueField R)[X] := mapRingHom (residue R)

private lemma ker_res (m : Ideal R[X]) [m.IsMaximal] {g : R[X]} (gm : g.Monic) (h : g ∈ m) :
    RingHom.ker (res R) ≤ m := by
  let φ := (Ideal.Quotient.mk m).comp (C : R →+* R[X])
  have t : φ.IsIntegral := gm.quotient_isIntegral h
  have : (⊥ : Ideal (R[X] ⧸ m)).IsMaximal := by
    simpa using (Ideal.IsMaximal.map_of_surjective_of_ker_le (m := m)
      (Ideal.Quotient.mk_surjective (I := m)) (by simp))
  have hm := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal φ t ⊥
  unfold res
  rw [ker_mapRingHom, ker_residue, ← eq_maximalIdeal hm, Ideal.map_le_iff_le_comap]
  exact fun x hx => show C x ∈ m from Ideal.Quotient.eq_zero_iff_mem.mp hx

omit [Fintype I] [Fintype J] in
private lemma lift (x : Matrix I J (ResidueField R)[X]) :
    ∃ y : Matrix I J R[X], y.map (res R) = x := by
  choose y e using fun i j => map_surjective _ residue_surjective (x i j)
  exact ⟨Matrix.of y, Matrix.ext e⟩

private lemma box {S : Type} [CommRing S] (q : Matrix (Fin 1) (Fin 1) S) :
    q = q 0 0 • (1 : Matrix (Fin 1) (Fin 1) S) := by
  ext i j; have : i = 0 := Subsingleton.elim ..; subst i
  have : j = 0 := Subsingleton.elim ..; subst j; simp

private lemma retract (d : Needle I R[X]) {g : R[X]} (gm : g.Monic) (gd : g ∈ fuzz d)
    (w : Wire I (ResidueField R)[X]) (hw : w * d.map (res R) = 1) :
    ∃ v : Wire I R[X], v * d = 1 := by
  suffices h : 1 ∈ fuzz d by
    obtain ⟨v,hv⟩ := h
    exact ⟨v, by simpa using hv⟩
  rw [← Ideal.eq_top_iff_one]
  by_contra bad
  obtain ⟨m,hm,incl⟩ := Ideal.exists_le_maximal _ bad
  obtain ⟨u,rfl⟩ := lift w
  let s := (u*d) 0 0
  have t : res R s = 1 := by
    rw [← Matrix.map_mul] at hw
    simpa [s] using congrArg (fun M => M 0 0) hw
  have a : s ∈ m := incl ⟨u,box _⟩
  have b : 1 - s ∈ m := ker_res m gm (incl gd) (by rw [RingHom.mem_ker, map_sub, t, map_one, sub_self])
  exact hm.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using m.add_mem b a))

variable {E : Matrix I I R[X]} {f : R[X]} [IsDomain R]

private lemma reduce_rank (ee : E*E = E) (mon : f.Monic) (p : Collar E f (r+1)) :
    ∃ (F : Matrix I I R[X]) (g : R[X]), F*F = F ∧ g.Monic ∧ Framed F g (r+1) ∧
      (FreeMat F → FreeMat E) := by
  obtain ⟨y,w,wc,wy⟩ := emerging (p.map (res R)) (mon.map (residue R)).ne_zero
  change w * (p.c.map (res R)) = 0 at wc
  obtain ⟨u,rfl⟩ := lift y
  let b := (p.v * (E*u)) 0 0
  let t := (X^(b.natDegree+1) : R[X])
  let d := t • p.c + E*u
  have ed : E*d = d := by
    unfold d
    rw [Matrix.mul_add, Matrix.mul_smul, p.ec mon.ne_zero, ← Matrix.mul_assoc, ee]
  have vd : p.v*d = (t*f+b) • 1 := by
    unfold d
    rw [Matrix.mul_add, Matrix.mul_smul, p.vc, smul_smul, add_smul]
    exact congrArg _ (box _)
  have gm : (t*f+b).Monic := by
    refine ((monic_X_pow _).mul mon).add_of_left (degree_lt_degree ?_)
    rw [natDegree_mul (monic_X_pow _).ne_zero mon.ne_zero, natDegree_X_pow]; omega
  have dmap : d.map (res R) = (res R t) • p.c.map (res R) +
      E.map (res R) * u.map (res R) := by
    rw [← Matrix.map_mul]; ext; simp [d]
  obtain ⟨l,ld⟩ := retract d gm ⟨p.v,vd⟩ w (by
    rw [dmap, Matrix.mul_add, Matrix.mul_smul, wc, smul_zero, zero_add, wy])
  obtain ⟨F,ff,fr,h⟩ := p.complement mon.ne_zero ee d ed l ld vd
  exact ⟨F, _, ff, mon.mul gm, fr, h⟩

lemma horrocks [UniqueFactorizationMonoid R]
    (ee : E*E = E) (mon : f.Monic) (fr : Framed E f r) : FreeMat E := by
  induction r generalizing E f with
  | zero => exact free_zero mon.ne_zero fr
  | succ r ih =>
    cases r with
    | zero => exact free_one mon.ne_zero fr
    | succ r =>
      obtain ⟨p⟩ := fr.collar
      obtain ⟨_,_,ff,gm,ffr,h⟩ := reduce_rank ee mon p
      exact h (ih ff gm ffr)


omit [IsLocalRing R]

attribute [local instance] Polynomial.algebra in
lemma monic_trivial [UniqueFactorizationMonoid R] (base : QuiltRing R)
    (ee : E*E = E) (mon : f.Monic) (fr : Framed E f r) : FreeMat E := by
  refine patch base ee fun m hm => ?_
  let L := Localization.AtPrime m
  let φ := algebraMap R L
  have iφ : Function.Injective φ := IsLocalization.injective _ m.primeCompl_le_nonZeroDivisors
  have hf := horrocks (idempotent_map (mapRingHom φ) ee) (mon.map φ) (fr.map (mapRingHom φ))
  have := Polynomial.isLocalization m.primeCompl L
  obtain ⟨⟨_,s,hs,rfl⟩,n,h⟩ := spread (S := L[X]) (m.primeCompl.map C)
    (Polynomial.map_injective _ iφ) hf
  exact ⟨s,hs,n,h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Quilt
