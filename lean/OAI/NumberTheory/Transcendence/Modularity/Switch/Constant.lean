module

public import OAI.NumberTheory.Transcendence.Modularity.Switch.Kubert
public import OAI.NumberTheory.Transcendence.Modularity.Switch.Specialize
public import OAI.NumberTheory.Transcendence.Modularity.EC.Tate

/-!
# Constant Galois module in variation

Lift every initial nonzero p-point to a section staying nonzero.
There are at most p² torsion sections by the bound on the generic fiber.
Thus all evaluation maps are bijective.

We deduce variation including specialization to sign conditions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Switch

namespace Trajectory

open Polynomial (C X eval evalRingHom mapRingHom)
open scoped Polynomial

variable {K : Type} [Field K] [CharZero K]

private theorem divides {R : Type} [CommRing R] (f : K →+* R)
    (x : R) (n : ℕ) (hn : n ≠ 0) :
    ∃ y : R, x = (n : R)*y :=
  ⟨x*f ((n : K)⁻¹), by
    rw [mul_left_comm, ← map_natCast f, ← map_mul, mul_inv_cancel₀
      (by exact_mod_cast hn), map_one,mul_one]⟩

private theorem section_of {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (f : K →+* R) {E : EC R} {a b r s : R} {k : Kind} (h : Short E a b)
    (hc : k.C r s = 144*a) (hd : k.D r s = -1728*b) :
    ∃ P : E.Pt, k.p • P = 0 ∧ P.IsAff ∧ k.X r s = 12*P.x ∧ k.Y r s = 2*P.y := by
  obtain ⟨x,hx⟩ := divides f (k.X r s) 12 (by decide)
  obtain ⟨y,hy⟩ := divides f (k.Y r s) 2 (by decide)
  norm_num at hx hy
  have eq := k.equation r s
  rw [hx,hy,hc,hd] at eq
  obtain ⟨P,hP,rfl,rfl⟩ := h.point (x := x) (y := y) (by
    apply mul_left_cancel₀ (by norm_num : (1728:R) ≠ 0)
    linear_combination eq)
  refine ⟨P,?_,hP,hx,hy⟩
  let i := algebraMap R (FractionRing R)
  apply EC.Pt.map_injective (f := i) (IsFractionRing.injective ..)
  change (k.p • P).map i = (0 : E.Pt).map i
  rw [EC.Pt.map_nsmul,EC.Pt.map_zero]
  refine Captures.tors (h.map i) (hP.map i) (r := i r) (s := i s) ⟨?_,?_,?_,?_⟩
  · rw [← k.map_C,hc,map_mul,map_ofNat]
  · rw [← k.map_D,hd,map_mul,map_neg,map_ofNat]
  · rw [← k.map_X,hx,map_mul,map_ofNat,hP.x_map]
  · rw [← k.map_Y,hy,map_mul,map_ofNat,hP.y_map]

/-- Lift a nonzero point at t=0 to an affine section of the family. -/
theorem lift_initial {R : Type} [CommRing R] [IsDomain R] [CharZero R] [IsAlgClosed K]
    {a b : R} {E : EC R} (h : Short E a b)
    (i : K[X] →+* R) (π : R →+* K) (hπ : ∀ z, π (i z) = z.eval 0)
    {k : Kind} {c d : K} {T : Trajectory K} (hT : T.Sol k c d)
    (hc : i T.c = 144*a) (hd : i T.d = -1728*b)
    {P : (E.map π).Pt} (hp : P.IsAff) (ht : k.p • P = 0) :
    ∃ Q : E.Pt, k.p • Q = 0 ∧ Q.IsAff ∧ Q.map π = P := by
  obtain ⟨r,s,g⟩ := (h.map π).chart k hp ht
  have e : k.C r s = c := by rw [g.c, ← hT.c₀, ← hπ, hc,map_mul,map_ofNat]
  have e' : k.D r s = d := by rw [g.d, ← hT.d₀, ← hπ, hd,map_mul,map_neg,map_ofNat]
  obtain ⟨u,v,rfl,rfl,cu,du⟩ := hT.param_lift e e'
  obtain ⟨Q,ht',hQ,hx,hy⟩ := section_of (i.comp C) h (k := k) (r := i u) (s := i v)
    (by rw [← k.map_C, cu,hc]) (by rw [← k.map_D, du,hd])
  refine ⟨Q,ht',hQ,(hQ.map π).ext hp ?_ ?_⟩
  · apply mul_left_cancel₀ (by norm_num : (12:K) ≠ 0)
    rw [hQ.x_map, ← g.x, ← hπ, ← hπ, ← k.map_X, hx,map_mul,map_ofNat]
  · apply mul_left_cancel₀ (by norm_num : (2:K) ≠ 0)
    rw [hQ.y_map, ← g.y, ← hπ, ← hπ, ← k.map_Y, hy,map_mul,map_ofNat]

/-- Go-between for a pair of fibers with matching torsion. -/
structure Span (p : ℕ) (E F : EC K) where
  R : Type
  [ring : CommRing R]
  [domain : IsDomain R]
  π : R →+* K
  φ : R →+* K
  G : EC R
  left : G.map π = E
  right : G.map φ = F
  aff_lift : ∀ P : (G.map π).Pt, P.IsAff → p • P = 0 →
    ∃ Q : G.Pt, p • Q = 0 ∧ Q.IsAff ∧ Q.map π = P
  act : ∀ σ : K →+* K, ∃ τ : R →+* R,
    G.map τ = G ∧ π.comp τ = σ.comp π ∧ φ.comp τ = σ.comp φ

attribute [instance] Span.ring Span.domain

private theorem dis_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a b : R) :
    f (dis a b) = dis (f a) (f b) := by simp [dis,map_ofNat]

private theorem span_aux [IsAlgClosed K] {k : Kind} {c d : K}
    {T : Trajectory K} (h : T.Sol k c d)
    (A B : K[X]) (hc : T.c = 144*A) (hd : T.d = -1728*B)
    (fix : ∀ σ : K →+* K, A.map σ = A ∧ B.map σ = B)
    (t : ℚ) {E F : EC K}
    (he : Short E (A.eval 0) (B.eval 0))
    (hf : Short F (A.eval t) (B.eval t)) :
    Nonempty (Span k.p E F) := by
  let d := dis A B
  let R := Localization.Away d
  let i := algebraMap K[X] R
  have u : IsUnit (i d) := IsLocalization.Away.algebraMap_isUnit d
  obtain ⟨G,hg⟩ := realize ((dis_map i A B) ▸ u : IsUnit (dis (i A) (i B)))
  have lift (x : K) (H : EC K) (hh : Short H (A.eval x) (B.eval x)) :
      ∃ f : R →+* K, G.map f = H ∧ ∀ z, f (i z) = z.eval x := by
    have hx : IsUnit (evalRingHom x d) := by rw [dis_map]; exact hh.unit
    let f : R →+* K := IsLocalization.Away.lift d hx
    have eq (z) : f (i z) = z.eval x := IsLocalization.Away.lift_eq d hx z
    exact ⟨f,(hg.map f).unique (by rw [eq,eq]; exact hh),eq⟩
  obtain ⟨π,hπ,eπ⟩ := lift _ _ he
  obtain ⟨φ,hφ,eφ⟩ := lift _ _ hf
  have nz : d ≠ 0 := by
    intro hz
    simpa [hz] using u.map π
  have : IsDomain R := IsLocalization.isDomain_localization
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero nz))
  have : CharZero R := π.charZero
  have ha : i T.c = 144*i A := by rw [hc,map_mul,map_ofNat]
  have hb : i T.d = -1728*i B := by rw [hd,map_mul,map_neg,map_ofNat]
  refine ⟨R,π,φ,G,hπ,hφ, fun _ => lift_initial hg i π eπ h ha hb, ?_⟩
  intro σ
  have uσ : IsUnit ((i.comp (mapRingHom σ)) d) := by
    rw [RingHom.comp_apply, dis_map]
    change IsUnit (i (dis (A.map σ) (B.map σ)))
    rw [(fix σ).1,(fix σ).2]; exact u
  let τ : R →+* R := IsLocalization.Away.lift d uσ
  have eτ (z) : τ (i z) = i (z.map σ) := IsLocalization.Away.lift_eq d uσ z
  have tr (f : R →+* K) (x : K) (hx : σ x = x) (e : ∀ z, f (i z) = z.eval x) :
      f.comp τ = σ.comp f := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext
    intro z
    change f (τ (i z)) = σ (f (i z))
    rw [eτ,e,e, ← Polynomial.eval_map_apply,hx]
  refine ⟨τ,(hg.map τ).unique ?_,tr π 0 (map_zero σ) eπ,tr φ t (map_ratCast σ _) eφ⟩
  rw [eτ,eτ,(fix σ).1,(fix σ).2]
  exact hg

theorem Sol.span [IsAlgClosed K]
    {k : Kind} {T : Trajectory ℚ} {c d : ℚ} (h : T.Sol k c d)
    {t : ℚ} {E F : EC ℚ}
    (he : Short E (T.A 0) (T.B 0))
    (hf : Short F (T.A t) (T.B t)) :
    Nonempty (Span k.p (E.map (algebraMap ℚ K)) (F.map (algebraMap ℚ K))) := by
  let A := C (1/144) * T.c
  let B := C (-(1/1728)) * T.d
  have ea : T.c = 144*A := by
    rw [show (144 : ℚ[X]) = C 144 by rw [map_ofNat]]
    unfold A
    rw [← mul_assoc, ← map_mul]; norm_num
  have eb : T.d = -1728*B := by
    rw [show (-1728 : ℚ[X]) = C (-1728) by rw [map_neg,map_ofNat]]
    unfold B
    rw [← mul_assoc, ← map_mul]; norm_num
  let i := algebraMap ℚ K
  have hs (x : ℚ) (G : EC ℚ) (hg : Short G (T.A x) (T.B x)) :
      Short (G.map i) ((A.map i).eval x) ((B.map i).eval x) := by
    have e : (x : K) = i x := (eq_ratCast i x).symm
    rw [e,Polynomial.eval_map_apply,Polynomial.eval_map_apply,
      show A.eval x = T.A x by simp [A,Trajectory.A]; ring,
      show B.eval x = T.B x by simp [B,Trajectory.B]; ring]
    exact hg.map i
  refine span_aux (h.map i) (A.map i) (B.map i) ?_ ?_ ?_ t
    (by simpa only [Rat.cast_zero] using hs 0 E he) (hs t F hf)
  · rw [map_c,ea,Polynomial.map_mul,Polynomial.map_ofNat]
  · rw [map_d,eb,Polynomial.map_mul,Polynomial.map_neg,Polynomial.map_ofNat]
  · intro σ
    rw [Polynomial.map_map,Polynomial.map_map,show σ.comp i = i from Subsingleton.elim ..]
    exact ⟨rfl,rfl⟩

end Trajectory

open Trajectory Function
open TateModule (torMap)

/-- The cardinality input. -/
def CardTors (p : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (E : EC K),
    Nat.card (E.torsion p) = p^2

/-- Congruence equivariant for endomorphisms of the coefficient field. -/
def Congruent (n : ℕ) {K : Type} [Field K] (E F : EC K) : Prop :=
  ∃ e : E.torsion n ≃ₗ[ZMod n] F.torsion n,
    ∀ (σ : K →+* K) (h : E.map σ = E) (g : F.map σ = F) (x : E.torsion n),
      e (torMap n (E.mapToPt σ h) x) = torMap n (F.mapToPt σ g) (e x)

variable {p : ℕ}

theorem CardTors.finite (cc : CardTors p) (hp : 0 < p)
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (E : EC K) :
    Finite (E.torsion p) :=
  (Nat.card_pos_iff.mp (by rw [cc]; exact pow_pos hp _)).2

theorem CardTors.bound (cc : CardTors p) (hp : 0 < p)
    (R : Type) [CommRing R] [IsDomain R] [CharZero R] (G : EC R) :
    Finite (G.torsion p) ∧ Nat.card (G.torsion p) ≤ p^2 := by
  let i := (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))).comp
    (algebraMap R (FractionRing R))
  have hi : Injective i := (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))).injective.comp
     (IsFractionRing.injective ..)
  have := cc.finite hp _ (G.map i)
  have hm : Injective (torMap p (G.mapPt i)) := by
    intro x y e
    exact Subtype.ext (EC.Pt.map_injective hi (congrArg Subtype.val e))
  exact ⟨Finite.of_injective _ hm,
    (Nat.card_le_card_of_injective _ hm).trans_eq (cc _ (G.map i))⟩

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

theorem Trajectory.Span.congruent (cc : CardTors p) (hp : 0 < p)
    {E F : EC K} (s : Span p E F) : Congruent p E F := by
  obtain ⟨R,π,φ,G,rfl,rfl,lift,act⟩ := s
  have : CharZero R := π.charZero
  let m (f : R →+* K) := torMap p (G.mapPt f)
  have l (x : (G.map π).torsion p) (hn : x ≠ 0) :
      ∃ y, m π y = x ∧ y.1.IsAff := by
    obtain ⟨Q,hQ,ha,e⟩ := lift x.1 (EC.Pt.isAff_iff.mpr fun e => hn (Subtype.ext e)) x.2
    exact ⟨⟨Q,hQ⟩,Subtype.ext e,ha⟩
  have surj : Surjective (m π) := by
    intro x
    by_cases hn : x = 0
    · exact ⟨0,(map_zero _).trans hn.symm⟩
    obtain ⟨y,e,-⟩ := l x hn
    exact ⟨y,e⟩
  obtain ⟨fin,bnd⟩ := cc.bound hp R G
  have card : Nat.card (G.torsion p) = p^2 :=
    bnd.antisymm ((cc _ (G.map π)).symm.trans_le (Nat.card_le_card_of_surjective _ surj))
  have left : Bijective (m π) :=
    (Nat.bijective_iff_surjective_and_card _).mpr ⟨surj,card.trans (cc ..).symm⟩
  have all_bij (f : R →+* K) : Bijective (m f) := by
    have := cc.finite hp _ (G.map f)
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_,card.trans (cc ..).symm⟩
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    apply left.injective
    rw [map_zero]
    by_contra hn
    obtain ⟨z,hz,hza⟩ := l _ hn
    obtain rfl := left.injective hz
    exact (hza.map f).ne_zero (congrArg Subtype.val hy)
  let e (f : R →+* K) := LinearEquiv.ofBijective (m f) (all_bij f)
  refine ⟨(e π).symm.trans (e φ),fun σ h g x => ?_⟩
  obtain ⟨τ,ht,tπ,tφ⟩ := act σ
  obtain ⟨y,rfl⟩ := (e π).surjective x
  have comm (f : R →+* K) (t : f.comp τ = σ.comp f)
      (u : (G.map f).map σ = G.map f) :
      torMap p ((G.map f).mapToPt σ u) (e f y) =
        e f (torMap p (G.mapToPt τ ht) y) := by
    apply Subtype.ext
    apply EC.Pt.val_injective
    change (y.1.val.map f).map σ = (y.1.val.map τ).map f
    simp only [AlgebraicGeometry.Scheme.pt.map_map,t]
  rw [comm π tπ]
  simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,comm φ tφ]

theorem Kind.prime (k : Kind) : k.p.Prime := by cases k <;> decide

theorem Short.family {L : Type} [Field L] [CharZero L]
    {E : EC L} {a b : L} (h : Short E a b)
    (k : Kind) (cc : CardTors k.p) :
    ∃ T : Trajectory L, T.Sol k (144*a) (-1728*b) := by
  let i := algebraMap L (AlgebraicClosure L)
  let H := E.map i
  have := cc.finite k.prime.pos _ H
  have : Nontrivial (H.torsion k.p) :=
    Finite.one_lt_card_iff_nontrivial.mp
      (by rw [cc]; exact one_lt_pow₀ k.prime.one_lt (by decide))
  obtain ⟨x,hx⟩ := exists_ne (0 : H.torsion k.p)
  obtain ⟨r,s,g⟩ := (h.map i).chart k (P := x.1)
    (EC.Pt.isAff_iff.mpr fun e => hx (Subtype.ext e)) x.2
  obtain ⟨u,v,c,d⟩ := k.cover r s
  have e : k.c₄ u v = i (144*a) := by rw [c,g.c,map_mul,map_ofNat]
  have e' : k.c₆ u v = i (-1728*b) := by rw [d,g.d,map_mul,map_neg,map_ofNat]
  have ne : i (144*a)^3 - i (-1728*b)^2 ≠ 0 := by
    rw [←map_pow, ←map_pow, ← map_sub,map_ne_zero]
    rw [show (144*a)^3 - (-1728*b)^2 = 144^3 * (a^3 - b^2) by ring]
    exact mul_ne_zero (by norm_num) h.ne
  obtain ⟨_,g',-⟩ := Trajectory.straight ne e e'
  have : IsGalois L (AlgebraicClosure L) := ⟨⟩
  exact Trajectory.descend g'

open Filter Topology

theorem Short.variation {E : EC ℚ} {a b : ℚ} (h : Short E a b)
    (k : Kind) (cc : CardTors k.p) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ l : Filter (ℚ × ℚ), l.NeBot ∧
      (∀ (q : ℕ) [Fact q.Prime],
        Tendsto (fun x => ((x.1 : ℚ_[q]), (x.2 : ℚ_[q]))) l (𝓝 (a, b))) ∧
      (∀ᶠ x in l, Firm x.1 x.2 ∧ ∃ F : EC ℚ, Short F x.1 x.2 ∧
        Congruent k.p (E.map (algebraMap ℚ K)) (F.map (algebraMap ℚ K))) := by
  obtain ⟨T,g⟩ := h.family k cc
  obtain ⟨l,hl,ht,good⟩ := g.good
  have A : T.A 0 = a := by rw [Trajectory.A,g.c₀]; ring
  have B : T.B 0 = b := by rw [Trajectory.B,g.d₀]; ring
  refine ⟨l.map (fun x => (T.A x,T.B x)),inferInstance,?_,?_⟩
  · intro q _
    rw [tendsto_map'_iff, ← A, ← B]
    have t (p : Polynomial ℚ) :
        Tendsto (fun x => ((p.eval x : ℚ) : ℚ_[q])) l (𝓝 ((p.eval 0 : ℚ) : ℚ_[q])) := by
      let i := algebraMap ℚ ℚ_[q]
      change Tendsto (fun x => i (p.eval x)) _ (𝓝 (i (p.eval 0)))
      simp_rw [← Polynomial.eval_map_apply, map_zero]
      exact (p.map i).continuousAt.tendsto.comp (ht q)
    simp only [Function.comp_def, Trajectory.A, Trajectory.B]
    push_cast
    exact ((t T.c).div_const _).prodMk_nhds ((t T.d).neg.div_const _)
  rw [eventually_map]
  filter_upwards [good] with x hx
  obtain ⟨F,hf⟩ := realize (isUnit_iff_ne_zero.mpr hx.negative.ne)
  refine ⟨hx,F,hf,?_⟩
  obtain ⟨s⟩ := g.span (K := K) (E := E) (by rwa [A,B]) hf
  exact s.congruent cc k.prime.pos

end OAI.NumberTheory.Transcendence.Modularity.Switch
