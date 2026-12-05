module
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Analysis.Fredholm.CompactOperators
import OAI.Analysis.Fredholm.QuasiIsomorphism
public import OAI.Yamabe.Boundary.TraceDef
import OAI.Yamabe.Sobolev.Modes

namespace OAI

/-!
# Relative index lemma

Suppose `(D,J)` Fredholm, with `J` a boundary condition.
If `P` maps into the domain of `D`, with `DP` compact and `JP`
Fredholm, and if `C` is a replacement boundary condition with
`CP` Fredholm, then `(D,C)` is Fredholm too, with
```
index (D,C) = index (D,J) + index (CP) - index (JP).
```

Indeed, stabilize by the domain of `P`:
`M (x,i) = (Dx, Jx, Cx + CPi)`. This is triangular with diagonal
blocks `(D,J)`, `CP`. But after precomposing with the involution
`(x,i) ↦ (x + Pi, -i)`, it's a compact perturbation of
`(x,i) ↦ (Dx, Jx + JPi, Cx)`. Reordering outputs, this last one
is triangular with diagonal blocks `(D,C)`, `JP`. Use triangular
Fredholm indices to conclude.
-/

noncomputable section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

public section

namespace Yamabe.Boundary.Transmission

open Function ContinuousLinearMap

variable {E F G E' F' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {L : E →L[ℝ] F} {R : E' →L[ℝ] F'} {M : F →L[ℝ] G} {i j : ℤ}

@[expose] def HasIndex (L : E →L[ℝ] F) (i : ℤ) : Prop := L.IsFredholm ∧ L.index = i

namespace HasIndex

theorem of_bijective (h : Bijective L) : HasIndex L 0 :=
  ⟨isFredholm_of_bijective h, index_of_bijective h⟩

theorem of_quasi (h : HasIndex L i) {p q} (h' : L.IsQuasiIso R p q) : HasIndex R i :=
  ⟨h'.isFredholm_iff.mp h.1, h'.index_eq.symm.trans h.2⟩

theorem id (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasIndex (.id ℝ E) 0 := of_bijective bijective_id

theorem comp (hM : HasIndex M j) (hL : HasIndex L i) : HasIndex (M ∘L L) (j + i) :=
  ⟨hM.1.comp hL.1, by rw [hM.1.index_comp hL.1, hM.2, hL.2]⟩

theorem prodMap (hL : HasIndex L i) (hR : HasIndex R j) : HasIndex (L.prodMap R) (i+j) :=
  ⟨hL.1.prodMap hR.1, by rw [hL.1.index_prodMap hR.1, hL.2, hR.2]⟩

theorem comp_right_iff (hL : HasIndex L i) :
    HasIndex (M ∘L L) (j+i) ↔ HasIndex M j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp hL⟩
  have hM := hL.1.of_comp_right h.1
  exact ⟨hM, add_left_inj (G := ℤ) i |>.mp (by rw [← h.2, hM.index_comp hL.1, hL.2])⟩

theorem prodMap_right_iff (hR : HasIndex R j) :
    HasIndex (L.prodMap R) (i+j) ↔ HasIndex L i := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.prodMap hR⟩
  have hL := (isFredholm_prodMap_iff.mp h.1).1
  exact ⟨hL, (add_left_inj j).mp (by rw [← h.2, hL.index_prodMap hR.1, hR.2])⟩

/-- Compact perturbation. -/
theorem pert [CompleteSpace E] [CompleteSpace F]
    (h : HasIndex L i) {N : E →L[ℝ] F}
    (hk : IsCompactOperator (L - N : E →L[ℝ] F)) :
    HasIndex N i := by
  have hk' : IsCompactOperator (N - L : E →L[ℝ] F) := by
    rw [← neg_sub]; exact hk.neg
  exact ⟨h.1.of_compact_sub hk', (h.1.index_eq_of_compact_sub hk').trans h.2⟩

private def shear (B : E →L[ℝ] F') : E × F' →L[ℝ] E × F' :=
  (fst ..).prod (B.coprod (.id ℝ _))

private theorem shear_at (B : E →L[ℝ] F') : HasIndex (shear B) 0 := by
  apply of_bijective
  have hs (B : E →L[ℝ] F') : LeftInverse (shear (-B)) (shear B) := by
    intro x
    exact Prod.ext rfl (neg_add_cancel_left (B x.1) x.2)
  refine ⟨(hs B).injective, ?_⟩
  have h := hs (-B)
  rw [neg_neg] at h
  exact h.surjective

private def tri (L : E →L[ℝ] F) (B : E →L[ℝ] F') (R : E' →L[ℝ] F') :
    E × E' →L[ℝ] F × F' :=
  (L ∘L fst ..).prod (B.coprod R)

private theorem tri_apply (B : E →L[ℝ] F') (p : E × E') :
    tri L B R p = (L p.1, B p.1 + R p.2) := rfl

private theorem tri_iff (hR : HasIndex R j) (B : E →L[ℝ] F') :
    HasIndex (tri L B R) (i+j) ↔ HasIndex L i := by
  have ht : tri L B R =
      L.prodMap (.id ℝ F') ∘L
        (shear B ∘L (ContinuousLinearMap.id ℝ E).prodMap R) :=
    ContinuousLinearMap.ext fun _ => rfl
  rw [ht]
  have h := (((shear_at B).comp ((id _).prodMap hR)).comp_right_iff).trans
    ((id F').prodMap_right_iff (L := L) (i := i))
  rw [zero_add, zero_add, add_zero] at h
  exact h

private def invol (P : E' →L[ℝ] E) : E × E' →L[ℝ] E × E' :=
  ((ContinuousLinearMap.id ℝ _).coprod P).prod (-snd ..)

private theorem invol_apply (P : E' →L[ℝ] E) (p) :
    invol P p = (p.1 + P p.2, -p.2) := rfl

private theorem invol_at (P : E' →L[ℝ] E) : HasIndex (invol P) 0 := by
  apply of_bijective
  suffices Involutive (invol P) from this.bijective
  intro p
  rw [invol_apply, invol_apply]
  exact Prod.ext (by dsimp only; rw [map_neg, add_neg_cancel_right]) (neg_neg _)

private def reshuffle (E F G : Type*)
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] :
    (E × F) × G →L[ℝ] (E × G) × F :=
  ((fst .. ∘L fst ..).prod (snd ..)).prod (snd .. ∘L fst ..)

private theorem reshuffle_apply (p : (E × F) × G) :
    reshuffle _ _ _ p = ((p.1.1, p.2), p.1.2) := rfl

private theorem reshuffle_at : HasIndex (reshuffle E F G) 0 :=
  of_bijective <| bijective_iff_has_inverse.mpr ⟨reshuffle E G F, fun _ => rfl, fun _ => rfl⟩

variable {X I Y T Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup I] [NormedSpace ℝ I]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {D : X →L[ℝ] Y} {J : X →L[ℝ] T} {C : X →L[ℝ] Z} {P : I →L[ℝ] X}

-- Abstract row operation at the heart of the comparison.
private theorem relation :
    (reshuffle Y T Z ∘L
        (tri (D.prod J) C (C ∘L P) ∘L invol P)) -
      tri (D.prod C) J (J ∘L P) =
    inl .. ∘L inl .. ∘L (D ∘L P) ∘L snd .. := by
  apply ContinuousLinearMap.ext
  intro p
  simp only [sub_apply, ContinuousLinearMap.comp_apply, invol_apply, tri_apply,
    reshuffle_apply, ContinuousLinearMap.prod_apply, map_add, map_neg, add_neg_cancel_right,
    Prod.mk_add_mk, Prod.mk_sub_mk, sub_self, add_sub_cancel_left]
  rfl

/-- Relative index lemma, changing condition J to C along a suitable
Poisson operator P. -/
theorem relative [CompleteSpace X] [CompleteSpace I]
    [CompleteSpace Y] [CompleteSpace T] [CompleteSpace Z] {k b : ℤ}
    (hDJ : HasIndex (D.prod J) k)
    (hDP : IsCompactOperator (D ∘L P))
    (hJP : HasIndex (J ∘L P) j) (hCP : HasIndex (C ∘L P) b) :
    HasIndex (D.prod C) (k+b-j) := by
  apply (tri_iff hJP J).mp
  rw [sub_add_cancel]
  have h := reshuffle_at.comp (((tri_iff hCP C).mpr hDJ).comp (invol_at P))
  rw [add_zero, zero_add] at h
  apply h.pert
  rw [relation]
  exact ((hDP.comp_clm (snd ℝ X _)).clm_comp (inl ℝ _ Z)).clm_comp (inl ℝ _ T)

end HasIndex

end Yamabe.Boundary.Transmission

/-!
# Transmission of index across a cut

Compared with a closed-manifold operator D, the operator on a
cut manifold has bigger target and domain: one also allows
*jump jets* across the cut, to order one less than the bulk Sobolev
order. The jump of order i of Df only depends on jumps of f
through i + r where r is operator order. Its top dependence is
the principal normal coefficient.

Assuming this coefficient invertible, impose vanishing through
order r - 1 as boundary condition. This recovers the index of D:
on jump data, the operator is triangular with invertible diagonal,
so closed and cut problems are quasi-isomorphic.
-/

namespace Yamabe.Boundary.Transmission

open Function Sobolev ContinuousLinearMap

/-- Restriction and jump maps at Sobolev order m.
`X` is the closed-manifold data; `X'` the cut-manifold data. -/
structure Cut (m : ℕ) (E X X' : Type*)
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] where
  res : X →L[ℝ] X'
  jump : (i : ℕ) → X' →L[ℝ] Trace (m-i) E

variable {E F G X X' Y Y' Z Z' T : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Z'] [NormedSpace ℝ Z']
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  {m n p r s : ℕ}
  {A : Cut m E X X'} {B : Cut n F Y Y'} {C : Cut p G Z Z'}

namespace Cut

@[expose] def VanishingJumpsBelow (A : Cut m E X X') (k : ℕ) (x : X') : Prop :=
  ∀ i < k, A.jump i x = 0

theorem VanishingJumpsBelow.mono {k k' : ℕ} (h : k ≤ k') {x : X'} (hx : A.VanishingJumpsBelow k' x) :
    A.VanishingJumpsBelow k x := fun _ hi => hx _ (hi.trans_le h)

structure Exact (A : Cut m E X X') : Prop where
  inj : Injective A.res
  image (x : X') : (∃ x₀, A.res x₀ = x) ↔ A.VanishingJumpsBelow m x
  lift {i : ℕ} (hi : i < m) (z : Trace (m-i) E) :
    ∃ x, A.VanishingJumpsBelow i x ∧ A.jump i x = z

/-- The package of the first r jumps in some boundary data space. -/
structure DetectsLowerJumps (A : Cut m E X X') (r : ℕ) (J : X' →L[ℝ] T) : Prop where
  surj : Surjective J
  vanishes (x : X') : J x = 0 ↔ A.VanishingJumpsBelow r x

theorem Exact.low_one (hA : A.Exact) (hm : 0 < m) : A.DetectsLowerJumps 1 (A.jump 0) where
  surj z := by obtain ⟨x, _, hx⟩ := hA.lift hm z; exact ⟨x,hx⟩
  vanishes x := by simp [VanishingJumpsBelow]

theorem Exact.low_two (hA : A.Exact) (hm : 1 < m) :
    A.DetectsLowerJumps 2 ((A.jump 0).prod (A.jump 1)) where
  surj := by
    rintro ⟨z,w⟩
    obtain ⟨x, _, hx⟩ := hA.lift (show 0 < m by omega) z
    obtain ⟨y, hy, hy'⟩ := hA.lift hm (w - A.jump 1 x)
    exact ⟨y+x, Prod.ext
      (show A.jump 0 (y+x) = z by rw [map_add, hy 0 Nat.zero_lt_one, zero_add, hx])
      (show A.jump 1 (y+x) = w by rw [map_add, hy', sub_add_cancel])⟩
  vanishes x := by
    rw [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero]
    constructor
    · rintro ⟨h₀,h₁⟩ i hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> assumption
    · exact fun h => ⟨h _ (by decide), h _ (by decide)⟩

end Cut

/-- A differential operator compatible with restriction. `order`-r triangular
dependence on jumps, top term given by the principal normal coefficient a,
which in our applications is constant. -/
structure TriangularJumps (A : Cut m E X X') (B : Cut n F Y Y')
    (r : ℕ) (a : E →L[ℝ] F)
    (D : X →L[ℝ] Y) (D' : X' →L[ℝ] Y') : Prop where
  order : m = n + r
  comm (x : X) : D' (A.res x) = B.res (D x)
  top {i : ℕ} (hi : i < n) {x : X'} (hx : A.VanishingJumpsBelow (i+r) x) (k) :
    (B.jump i (D' x)).coef k = a ((A.jump (i+r) x).coef k)

namespace TriangularJumps

variable {a : E →L[ℝ] F} {D : X →L[ℝ] Y} {D' : X' →L[ℝ] Y'}
  (h : TriangularJumps A B r a D D')

include h

theorem below {i : ℕ} (hi : i ≤ n) {x : X'} (hx : A.VanishingJumpsBelow (i+r) x) :
    B.VanishingJumpsBelow i (D' x) := by
  intro j hj
  apply Modes.ext
  funext k
  rw [h.top (hj.trans_le hi) (hx.mono (Nat.add_le_add_right hj.le _)),
    hx (j+r) (Nat.add_lt_add_right hj r), Modes.coef_zero, Modes.coef_zero,
    Pi.zero_apply, Pi.zero_apply, map_zero]

theorem comp {b : F →L[ℝ] G} {M : Y →L[ℝ] Z} {M' : Y' →L[ℝ] Z'}
    (hM : TriangularJumps B C s b M M') :
    TriangularJumps A C (s+r) (b ∘L a) (M ∘L D) (M' ∘L D') where
  order := by have := h.order; have := hM.order; omega
  comm x := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h.comm, hM.comm]
  top {i} hi {x} hx k := by
    have hn : i+s < n := by have := hM.order; omega
    rw [← Nat.add_assoc] at hx
    rw [← Nat.add_assoc, ContinuousLinearMap.comp_apply,
      hM.top hi (h.below hn.le hx), h.top hn hx]
    rfl

/-- If the residual has no jumps, and field has no jumps through order r-1,
then field has no jumps. -/
private theorem recover (ha : Injective a)
    {x : X'} (hx : A.VanishingJumpsBelow r x) (hy : B.VanishingJumpsBelow n (D' x)) : A.VanishingJumpsBelow m x := by
  have step (i : ℕ) (hi : i ≤ n) : A.VanishingJumpsBelow (i+r) x := by
    induction i with
    | zero => simpa only [zero_add] using hx
    | succ i ih =>
      have hb := ih (Nat.le_of_succ_le hi)
      intro j hj
      rcases (show j < i+r ∨ j = i+r by omega) with hj'|rfl
      · exact hb j hj'
      apply Modes.ext
      funext k
      apply ha
      rw [← h.top (show i < n from hi) hb, hy i hi, Modes.coef_zero, Modes.coef_zero,
        Pi.zero_apply, Pi.zero_apply, map_zero]
  intro i hi
  exact step n le_rfl i (lt_of_lt_of_eq hi h.order)

private theorem lift (hA : A.Exact) (b : F →L[ℝ] E) (hb : RightInverse b a)
    {i : ℕ} (hi : i < n) (z : Trace (n-i) F) :
    ∃ x, A.VanishingJumpsBelow (i+r) x ∧ B.jump i (D' x) = z := by
  have pull (d : ℕ) (hd : d = n-i) :
      ∃ w : Trace d E, (∀ k, a (w.coef k) = z.coef k) := by
    subst d
    refine ⟨Modes.map b z, fun k => ?_⟩
    rw [Modes.coef_map]
    exact hb _
  have := h.order
  obtain ⟨w,hw⟩ := pull (m-(i+r)) (by omega)
  obtain ⟨x,hx,he⟩ := hA.lift (show i+r < m by omega) w
  refine ⟨x,hx,Modes.ext ?_⟩
  funext k
  rw [h.top hi hx, he, hw]

variable {J : X' →L[ℝ] T}

/-- Lift arbitrary jumps of the residual and low jumps of field. -/
private theorem correct (hA : A.Exact) (hJ : A.DetectsLowerJumps r J)
    (b : F →L[ℝ] E) (hb : RightInverse b a)
    (y : Y') (z : T) (i : ℕ) (hi : i ≤ n) :
    ∃ x, J x = z ∧ B.VanishingJumpsBelow i (y - D' x) := by
  induction i with
  | zero =>
    obtain ⟨x,hx⟩ := hJ.surj z
    exact ⟨x,hx,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ i ih =>
    obtain ⟨x,hx,he⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨v,hv,hve⟩ := h.lift hA b hb (show i < n from hi) (B.jump i (y - D' x))
    have h0 := (hJ.vanishes v).mpr (hv.mono (by omega))
    refine ⟨x+v, by rw [map_add, hx, h0, add_zero], ?_⟩
    intro j hj
    rw [map_add, ← sub_sub, map_sub]
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | hj'
    · rw [hve, sub_self]
    · rw [he j hj', h.below (Nat.le_of_succ_le hi) hv j hj', sub_zero]

theorem quasi (hA : A.Exact) (hB : B.Exact) (hJ : A.DetectsLowerJumps r J)
    (b : F →L[ℝ] E) (hl : LeftInverse b a) (hr : RightInverse b a) :
    D.IsQuasiIso (D'.prod J) A.res (B.res.prod 0) := by
  apply OAI.Analysis.Fredholm.IsQuasiIso.of_cone
  · intro x
    have hx := (hA.image _).mp ⟨x,rfl⟩
    have hm : r ≤ m := by have := h.order; omega
    exact Prod.ext (h.comm x) ((hJ.vanishes _).mpr (hx.mono hm))
  · exact fun x _ hx => hA.inj (hx.trans (map_zero A.res).symm)
  · intro x y he
    have h1 : D' x = B.res y := congrArg Prod.fst he
    have h2 : J x = 0 := congrArg Prod.snd he
    have hx := h.recover hl.injective ((hJ.vanishes x).mp h2)
      ((hB.image _).mp ⟨y,h1.symm⟩)
    obtain ⟨x₀, rfl⟩ := (hA.image _).mpr hx
    exact ⟨x₀,hB.inj ((h.comm _).symm.trans h1),rfl⟩
  · rintro ⟨y,z⟩
    obtain ⟨x,hx,he⟩ := h.correct hA hJ b hr y z n le_rfl
    obtain ⟨y₀,hy⟩ := (hB.image _).mpr he
    exact ⟨y₀,x,Prod.ext (eq_sub_iff_add_eq.mp hy) ((zero_add _).trans hx)⟩

end TriangularJumps

end Yamabe.Boundary.Transmission

/-!
# Changing boundary conditions via Poisson lifts

Package application of the relative index lemma to two sides of a cut.
-/

namespace Yamabe.Boundary.Transmission

open Function ContinuousLinearMap

variable {E E' F F' G Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem compact_prod {f : E →L[ℝ] F} {g : E →L[ℝ] G}
    (hf : IsCompactOperator f) (hg : IsCompactOperator g) :
    IsCompactOperator (f.prod g) := by
  have h : f.prod g = inl .. ∘L f + inr .. ∘L g :=
    ContinuousLinearMap.ext fun x =>
      Prod.ext (add_zero (f x)).symm (zero_add (g x)).symm
  rw [h]
  exact (hf.clm_comp (inl ℝ F G)).add (hg.clm_comp (inr ℝ F G))

private theorem compact_pair
    {d : E →L[ℝ] F} {d' : E' →L[ℝ] F'}
    {p : G →L[ℝ] E} {p' : G →L[ℝ] E'}
    (h : IsCompactOperator (d ∘L p)) (h' : IsCompactOperator (d' ∘L p')) :
    IsCompactOperator (d.prodMap d' ∘L p.prod p') :=
  compact_prod h h'

theorem compact_bdry
    {d f : E →L[ℝ] F} {d' f' : E' →L[ℝ] F'}
    (h : IsCompactOperator (d - f : E →L[ℝ] F))
    (h' : IsCompactOperator (d' - f' : E' →L[ℝ] F'))
    {C : E × E' →L[ℝ] Z} :
    IsCompactOperator
      ((d.prodMap d').prod C - (f.prodMap f').prod C : E × E' →L[ℝ] (F × F') × Z) := by
  have e : (d.prodMap d').prod C - (f.prodMap f').prod C =
      (((d-f) ∘L fst ..).prod ((d'-f') ∘L snd ..)).prod 0 :=
    ContinuousLinearMap.ext fun x => Prod.ext rfl (sub_self (C x))
  rw [e]
  apply compact_prod
  · exact compact_prod (h.comp_clm _) (h'.comp_clm _)
  · exact isCompactOperator_zero

theorem compact_comp_sub
    {d f : E →L[ℝ] F} {d' f' : F →L[ℝ] G}
    (h : IsCompactOperator (d - f : E →L[ℝ] F))
    (h' : IsCompactOperator (d' - f' : F →L[ℝ] G)) :
    IsCompactOperator ((d' ∘L d) - (f' ∘L f) : E →L[ℝ] G) := by
  rw [← sub_add_sub_cancel (d' ∘L d) (d' ∘L f) (f' ∘L f), ← comp_sub, ← sub_comp]
  exact (h.clm_comp d').add (h'.comp_clm f)

@[expose] def jump (t : E →L[ℝ] G) (t' : E' →L[ℝ] G) :=
  (t ∘L fst ..) - (t' ∘L snd ..)

/-- The Laplacian traces to full jumps transformation:
`(x,y) ↦ (x−y, Lx+Ly)` with L invertible, here the positive
elliptic order-one torus multiplier Λ. -/
private theorem wave {L : G ≃L[ℝ] Z} {M : G × G → G × Z}
    (h : ∀ x y, M (x,y) = (x-y, L x + L y)) : Bijective M := by
  constructor
  · rintro ⟨x,y⟩ ⟨x',y'⟩ he
    rw [h,h,← map_add,← map_add,Prod.mk.injEq,L.injective.eq_iff] at he
    have hx : x = x' := by
      have ht : (2:ℝ) • x = (2:ℝ) • x' := calc
        _ = (x-y) + (x+y) := by rw [two_smul ℝ]; abel
        _ = _ := by rw [he.1, he.2, two_smul ℝ]; abel
      exact smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0) ht
    subst x'
    exact Prod.ext rfl (add_left_cancel he.2)
  · rintro ⟨d,z⟩
    obtain ⟨s,rfl⟩ := L.surjective z
    let x := (2:ℝ)⁻¹ • (d+s)
    have hx : x + x = d+s := by
      rw [← two_smul ℝ]
      exact smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0) _
    refine ⟨(x,x-d), ?_⟩
    rw [h, sub_sub_cancel, ← map_add, ← add_sub_assoc, hx, add_sub_cancel_left]

variable [CompleteSpace E] [CompleteSpace E'] [CompleteSpace F] [CompleteSpace F']
    [CompleteSpace G] [CompleteSpace Z]
    {d : E →L[ℝ] F} {d' : E' →L[ℝ] F'}
    {t : E →L[ℝ] G} {t' : E' →L[ℝ] G} {k : ℤ}

theorem HasIndex.transmission
    (h : HasIndex ((d.prodMap d').prod (jump t t')) k)
    {B : G × G →L[ℝ] Z}
    {I : Type*} [NormedAddCommGroup I] [NormedSpace ℝ I] [CompleteSpace I]
    {a a' : I →L[ℝ] G} {p : I →L[ℝ] E} {p' : I →L[ℝ] E'}
    (hd : IsCompactOperator (d ∘L p)) (hd' : IsCompactOperator (d' ∘L p'))
    (ht : ∀ i, t (p i) = a i) (ht' : ∀ i, t' (p' i) = a' i)
    {j b : ℤ} (hj : HasIndex (a - a') j) (hb : HasIndex (B ∘L a.prod a') b) :
    HasIndex ((d.prodMap d').prod (B ∘L t.prodMap t')) (k+b-j) := by
  apply h.relative (compact_pair hd hd')
  · have e : jump t t' ∘L p.prod p' = a - a' :=
      ContinuousLinearMap.ext fun i => congrArg₂ (· - ·) (ht i) (ht' i)
    exact e.symm ▸ hj
  · have e : (B ∘L t.prodMap t') ∘L p.prod p' = B ∘L a.prod a' :=
      ContinuousLinearMap.ext fun i => congrArg B (Prod.ext (ht i) (ht' i))
    exact e.symm ▸ hb

theorem HasIndex.dirichlet
    {n : E →L[ℝ] Z} {n' : E' →L[ℝ] Z}
    (h : HasIndex ((d.prodMap d').prod ((jump t t').prod (jump n n'))) k)
    {p : G →L[ℝ] E} {p' : G →L[ℝ] E'} (L : G ≃L[ℝ] Z)
    (hd : IsCompactOperator (d ∘L p)) (hd' : IsCompactOperator (d' ∘L p'))
    (ht : ∀ x, t (p x) = x) (ht' : ∀ x, t' (p' x) = x)
    (hn : ∀ x, n (p x) = L x) (hn' : ∀ x, n' (p' x) = -L x) :
    HasIndex ((d.prodMap d').prod (t.prodMap t')) k := by
  rw [show k = k+0-0 by simp]
  apply h.relative (P := p.prodMap p')
  · exact compact_pair (d := d) (d' := d')
      (p := p ∘L fst ℝ G G) (p' := p' ∘L snd ℝ G G)
      (hd.comp_clm (fst ℝ G G)) (hd'.comp_clm (snd ℝ G G))
  · apply HasIndex.of_bijective
    apply wave (L := L)
    intro x y
    change (t (p x) - t' (p' y), n (p x) - n' (p' y)) = _
    rw [ht, ht', hn, hn', sub_neg_eq_add]
  · have e : t.prodMap t' ∘L p.prodMap p' = .id ℝ _ :=
      ContinuousLinearMap.ext fun x => Prod.ext (ht x.1) (ht' x.2)
    rw [e]
    exact HasIndex.id _

end Yamabe.Boundary.Transmission

end

end

end OAI
