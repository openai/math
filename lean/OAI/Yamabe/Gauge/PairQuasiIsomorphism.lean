module

public import OAI.Yamabe.Gauge.PairOrientation

open OAI

/-!
# Quasi-isomorphisms of Fredholm pairs

A quasi-isomorphism is a partial ladder of linear maps identifying the two
homologies (at free pairs). We define the determinant map `OperatorPair.quasiTransport` and
give a convenient criterion `OperatorPair.Augments` to compute it.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.Analysis.Fredholm

open _root_.ContinuousLinearMap
open Function

variable {X Y X' Y' : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y']

theorem isQuasiIso_iff_points {L : X →L[ℝ] Y} {L' : X' →L[ℝ] Y'}
    {p : X →L[ℝ] X'} {q : Y →L[ℝ] Y'} (h : ∀ x, L' (p x) = q (L x)) :
    L.IsQuasiIso L' p q ↔
      (∀ x, L x = 0 → p x = 0 → x = 0) ∧
      (∀ x', L' x' = 0 → ∃ x, L x = 0 ∧ p x = x') ∧
      (∀ y, (∃ x', L' x' = q y) → ∃ x, L x = y) ∧
      (∀ y', ∃ y x', L' x' = y' - q y) := by
  let K := L.kerMap L' p
  let C := L.cokMap L' q
  have kv (x) : (K x).val = p x := kerMap_apply h x
  have lc (y) : L.range.mkQ y = 0 ↔ ∃ x, L x = y :=
    Submodule.Quotient.mk_eq_zero L.range
  have rc (y) : C (L.range.mkQ y) = 0 ↔ ∃ x', L' x' = q y := by
    dsimp only [C]
    rw [cokMap_apply h]
    exact Submodule.Quotient.mk_eq_zero L'.range
  have sc (y) (y') : C (L.range.mkQ y) = L'.range.mkQ y' ↔ ∃ x', L' x' = y' - q y := by
    dsimp only [C]
    rw [cokMap_apply h, eq_comm, ← sub_eq_zero, ← map_sub]

    exact Submodule.Quotient.mk_eq_zero L'.range
  constructor
  · intro hq
    have hk : Bijective K := hq.ker_bijective
    have hc : Bijective C := hq.cok_bijective
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx hp
      have : (⟨x,hx⟩ : L.ker) = 0 := hk.1 (by
        rw [map_zero]
        exact Subtype.ext ((kv _).trans hp))
      exact congrArg Subtype.val this
    · intro x hx
      obtain ⟨y,hy⟩ := hk.2 ⟨x,hx⟩
      exact ⟨y,y.2,(kv _).symm.trans (congrArg Subtype.val hy)⟩
    · intro y hy
      apply (lc _).mp
      exact hc.1 (by rw [map_zero, rc]; exact hy)
    · intro y'
      obtain ⟨z,hz⟩ := hc.2 (L'.range.mkQ y')
      obtain ⟨y,rfl⟩ := L.range.mkQ_surjective z
      exact ⟨y,(sc _ _).mp hz⟩
  · rintro ⟨k,s,c,t⟩
    refine ⟨h, (show Bijective K from ⟨?_,?_⟩), (show Bijective C from ⟨?_,?_⟩)⟩
    · rw [injective_iff_map_eq_zero]
      exact fun x hx => Subtype.ext (k x x.2 ((kv _).symm.trans (congrArg Subtype.val hx)))
    · intro x'
      obtain ⟨x,hx,hpx⟩ := s _ x'.2
      exact ⟨⟨x,hx⟩,Subtype.ext ((kv _).trans hpx)⟩
    · rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨y,rfl⟩ := L.range.mkQ_surjective z
      exact (lc _).mpr (c y ((rc _).mp hz))
    · intro z'
      obtain ⟨y',rfl⟩ := L'.range.mkQ_surjective z'
      obtain ⟨y,hy⟩ := t y'
      exact ⟨_,(sc _ _).mpr hy⟩

end OAI.Analysis.Fredholm

namespace ContinuousLinearMap

export OAI.Analysis.Fredholm
  (isQuasiIso_iff_points)

end ContinuousLinearMap

namespace OAI.Yamabe.Gauge.OperatorPair

variable {G X Y G' X' Y' : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup G'] [NormedSpace ℝ G']
    [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y']

variable (P : OperatorPair G X Y) (Q : OperatorPair G' X' Y')
    (a : X →L[ℝ] X') (b : Y →L[ℝ] Y')

/-!
A weak notion of equivalence for linearized gauge problems. Acting on a
composable pair `G → X → Y`, we constrain only the arrows on `X,Y`. At
chain complexes, the conditions compare the two homology groups at these
positions.
-/

structure Intertwines : Prop where
  square : ∀ x, Q.D (a x) = b (P.D x)
  gauge : ∀ g, ∃ h, Q.L h = a (P.L g)

structure QuasiIso : Prop extends Intertwines P Q a b where
  kernel_injective : ∀ x, P.D x = 0 → (∃ h, Q.L h = a x) → ∃ g, P.L g = x
  kernel_surjective : ∀ x', Q.D x' = 0 → ∃ x, P.D x = 0 ∧ ∃ h, Q.L h = x' - a x
  cokernel_injective : ∀ y, (∃ x', Q.D x' = b y) → ∃ x, P.D x = y
  cokernel_surjective : ∀ y', ∃ y x', Q.D x' = y' - b y

section

variable (B : X →L[ℝ] G) (C : X' →L[ℝ] G')
  (s : X →L[ℝ] X') (t : Y × G →L[ℝ] Y' × G')

/-- A comparison between an unaugmented and an augmented square. -/
structure Augments : Prop extends Intertwines P Q a b where
  src : P.Free
  tgt : Q.Free
  left : P.IsLeftInverse B
  right : Q.IsLeftInverse C
  square_augment : ∀ x, Q.augment C (s x) = t (P.augment B x)
  ker : ∀ x, P.augment B x = 0 → ∃ h, Q.L h = a x - s x
  cok : ∀ y, ∃ x', Q.D x' = b y - (t (y,0)).1

/-- Project to slice. -/
def horizontalProjection : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - P.L.comp B

theorem horizontalProjection_apply (x : X) : P.horizontalProjection B x = x - P.L (B x) := rfl

/-- Block extension by zero. -/
def auxZero (G G' : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] (b : Y →L[ℝ] Y') :
    Y × G →L[ℝ] Y' × G' := (b.comp (.fst ℝ Y G)).prod 0

variable {P Q a b B C s t}

theorem Free.augment_horizontalProjection (h : P.Free) (hB : P.IsLeftInverse B) (x : X) :
    P.augment B (P.horizontalProjection B x) = (P.D x,0) := by
  rw [horizontalProjection_apply]
  exact Prod.ext (show P.D (_ - _) = _ by rw [map_sub, h.is_complex, sub_zero])
    (show B (_ - _) = _ by rw [map_sub, hB, sub_self])

theorem horizontalProjection_of_augment {x : X} (hx : P.augment B x = 0) :
    P.horizontalProjection B x = x := by
  have hb : B x = 0 := congrArg Prod.snd hx
  rw [horizontalProjection_apply, hb, map_zero, sub_zero]

theorem IsLeftInverse.horizontalProjection_kills (hB : P.IsLeftInverse B) (g : G) :
    P.horizontalProjection B (P.L g) = 0 := by
  rw [horizontalProjection_apply, hB, sub_self]

theorem Intertwines.augments_horizontalProjection
    (h : P.Intertwines Q a b) (hp : P.Free) (hq : Q.Free) (hB : P.IsLeftInverse B) (hC : Q.IsLeftInverse C) :
    P.Augments Q a b B C ((Q.horizontalProjection C).comp a) (auxZero G G' b) where
  toIntertwines := h
  src := hp
  tgt := hq
  left := hB
  right := hC
  square_augment x := by rw [ContinuousLinearMap.comp_apply, hq.augment_horizontalProjection hC, h.square]; rfl
  ker x _ := ⟨C (a x), by rw [ContinuousLinearMap.comp_apply, horizontalProjection_apply, sub_sub_cancel]⟩
  cok y := ⟨0, by change _ = b y - b y; rw [map_zero, sub_self]⟩

theorem IsLeftInverse.horizontalProjection_zero_iff (hB : P.IsLeftInverse B) (x : X) :
    P.horizontalProjection B x = 0 ↔ ∃ g, P.L g = x := by
  constructor
  · intro h
    rw [horizontalProjection_apply, sub_eq_zero] at h
    exact ⟨_, h.symm⟩
  · rintro ⟨g,rfl⟩
    exact hB.horizontalProjection_kills g

theorem Free.exists_augment_iff (hp : P.Free) (hB : P.IsLeftInverse B) (w : Y × G) :
    (∃ x, P.augment B x = w) ↔ ∃ x, P.D x = w.1 := by
  constructor
  · rintro ⟨x,rfl⟩; exact ⟨x,rfl⟩
  · rintro ⟨x,hx⟩
    refine ⟨P.horizontalProjection B x + P.L w.2, ?_⟩
    have : P.augment B (P.L w.2) = (0,w.2) := Prod.ext (hp.is_complex _) (hB _)
    rw [map_add, hp.augment_horizontalProjection hB, this, hx]
    exact Prod.ext (add_zero _) (zero_add _)

private theorem Free.horizontalProjection_kernel (hp : P.Free) (hB : P.IsLeftInverse B) {x}
    (hx : P.D x = 0) :
    P.augment B (P.horizontalProjection B x) = 0 := by rw [hp.augment_horizontalProjection hB, hx]; rfl

namespace Augments

variable (h : P.Augments Q a b B C s t)
include h

theorem horizontalProjection_val {x} (hx : P.D x = 0) :
    s (P.horizontalProjection B x) = Q.horizontalProjection C (a x) := by
  have hx' := h.src.horizontalProjection_kernel h.left hx
  obtain ⟨g,hg⟩ := h.ker _ hx'
  obtain ⟨k,hk⟩ := h.gauge (B x)
  have : Q.horizontalProjection C (a x - s (P.horizontalProjection B x)) = 0 := by
    apply (h.right.horizontalProjection_zero_iff _).mpr
    refine ⟨k + g, ?_⟩
    rw [map_add, hk, hg, horizontalProjection_apply, map_sub]
    abel
  have hs : Q.augment C (s (P.horizontalProjection B x)) = 0 := by rw [h.square_augment, hx', map_zero]
  rwa [map_sub, horizontalProjection_of_augment hs, sub_eq_zero, eq_comm] at this

theorem cok_val (w : Y × G) :
    ∃ x', Q.D x' = b w.1 - (t w).1 := by
  obtain ⟨x,hx⟩ := h.cok w.1
  have : Q.D (s (P.L w.2)) = (t (0,w.2)).1 := congrArg Prod.fst
    (show Q.augment C (s (P.L w.2)) = t (0,w.2) from
     (h.square_augment _).trans (congrArg t (Prod.ext (h.src.is_complex _) (h.left _))))
  refine ⟨x - s (P.L w.2), ?_⟩
  rw [map_sub, hx, this, sub_sub, ← Prod.fst_add, ← map_add]
  rw [show (w.1, (0:G)) + ((0:Y),w.2) = w from Prod.ext (add_zero _) (zero_add _)]

private theorem cok_iff (w : Y × G) :
    (∃ x', Q.augment C x' = t w) ↔ ∃ x', Q.D x' = b w.1 := by
  rw [h.tgt.exists_augment_iff h.right]
  obtain ⟨x,hx⟩ := h.cok_val w
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨x+y, by rw [map_add, hy, hx, sub_add_cancel]⟩
  · rintro ⟨y,hy⟩
    exact ⟨y-x, by rw [map_sub, hy, hx, sub_sub_cancel]⟩

private theorem cok_sub_iff (w : Y × G) (w' : Y' × G') :
    (∃ x', Q.augment C x' = w' - t w) ↔ ∃ x', Q.D x' = w'.1 - b w.1 := by
  rw [h.tgt.exists_augment_iff h.right, Prod.fst_sub]
  obtain ⟨x,hx⟩ := h.cok_val w
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y-x, by rw [map_sub, hy, hx]; abel⟩
  · rintro ⟨y,hy⟩
    exact ⟨y+x, by rw [map_add, hy, hx]; abel⟩

theorem quasi_iff : (P.augment B).IsQuasiIso (Q.augment C) s t ↔ P.QuasiIso Q a b := by
  rw [ContinuousLinearMap.isQuasiIso_iff_points h.square_augment]
  constructor
  · rintro ⟨hi,hs,hj,hv⟩
    refine ⟨h.toIntertwines, ?_, ?_, ?_, ?_⟩
    · intro x hx ha
      rw [← h.left.horizontalProjection_zero_iff]
      apply hi _ (h.src.horizontalProjection_kernel h.left hx)
      rwa [h.horizontalProjection_val hx, h.right.horizontalProjection_zero_iff]
    · intro x' hx'
      obtain ⟨x,hx,hs⟩ := hs _ (h.tgt.horizontalProjection_kernel h.right hx')
      have hd : P.D x = 0 := congrArg Prod.fst hx
      refine ⟨x,hd,(h.right.horizontalProjection_zero_iff _).mp ?_⟩
      rw [map_sub, ← h.horizontalProjection_val hd, horizontalProjection_of_augment hx, hs, sub_self]
    · intro y hy
      exact (h.src.exists_augment_iff h.left (y,0)).mp (hj _ ((h.cok_iff _).mpr hy))
    · intro y'
      obtain ⟨w,hw⟩ := hv (y',0)
      exact ⟨w.1,(h.cok_sub_iff _ _).mp hw⟩
  · intro hq
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx hs
      have hd : P.D x = 0 := congrArg Prod.fst hx
      have hv := h.horizontalProjection_val hd
      rw [horizontalProjection_of_augment hx, hs, eq_comm, h.right.horizontalProjection_zero_iff] at hv
      have hw := (h.left.horizontalProjection_zero_iff _).mpr (hq.kernel_injective _ hd hv)
      rwa [horizontalProjection_of_augment hx] at hw
    · intro x' hx'
      obtain ⟨x,hx,hw⟩ := hq.kernel_surjective x' (congrArg Prod.fst hx')
      refine ⟨P.horizontalProjection B x,h.src.horizontalProjection_kernel h.left hx,?_⟩
      have hv := (h.right.horizontalProjection_zero_iff _).mpr hw
      rw [map_sub, horizontalProjection_of_augment hx', sub_eq_zero] at hv
      exact (h.horizontalProjection_val hx).trans hv.symm
    · intro w hw
      exact (h.src.exists_augment_iff h.left _).mpr (hq.cokernel_injective _ ((h.cok_iff _).mp hw))
    · intro w'
      obtain ⟨y,hy⟩ := hq.cokernel_surjective w'.1
      exact ⟨(y,0),(h.cok_sub_iff _ _).mpr hy⟩

end Augments

end

open Yamabe.Fredholm

/-- Transfer gauge orientation along a quasi-isomorphism between free pairs. -/
@[irreducible]
def quasiTransport : P.Orientation →ₛ Q.Orientation :=
  (P.viaRow P.leftInverse).trans <|
    (DetOrientation.map _ _ ((Q.horizontalProjection Q.leftInverse).comp a) (auxZero G G' b)).trans (Q.viaRow Q.leftInverse).symm

/-! ## Algebra -/

variable {P Q a b}
variable {G'' X'' Y'' : Type*}
    [NormedAddCommGroup G''] [NormedSpace ℝ G'']
    [NormedAddCommGroup X''] [NormedSpace ℝ X'']
    [NormedAddCommGroup Y''] [NormedSpace ℝ Y'']
variable {R : OperatorPair G'' X'' Y''}
  {a' : X' →L[ℝ] X''} {b' : Y' →L[ℝ] Y''}

theorem Iso.quasi {x : X ≃L[ℝ] X'} {y : Y ≃L[ℝ] Y'} {g : G ≃L[ℝ] G'}
    (h : P.Iso Q x y g) : P.QuasiIso Q x y where
  square := h.eqn
  gauge u := ⟨_, h.gauge u⟩
  kernel_injective v _ := by
    rintro ⟨u,hu⟩
    obtain ⟨w,rfl⟩ := g.surjective u
    exact ⟨w, x.injective ((h.gauge w).symm.trans hu)⟩
  kernel_surjective v hv := by
    obtain ⟨u,rfl⟩ := x.surjective v
    exact ⟨u, y.injective (by rw [← h.eqn, hv, map_zero]), 0, by simp⟩
  cokernel_injective v := by
    rintro ⟨u,hu⟩
    obtain ⟨w,rfl⟩ := x.surjective u
    exact ⟨w, y.injective ((h.eqn w).symm.trans hu)⟩
  cokernel_surjective v := by
    obtain ⟨w,rfl⟩ := y.surjective v
    exact ⟨w, 0, by simp⟩

theorem quasi_refl (P : OperatorPair G X Y) :
    P.QuasiIso P (.id ..) (.id ..) :=
  Iso.quasi (x := .refl ..) (y := .refl ..) (g := .refl ..)
    ⟨fun _ => rfl, fun _ => rfl⟩

theorem Intertwines.trans (h : P.Intertwines Q a b) (k : Q.Intertwines R a' b') :
    P.Intertwines R (a'.comp a) (b'.comp b) where
  square x := (k.square _).trans (congrArg b' (h.square x))
  gauge g := by
    obtain ⟨u,hu⟩ := h.gauge g
    obtain ⟨v,hv⟩ := k.gauge u
    exact ⟨v, hv.trans (congrArg a' hu)⟩

theorem QuasiIso.trans (h : P.QuasiIso Q a b) (k : Q.QuasiIso R a' b') :
    P.QuasiIso R (a'.comp a) (b'.comp b) where
  toIntertwines := h.toIntertwines.trans k.toIntertwines
  kernel_injective x hx hw := h.kernel_injective x hx (k.kernel_injective _ (by rw [h.square, hx, map_zero]) hw)
  kernel_surjective x hx := by
    obtain ⟨u,hu,v,hv⟩ := k.kernel_surjective x hx
    obtain ⟨t,ht,w,hw⟩ := h.kernel_surjective u hu
    obtain ⟨z,hz⟩ := k.gauge w
    exact ⟨t, ht, v + z, by rw [map_add, hv, hz, hw, map_sub, sub_add_sub_cancel]; rfl⟩
  cokernel_injective y hy := h.cokernel_injective y (k.cokernel_injective _ hy)
  cokernel_surjective y := by
    obtain ⟨u,x,hx⟩ := k.cokernel_surjective y
    obtain ⟨t,z,hz⟩ := h.cokernel_surjective u
    exact ⟨t, x + a' z, by rw [map_add, hx, k.square, hz, map_sub, sub_add_sub_cancel]; rfl⟩

theorem QuasiIso.surjective_iff (h : P.QuasiIso Q a b) :
    Function.Surjective P.D ↔ Function.Surjective Q.D := by
  constructor
  · intro hp y'
    obtain ⟨y,x',hx'⟩ := h.cokernel_surjective y'
    obtain ⟨x,hx⟩ := hp y
    exact ⟨x' + a x, by rw [map_add,hx',h.square,hx,sub_add_cancel]⟩
  · exact fun hq y => h.cokernel_injective y (hq _)

variable {B : X →L[ℝ] G} {C : X' →L[ℝ] G'} {E : X'' →L[ℝ] G''}
  {s : X →L[ℝ] X'} {t : Y × G →L[ℝ] Y' × G'}
  {s' : X' →L[ℝ] X''} {t' : Y' × G' →L[ℝ] Y'' × G''}

theorem Augments.trans (h : P.Augments Q a b B C s t) (k : Q.Augments R a' b' C E s' t') :
    P.Augments R (a'.comp a) (b'.comp b) B E (s'.comp s) (t'.comp t) where
  toIntertwines := h.toIntertwines.trans k.toIntertwines
  src := h.src
  tgt := k.tgt
  left := h.left
  right := k.right
  square_augment x := (k.square_augment _).trans (congrArg t' (h.square_augment x))
  ker x hx := by
    obtain ⟨u,hu⟩ := h.ker x hx
    obtain ⟨v,hv⟩ := k.ker (s x) (by rw [h.square_augment, hx, map_zero])
    obtain ⟨w,hw⟩ := k.gauge u
    exact ⟨w+v, by rw [map_add,hw,hv,hu,map_sub,sub_add_sub_cancel]; rfl⟩
  cok y := by
    obtain ⟨x,hx⟩ := h.cok y
    obtain ⟨z,hz⟩ := k.cok_val (t (y,0))
    exact ⟨a' x + z, by rw [map_add,k.square,hx,hz,map_sub,sub_add_sub_cancel]; rfl⟩

end OAI.Yamabe.Gauge.OperatorPair
