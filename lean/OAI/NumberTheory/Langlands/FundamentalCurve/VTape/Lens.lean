module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Deletion

/-! Local interchange. A lens is the conjunction of a section from
one vertex, a spectator cut and an edge kernel. Taking a further
section interchanges vertices upon reversing that edge. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R]

open Ctx
variable {x y z : Ctx R.Bundle}
variable (t : VTape R G)

abbrev cyl (e : x.Emb y) : x.space.Cut → y.space.Cut :=
  e.insertA (fun B => B)

abbrev tailEmb (x y z : Ctx R.Bundle) : (y.pair z).Emb ((x.pair y).pair z) :=
  (Emb.inr x y).pair (.refl z)

abbrev crossEmb (x y z : Ctx R.Bundle) : (x.pair z).Emb ((x.pair y).pair z) :=
  (Emb.inl x y).pair (.refl z)

def tailFlip (x y z : Ctx R.Bundle) : ((x.pair y).pair z).Iso ((x.pair z).pair y) :=
  (Iso.assoc x y z).trans (((Iso.refl x).pair (.braid y z)).trans (Iso.assoc ..).symm)

abbrev γ (x : Ctx R.Bundle) (w : ℝ) : x.space.Cut → (x.pair (t.leaf w)).space.Cut :=
  t.k.sections t.s w x.space

def lens (A B : x.space.Cut) (w : ℝ) (F : LProfile G) :
    (x.pair (t.leaf w)).space.Cut :=
  t.γ x w A ⊓ B.tensor (t.kernel w F)

section
omit [Arith.Compatible R]

lemma cyl_inf (e : x.Emb y) (A B : x.space.Cut) :
    cyl e (A ⊓ B) = cyl e A ⊓ cyl e B :=
  e.insertA_inf ..

lemma cyl_cyl (e : x.Emb y) (f : y.Emb z) (A : x.space.Cut) :
    cyl f (cyl e A) = cyl (e.trans f) A :=
  (Emb.insertA_trans ..).symm

lemma cyl_tensor (A : x.space.Cut) (B : y.space.Cut) :
    cyl (.inl x y) A ⊓ cyl (.inr x y) B = A.tensor B := by
  unfold cyl
  rw [Emb.insertA_inl, Emb.insertA_inr, Sb.tensor_eq_inf]

lemma tailFlip_left :
    (Emb.inl ..).trans (tailFlip x y z).emb = crossEmb x z y := by
  apply Emb.ext; rintro (_|_) <;> rfl

lemma tailFlip_cross :
    (crossEmb ..).trans (tailFlip x y z).emb = Emb.inl .. := by
  apply Emb.ext; rintro (_|_) <;> rfl

lemma tailFlip_tail :
    (tailEmb ..).trans (tailFlip x y z).emb =
      (Iso.braid y z).emb.trans (tailEmb x z y) := by
  apply Emb.ext; rintro (_|_) <;> rfl
end

namespace Valid

variable {t : VTape R G} (h : t.Valid)
include h

variable {w v u : ℝ}

lemma cyl_diagonal_flip (hw : 0 ≤ w) (hv : 0 ≤ v) (F : LProfile G) :
    cyl (Iso.braid (t.leaf w) (t.leaf v)).emb (t.diagonal w v F) =
      t.diagonal v w F.rev := by
  unfold cyl
  rw [Emb.insertA_iso, Iso.cohGen_braid, h.diagonal_rev hw hv,
    Mor.Epic.push_pull (IsoA.hom_epic _)]

section
variable (hx : x.Neutral) (hy : y.Neutral) {A C : x.space.Cut} {B : y.space.Cut}

lemma core_cyl (e : x.Emb y) (hy : y.Neutral) (ha : t.s.Core x.space A) :
    t.s.Core y.space (cyl e A) := h.core_insert e hy ha

lemma γ_cyl (e : x.Emb y) (hy : y.Neutral) (ha : t.s.Core x.space A) (hw : 0 ≤ w) :
    t.γ y w (cyl e A) = cyl (e.pair (.refl _)) (t.γ x w A) :=
  h.sections_insert e hy ha hw

lemma γ_inf (hw : 0 ≤ w) (ha : t.s.Core x.space A) (hc : t.s.Core x.space C) :
    t.γ x w (A ⊓ C) = t.γ x w A ⊓ t.γ x w C := h.sect.sections_inf hw ha hc

include hx

lemma γ_inf_clear (hw : 0 ≤ w) (ha : t.s.Core x.space A) (hc : x.space.Clear C) :
    t.γ x w (A ⊓ C) = t.γ x w A ⊓ cyl (.inl ..) C := by
  rw [h.γ_inf hw ha (h.act.core_clear hx.space hc)]
  unfold γ cyl
  rw [h.sect.sections_clear hw hx.space hc, Emb.insertA_inl]

include hy

lemma core_tensor (ha : t.s.Core x.space A) (hb : t.s.Core y.space B) :
    t.s.Core (x.pair y).space (A.tensor B) := by
  rw [← cyl_tensor]
  exact h.act.core_inf (h.core_cyl _ (hx.pair hy) ha) (h.core_cyl _ (hx.pair hy) hb)

lemma γ_tensor (hw : 0 ≤ w) (ha : t.s.Core x.space A) (hb : t.s.Core y.space B) :
    t.γ (x.pair y) w (A.tensor B) =
      cyl (crossEmb ..) (t.γ x w A) ⊓ cyl (tailEmb ..) (t.γ y w B) := by
  rw [← cyl_tensor, h.γ_inf hw (h.core_cyl _ (hx.pair hy) ha) (h.core_cyl _ (hx.pair hy) hb),
    h.γ_cyl _ (hx.pair hy) ha hw, h.γ_cyl _ (hx.pair hy) hb hw]
end

section
variable (hx : x.Neutral) {A B : x.space.Cut} (ha : t.s.Core x.space A) (hb : t.s.Core x.space B)
variable (hw : 0 ≤ w) (hv : 0 ≤ v)
include hx ha hb hw

lemma core_lens (F : LProfile G) :
    t.s.Core (x.pair (t.leaf w)).space (t.lens A B w F) :=
  h.act.core_inf
    (h.act.core_clear (hx.pair (h.neutral_leaf hw)).space (h.sect.clear_sections hw ha))
    (h.core_tensor hx (h.neutral_leaf hw) hb (h.core_kernel hw F))

include hv

lemma γ_lens (F : LProfile G) :
    t.γ _ v (t.lens A B w F) =
      cyl (.inl ..) (t.γ x w A) ⊓
        (cyl (crossEmb ..) (t.γ x v B) ⊓
         cyl (tailEmb x (t.leaf w) (t.leaf v)) (t.diagonal w v F)) := by
  have hn := h.neutral_leaf hw
  rw [lens, inf_comm, h.γ_inf_clear (hx.pair hn) hv (h.core_tensor hx hn hb (h.core_kernel hw F))
    (h.sect.clear_sections hw ha), inf_comm,
    h.γ_tensor hx hn hv hb (h.core_kernel hw F)]
  rfl

lemma γ_lens_swap (F : LProfile G) :
    cyl (tailFlip x (t.leaf w) (t.leaf v)).emb (t.γ _ v (t.lens A B w F)) =
      t.γ _ w (t.lens B A v F.rev) := by
  rw [h.γ_lens hx ha hb hw hv, h.γ_lens hx hb ha hv hw,
    cyl_inf, cyl_inf, cyl_cyl, cyl_cyl, cyl_cyl,
    tailFlip_left, tailFlip_cross, tailFlip_tail,
    ← cyl_cyl, h.cyl_diagonal_flip hw hv, inf_left_comm]
end

lemma capacity_swap (hw : 0 ≤ w) (hv : 0 ≤ v) {X : x.space.Cut} {Y : y.space.Cut}
    (e : (x.pair (t.leaf w)).Iso (y.pair (t.leaf v)))
    (hx : t.s.Core x.space X) (hy : t.s.Core y.space Y)
    (he : cyl e.emb (t.γ _ w X) = t.γ _ v Y) :
    x.space.degree.capacity X w = y.space.degree.capacity Y v := by
  apply mul_left_cancel₀ h.mult_pos.ne'
  rw [← h.sect.rk_sections hw hx, ← h.sect.rk_sections hv hy]
  exact (rk_insert_iso (t.γ _ w X) e).symm.trans (congrArg rk he)

lemma capacity_lens_swap (hx : x.Neutral) {A B : x.space.Cut}
    (ha : t.s.Core x.space A) (hb : t.s.Core x.space B)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (F : LProfile G) :
    (x.pair (t.leaf w)).space.degree.capacity (t.lens A B w F) v =
      (x.pair (t.leaf v)).space.degree.capacity (t.lens B A v F.rev) w :=
  h.capacity_swap hv hw _ (h.core_lens hx ha hb hw _) (h.core_lens hx hb ha hv _)
    (h.γ_lens_swap hx ha hb hw hv F)

lemma rk_lens {A B : x.space.Cut}
    (ha : t.s.Core x.space A) (hb : t.s.Core x.space B)
    (hw : 0 ≤ w) (F : LProfile G) (hv : 0 ≤ v) (he : w - F.mass = v) :
    rk (t.lens A B w F) = rk (t.γ x v A ⊓ (tRight _).sub B) := by
  rw [lens, Sb.tensor_eq_inf, inf_comm ((tRight _).sub B), ← inf_assoc]
  exact h.remove ha hb _ hw hv he

end Valid

/-- Cut enlarged by an auxiliary vertex and an edge. -/
def joinEdge (x : Ctx R.Bundle) (w u : ℝ) (X : (x.pair (t.leaf w)).space.Cut)
    (P : LProfile G) : ((x.pair (t.leaf w)).pair (t.leaf u)).space.Cut :=
  cyl (.inl ..) X ⊓ cyl (tailEmb x (t.leaf w) (t.leaf u)) (t.diagonal w u P)

private def flip4 (x y z a : Ctx R.Bundle) :
    (((x.pair y).pair z).pair a).Iso (((x.pair a).pair z).pair y) :=
  (tailFlip (x.pair y) z a).trans
    (((tailFlip x y a).pair (.refl z)).trans (tailFlip (x.pair a) y z))

omit [Arith.Compatible R] in
private lemma flip4_cross {a : Ctx R.Bundle} :
    (crossEmb ..).trans (flip4 x y z a).emb =
      (tailFlip x y a).emb.trans (crossEmb ..) := by
  apply Emb.ext; rintro ((_|_)|_) <;> rfl

omit [Arith.Compatible R] in
private lemma flip4_tail {a : Ctx R.Bundle} :
    ((tailEmb ..).trans (.inl ..)).trans (flip4 x y z a).emb =
      (Iso.braid y z).emb.trans (tailEmb ..) := by
  apply Emb.ext; rintro (_|_) <;> rfl

namespace Valid

variable {t : VTape R G} (h : t.Valid)
include h

variable (hx : x.Neutral) {w u v : ℝ} (hw : 0 ≤ w) (hu : 0 ≤ u) (hv : 0 ≤ v)
include hx hw hu

private lemma clear_tail (P : LProfile G) :
    ((x.pair (t.leaf w)).pair (t.leaf u)).space.Clear
      (cyl (tailEmb x (t.leaf w) (t.leaf u)) (t.diagonal w u P)) :=
  h.clear_insert _ ((hx.pair (h.neutral_leaf hw)).pair (h.neutral_leaf hu))
    (h.clear_diagonal hw hu P)

lemma core_joinEdge {X : (x.pair (t.leaf w)).space.Cut} (hX : t.s.Core _ X) (P : LProfile G) :
    t.s.Core ((x.pair (t.leaf w)).pair (t.leaf u)).space (t.joinEdge x w u X P) := by
  have hn := (hx.pair (h.neutral_leaf hw)).pair (h.neutral_leaf hu)
  exact h.act.core_inf (h.core_cyl _ hn hX)
    (h.act.core_clear hn.space (h.clear_tail hx hw hu P))

include hv

lemma capacity_lens_edge {A B : x.space.Cut}
    (ha : t.s.Core x.space A) (hb : t.s.Core x.space B) (F P : LProfile G) :
    ((x.pair (t.leaf w)).pair (t.leaf u)).space.degree.capacity
        (t.joinEdge x w u (t.lens A B w F) P) v =
      ((x.pair (t.leaf v)).pair (t.leaf u)).space.degree.capacity
        ((t.lens B A v F.rev).tensor (t.kernel u P.rev)) w := by
  have hn := (hx.pair (h.neutral_leaf hw)).pair (h.neutral_leaf hu)
  have hv' := hx.pair (h.neutral_leaf hv)
  have hu' := h.neutral_leaf hu
  have hs := h.core_lens hx ha hb hw F
  have hs' := h.core_lens hx hb ha hv F.rev
  have hk : t.s.Core (t.leaf u).space (t.kernel u P.rev) := h.core_kernel hu _
  apply h.capacity_swap hv hw (flip4 ..) (h.core_joinEdge hx hw hu hs P)
    (h.core_tensor hv' hu' hs' hk)
  rw [joinEdge, h.γ_inf_clear hn hv (h.core_cyl _ hn hs) (h.clear_tail hx hw hu P),
    h.γ_cyl _ hn hs hv, h.γ_tensor hv' hu' hw hs' hk, cyl_cyl, cyl_inf, cyl_cyl, cyl_cyl,
    flip4_cross, flip4_tail, ← cyl_cyl, ← cyl_cyl, h.γ_lens_swap hx ha hb hw hv F,
    h.cyl_diagonal_flip hw hu P]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Valid
