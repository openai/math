module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.Divisor
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.Embedding
import OAI.NumberTheory.Transcendence.Geo.Proj.Dimension
import OAI.NumberTheory.Transcendence.PeriodRelations.BettiCycles.Normalization

/-!
# Projective-space trace
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh

universe u v w

open SFT

variable {k E : Type} [Field k] [Field E]
variable {X Y Z : SchFT k} {d : ℕ}
variable {H : Coh.{u} k E} {c : H.C1} {t : H.Trace}

open Limits

lemma pc_P (k : Type) [Field k] {ι : Type} [Finite ι] (h : Nat.card ι = d+1) :
    PC (P k ι) d := by
  have : Nonempty ι := (Nat.card_pos_iff.mp (by rw [h]; omega)).1
  refine ⟨sp_P _ _, inferInstanceAs (ConnectedSpace ↥(Sp k ⨯ PSpace ι)),
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨(sp_P _ _).1,fun x => ?_⟩⟩
  rw [PSpace.rdim_rel, h]; omega

lemma pc_P_fin (k : Type) [Field k] (n : ℕ) : PC (P k (Fin (n+1))) n :=
  pc_P _ (Nat.card_fin _)

variable [CharZero E] [CycleIntersection] [ChernIdentities.{u}]

namespace Core

variable (r : H.Core c t)
include r

lemma push_hypersurface (p : PC X (d+1)) (hy : SP Y) (dy : SmoothOfRelativeDimension d Y.π)
    (i : Y ⟶ X) [IsClosedImmersion i.hom]
    (L : X.X.Line) (s : X.X.Raw) (hs : L.Reg s)
    (he : ∀ x, i.hom.ker.stalk x = Ideal.span {s x}) :
    H.push t i 1 = H.cTotal c X L := by
  obtain ⟨x,g⟩ := p.generic
  have h := codim_ker p.dim dy i
  have hn : IsUnit (s x) := by
    by_contra e
    have hx := h x (by rw [Scheme.IdealSheafData.mem_support_iff_stalk_ne_top, he,
      Ne, Ideal.span_singleton_eq_top]; exact e)
    rw [g.coe_zero] at hx; simp at hx
  rw [← r.emb_push p.sp hy p.dim dy,
    r.c_divisor p.sp g L s hs hn i.hom.ker he,
    ← incl_cycle, r.fundamental p.sp _ _ h]; rfl

attribute [local implicit_reducible] PSpace.rel

open BettiCycles PSpace

lemma trace_power (ι : Type) [Finite ι] (h : Nat.card ι = d+1) :
    t (P k ι) (H.cTotal c _ (O1 k _) ^ d) = 1 := by
  have p := pc_P k h
  induction d generalizing ι with
  | zero =>
    obtain ⟨x,g⟩ := p.generic
    rw [_root_.pow_zero, ← r.generic p.sp g,
      r.trace_prime p.sp _ (zero_dim_closed p.dim x)]
  | succ d ih =>
    classical
    obtain ⟨i⟩ := (Nat.card_pos_iff.mp (by rw [h]; omega)).1
    have hc : Nat.card {j // j ≠ i} = d+1 := by
      let := Fintype.ofFinite ι
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (· = i),
        ← Nat.card_eq_fintype_card (α := ι), h]
      simp
    have q := pc_P k hc
    let e := Function.Embedding.subtype (· ≠ i)
    let f : P k _ ⟶ P k ι := relEmb (Sp k) e
    have : IsClosedImmersion f.hom := isClosedImmersion_relEmb _ _
    have hf := r.push_hypersurface p q.sp q.dim f (O1 k _) (relX (Sp k) i)
      (reg_relX _ _) (ker_relEmb _ _)
    have hf' : H.pullTotal f (H.cTotal c _ (O1 k _)) = H.cTotal c _ (O1 k _) := by
      rw [r.pull_cTotal q.sp p.sp]
      exact r.cTotal_iso q.sp (lineMap_relEmb (Sp k) e)
    rw [pow_succ']
    nth_rw 1 [← hf]
    rw [r.trace_push_mul p.sp, r.pullTotal_pow q.sp p.sp, hf', one_mul, ih _ hc q]

lemma trace_projective (d : ℕ) :
    t (P k (Fin (d+1))) (H.cTotal c _ (O1 k _) ^ d) = 1 :=
  r.trace_power _ (Nat.card_fin _)

lemma cut_law [Transverse] [IsAlgClosed k] : H.Cut c t where
  multicut hx := r.multicut hx
  trace_multicut := r.trace_multicut
  trace_projective := r.trace_projective
  prime_same {X} hx {x y} h cx cy := by
    let p := hx.parts
    obtain ⟨i,x,rfl⟩ := p.part.covers x
    obtain ⟨y,rfl⟩ := (p.part.clopen i).connectedComponent_subset ⟨x,rfl⟩ h
    have e := r.point_eq (p.pc i)
      ((closed_iff_of_immersion _ _).mp cx) ((closed_iff_of_immersion _ _).mp cy)
    exact r.single_unique hx p.f p.part (r.single_prime hx p.f p.part i x)
      (e.symm ▸ r.single_prime hx p.f p.part i y)

end Core

/-! ## Integration on projective bundles -/

section

variable {n : ℕ} {π : Y ⟶ X} {L : Y.X.Line}

omit [CycleIntersection] [ChernIdentities.{u}] in
lemma dim_pb (p : PC X d) [Smooth π.hom] (pb : FamilySpace π.hom (n+1) L) :
    SmoothOfRelativeDimension (n+d) Y.π := by
  have := p.sp.1
  rw [← π.over, Scheme.Hom.smoothOfRelativeDimension_iff_rdim]
  refine ⟨inferInstance, fun y => ?_⟩
  obtain ⟨U,hy,hU⟩ := pb (π.hom y)
  obtain ⟨a,sq,-⟩ := hU U U.ι (by rintro _ ⟨x,rfl⟩; exact x.property)
  have e : Set.range a = π.hom ⁻¹' Set.range U.ι := by
    simpa only [Set.preimage_univ, Set.image_univ]
      using Scheme.image_preimage_eq_of_isPullback sq.flip Set.univ
  obtain ⟨y,rfl⟩ := e.ge (show y ∈ _ from ⟨⟨_,hy⟩,rfl⟩)
  rw [Scheme.Hom.rdim_comp, ← Scheme.Hom.rdim_baseChange sq, PSpace.rdim_fst,
    (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp p.dim).2, Nat.card_fin]
  omega

omit [CycleIntersection] [ChernIdentities.{u}] in
lemma pb_fiber (pb : FamilySpace π.hom (n+1) L) (s : Sect X) :
    ∃ j : P k (Fin (n+1)) ⟶ Y,
      IsPullback j.hom (P k (Fin (n+1))).π π.hom s.hom ∧
      (j.hom.lineMap L).Isomorphic (O1 k _) := by
  obtain ⟨U,hy,hU⟩ := pb (s.hom (basePt k))
  obtain ⟨j,sq,hL⟩ := hU (Sp k) s.hom (by
    rintro _ ⟨x,rfl⟩; exact (Subsingleton.elim (show Sp k from basePt k) x) ▸ hy)
  refine ⟨⟨j,?_⟩,sq,hL⟩
  erw [← π.over, sq.w_assoc, s.over]
  exact Category.comp_id _

namespace Core

variable (r : H.Core c t) (p : PC X d) (hy : SP Y) [Smooth π.hom]
  (pb : FamilySpace π.hom (n+1) L)
include r p hy pb

omit [CycleIntersection] [ChernIdentities.{u}] [CharZero E] in
lemma deg_segre (m : ℕ) {i} (hi : i = 2*m - 2*(n:ℤ)) :
    Deg i (H.push t π (H.cTotal c Y L ^ m)) := by
  obtain ⟨a,e⟩ := deg_c_pow c L m
  obtain ⟨x,hx⟩ := r.push_incl hy (dim_pb p pb) p.sp p.dim π (j := i)
    (i := 2*m) (by omega) a
  exact ⟨x, e ▸ hx.symm⟩

omit [CycleIntersection] [ChernIdentities.{u}] [CharZero E] in
lemma segre_neg {m} (hm : m < n) :
    H.push t π (H.cTotal c Y L ^ m) = 0 :=
  (r.deg_segre p hy pb m rfl).zero (r.neg p.sp (by omega))

lemma segre_zero [IsAlgClosed k] : H.push t π (H.cTotal c Y L ^ n) = 1 := by
  obtain ⟨a,e⟩ := r.scalar p (r.deg_segre p hy pb n (by omega))
  rw [e]
  suffices a = 1 by rw [this, one_smul]
  obtain ⟨x,hx⟩ := p.closed
  obtain ⟨s,rfl⟩ := exists_sect hx
  obtain ⟨j,sq,hL⟩ := pb_fiber pb s
  have := sect_closed s
  have : IsClosedImmersion j.hom := MorphismProperty.of_isPullback sq.flip inferInstance
  have q := pc_P_fin k n
  have h := r.trace_push_mul p.sp π (H.cTotal c Y L ^ n)
    (H.prime c X (s.hom (basePt k)))
  rw [e, smul_mul_assoc, one_mul, map_smul, r.trace_prime p.sp _ hx, smul_eq_mul, mul_one,
    r.pull_point hy p.sp π s j sq (closed_cod p.dim hx),
    (deg_c_pow c L n).comm (by simp), r.emb_push hy q.sp (dim_pb p pb) q.dim,
    r.trace_push_mul hy, one_mul, r.pullTotal_pow q.sp hy,
    r.pull_cTotal q.sp hy, r.cTotal_iso q.sp hL, r.trace_projective] at h
  exact h

end Core
end

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

universe u

theorem CutThm.assemblyStep [CycleIntersection] [ChernIdentities.{u}] [Transverse] : CutThm.{u} where
  cut h := h.core.cut_law

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
