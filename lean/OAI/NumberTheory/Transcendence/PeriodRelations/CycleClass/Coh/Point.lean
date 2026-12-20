module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.TraceAxioms
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Hyperplane
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Transverse

/-!
# Point classes and slices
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

open scoped TensorProduct

namespace Weak

variable (w : H.Weak c)
include w

lemma kun (hx : SP X) (hy : SP Y) :
    Bijective (H.cross (fst X Y) (snd X Y)) :=
  w.kunneth hx hy _ _ (prod_pb X Y)

lemma base : H.Base where
  h0 := w.h0 (base_pc k).sp (base_pc k).conn
  off {i} hi := by
    let B := SFT.base (Sp k)
    have hb := (base_pc k).sp
    refine (subsingleton_iff_forall_eq 0).mpr fun x => ?_
    have h : H.incl B i x ⊗ₜ[E] (1 : H.Total B) =
        (1 : H.Total B) ⊗ₜ[E] H.incl B i x := by
      apply (w.kun hb hb).1
      rw [cross_tmul, cross_tmul, w.pullTotal_one (hb.prod hb) hb,
          w.pullTotal_one (hb.prod hb) hb, mul_one, one_mul,
          show fst B B = snd B B from Subsingleton.elim ..]
    have e := congrArg (TensorProduct.map (H.proj B i) (H.proj B 0)) h
    simp [← incl_one, hi] at e
    simpa using congrArg (TensorProduct.lift (H.cup B (add_zero i))) e

lemma scalar (p : PC X d) {x : H.Total X} (dx : Deg 0 x) :
    ∃ a : E, x = a • (1 : H.Total X) := by
  obtain ⟨x,rfl⟩ := dx
  obtain ⟨a,rfl⟩ := (w.h0 p.sp p.conn).2 x
  exact ⟨a, map_smul _ _ _⟩

lemma sect_eq (p : PC X d) (s t : Sect X) :
    H.pullTotal s = H.pullTotal t := by
  have hb := (base_pc k).sp
  refine LinearMap.ext fun x => Total.ext fun i => ?_
  rw [proj_pullTotal, proj_pullTotal]
  obtain rfl | h := eq_or_ne i 0
  · obtain ⟨a,e⟩ := (w.h0 p.sp p.conn).2 (H.proj X 0 x)
    rw [← e, map_smul, map_smul, w.pull_one hb p.sp, w.pull_one hb p.sp]
  · exact (w.base.off h).elim _ _

lemma slice_mul (hx : SP X) (hy : SP Y) (s : Sect Y)
    (x : H.Total X) (y : H.Total Y) :
    H.pullTotal (slice X s) (H.pullTotal (fst X Y) x * H.pullTotal (snd X Y) y) =
      x * H.pullTotal X.toBase (H.pullTotal s y) := by
  rw [w.pullTotal_mul hx (hx.prod hy), w.pullTotal_pull hx (hx.prod hy) hx,
    w.pullTotal_pull hx (hx.prod hy) hy, slice, pair_fst, pair_snd,
    w.pullTotal_id hx, w.pullTotal_comp hx (base_pc k).sp hy]
  rfl

lemma slice_eq (hx : SP X) (p : PC Y d) (s t : Sect Y) :
    H.pullTotal (slice X s) = H.pullTotal (slice X t) := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨z,rfl⟩ := (w.kun hx p.sp).2 z
  induction z with
  | add x y ih jh => simp only [map_add, ih, jh]
  | tmul x y =>
    rw [cross_tmul, w.slice_mul hx p.sp, w.slice_mul hx p.sp, w.sect_eq p s t]

end Weak

namespace BundleFormula

variable (h : H.BundleFormula c SP)
variable [Transverse] [ChernIdentities.{u}]
include h

open Scheme.IdealSheafData

/-- Pullback of a closed immersion class in a transverse intersection. -/
lemma pull_transverse {T : SchFT k}
    (hx : SP X) (hy : SP Y)
    {a b} (dx : SmoothOfRelativeDimension (b+a) X.π)
    (dy : SmoothOfRelativeDimension b Y.π)
    (dz : SmoothOfRelativeDimension a Z.π)
    (dt : SmoothOfRelativeDimension 0 T.π)
    (f : Y ⟶ X) (i : Z ⟶ X) (j : T ⟶ Y) (g : T ⟶ Z)
    [IsClosedImmersion i.hom] [IsClosedImmersion f.hom]
    (sq : IsPullback j.hom g.hom f.hom i.hom) :
    H.pullTotal f (H.emb c i b) = H.emb c j b := by
  have := MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq.flip inferInstance
  rw [emb, pullTotal_incl, h.splitting.power.pull_ch hy hx,
    Transverse.pull hx.sqp.2 hy.sqp.2 dx dy f inferInstance _ (dim_ker i dz),
    ← ker_of_closed_pullback sq]
  · rfl
  · rw [← ker_of_closed_pullback sq]; exact dim_ker j dt

lemma slice_dbl (hx : SP X) (hd : SmoothOfRelativeDimension d X.π) (s : Sect X) :
    H.pullTotal (slice X s) (H.emb c (dbl X) d) = H.prime c X (s.hom (basePt k)) := by
  have := slice_closed X s
  have := dbl_closed X
  have := sect_closed s
  rw [h.pull_transverse (hx.prod hx) hx (dim_prod hd hd) hd hd (base_pc k).dim
    _ _ _ _ (slice_square s)]
  exact emb_prime (by simpa using hd) (base_pc k) s (basePt_gen k)

end BundleFormula

namespace Weak

variable [IsAlgClosed k] [Transverse] [ChernIdentities.{u}]

lemma point_eq (w : H.Weak c) (p : PC X d) {x y : X.X} (cx : ClosedPt x) (cy : ClosedPt y) :
    H.prime c X x = H.prime c X y := by
  obtain ⟨s,rfl⟩ := exists_sect cx
  obtain ⟨t,rfl⟩ := exists_sect cy
  rw [← w.slice_dbl p.sp p.dim, ← w.slice_dbl p.sp p.dim, w.slice_eq p.sp p s t]

end Weak

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh
