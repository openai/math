/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Transfer.Score
public import OAI.NumberTheory.RankCircuits.SQ.Correction.Pin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sail

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees

variable {z : Station} (k : Setup z) (s : Slot)

theorem half : k.corr.c ≤ 1/2 := by
  have e : k.corr.c.val * k.len =ₐ[z.G.v] k.W.v := rate k
  xrtrop only [e]

theorem toll_delta (A M : (k.screen s).Sub) :
    k.corr.c * A.delta M ≤ toll k.corr.c A M - k.corr.c * A.dim := by
  rw [Sub.delta]
  cash only [toll_gap k.corr.c A M, half k, A.leak_nonneg M]

variable {k s} {x : ℝˢ} {U : (z.X s).Sub}

theorem near_mask (t : Trim k s x U)
    {M : (k.screen s).Sub} (h : (wheel k s).Best (k.read s U) M) :
    k.f.Tiny (((k.read s U).delta M).val / k.len) := by
  let A := k.read s U
  have p : k.cost s U =ₐ[z.h.v] toll k.corr.c A M := h.price_eq
  have g : k.f.Mod (k.cost s U - k.corr.c * A.dim) := t.gap
  have m : k.f.Mod (k.corr.c * A.delta M) := by
    xrtrop only [p,g,toll_delta k s A M,k.corr.nn,A.delta_nonneg M]
  change k.f.Tiny ((A.delta M).val / k.len)
  have r : (k.corr.c * A.delta M).val =ₐ[z.G.v] k.W.v * ((A.delta M).val / k.len) :=
    rated k _
  xrtrop only [r,m]


theorem gentle (t : Trim k s x U) {a : z.k.K} (ha : NF.Whole a) :
    k.f.Tiny ((((k.command s (z.scalar a)).pass (k.read s U) (k.read s U)).leak (k.read s U)).val /
      k.len) := by
  rw [Hom.pass,Sub.sup_leak,sup_idem,Sub.leak_self,add_zero]
  let f := k.command s (z.scalar a)
  let A := k.read s U
  obtain ⟨M,h⟩ := (wheel k s).exists_best A
  have still : z.h.Tiny ((f.image M).leak M) :=
    command_scalar k s ha (by trop) (by trop) M h.still
  have l : (f.image A).leak A ≤ (f.image M).leak M + A.delta M := by
    rw [Sub.delta]
    cash only [(f.image A).leak_triangle (f.image M) A, (f.image M).leak_triangle M A, f.leak_image_le A M]
  change k.f.Tiny (((f.image A).leak A).val / k.len)
  have n : k.f.Tiny ((A.delta M).val / k.len) := near_mask t h
  xrtrop only [n,still,l,(f.image A).leak_nonneg A]

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sail
