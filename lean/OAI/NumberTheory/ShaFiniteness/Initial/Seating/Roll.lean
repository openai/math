module
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Seated
public import OAI.NumberTheory.EllipticRank.Rebase.Ember

/-!
# Seating on rebased plates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

private lemma sends_proj {G : Scale} {k : Sig G} {H : HX G k} {I}
    (P : Palette H I) {X Y} {r : Trace X Y} (h : Partial r) (s : Set I) :
    Sends r r (P.proj s X) (P.proj s Y) := by
  refine ⟨h,h,?_⟩
  intro o x y m
  have e : P.proj s (X ×ₕ Y) (x.pair y) = (P.proj s X x).pair (P.proj s Y y) := by
    ext
    · simpa using (P.natural_apply s (Hom.fst ..) (x.pair y)).symm
    · simpa using (P.natural_apply s (Hom.snd ..) (x.pair y)).symm
  exact P.part_le s r ((P.image_proj s r).le (Hom.mem_image.mpr ⟨_,m,e⟩))

namespace Span
attribute [local implicit_reducible] sheets

lemma seated {z : Plates true} [Rooted z] (b : Span z) (h : z.Seated) : b.paper.Seated := by
  intro p hp I _ _ e he
  obtain ⟨P,t⟩ := h p hp I e he
  refine ⟨P,t.red,?_⟩
  intro s m hs hm i
  have f := b.sends_fly hs hp hm hm (z.flies_mask _ _ _ (seatPoint (e ★(i))))
  exact (sends_proj P f.source {i}).eq f (t.masks hs (b.valid hm) i)

end Span
end OAI.NumberTheory.RankCircuits.Square
