module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.PlaceDiagram.PlaceMap
public import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Win.WinLaw
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Preserving local diagrams
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.PlaceDiagram

open scoped Ac

variable {A G V : Type} [Fintype A]
  {C D : Ac} [Abel C] [Measured C] [Abel D] [Measured D]
  {P : PlaceDiagram C A G} {W : World V A G} {v : V} {n k : ℝ} {F : AF C D}

private theorem seqAux {C D : Ac} (H : AF C D) {X Y Z : C}
    {f : Mor X Y} {g : Mor Y Z} {p : Mor X Z} (h : f ≫ₐ g = p) :
    H.map f ≫ₐ H.map g = H.map p := by rw [← H.map_seq, h]

theorem Basic.map (h : P.Basic W v n) (hf : F.Scales k) :
    (P.map F).Basic W v (k*n) where
  slab hx := by
    rw [mul_assoc]
    exact (h.slab hx).map hf
  shrink_self hx :=
    (congrArg (Win.map F).map (h.shrink_self hx)).trans ((Win.map F).map_aid _)
  shrink_trans h1 h2 h3 := seqAux (Win.map F) (h.shrink_trans h1 h2 h3)
  shrink_epi h1 h2 l t := hf.exact.map_epic (h.shrink_epi h1 h2 l t)
  crt h1 h2 l t := by
    have e := congrArg F.sub (h.crt h1 h2 l t)
    rw [hf.exact.sub_inf, hf.exact.sub_ker, hf.exact.sub_ker, F.sub_bot] at e
    exact e
  jet r _ _ hw hJ := by
    rw [mul_assoc]
    exact (h.jet r hw hJ).map hf
  send_self r _ _ hw hJ :=
    (congrArg (Win.map F).map (h.send_self r hw hJ)).trans ((Win.map F).map_aid _)
  send_trans h1 h2 h3 h4 h5 h6 h7 h8 :=
    seqAux (Win.map F) (h.send_trans h1 h2 h3 h4 h5 h6 h7 h8)
  send_mono r _ _ _ _ h1 h2 h3 h4 l t := hf.exact.map_monic (h.send_mono r h1 h2 h3 h4 l t)
  send_emit hx h1 h2 h3 h4 h5 h6 := seqAux (Win.map F) (h.send_emit hx h1 h2 h3 h4 h5 h6)
  emit_shrink h1 h2 h3 h4 h5 := seqAux (Win.map F) (h.emit_shrink h1 h2 h3 h4 h5)

omit [Measured C] [Measured D] in
private theorem sub_sup (he : F.Exact) {ι : Type} (s : Finset ι) {X : C} (g : ι → Sb X) :
    F.sub (s.sup g) = s.sup (fun i => F.sub (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih => rw [Finset.sup_insert, Finset.sup_insert, he.sub_sup, ih]

theorem Ordinary.map (h : P.Ordinary W v n) (hf : F.Scales k) :
    (P.map F).Ordinary W v (k*n) where
  cover r _ _ hw hJ K hK l t := by
    have e := congrArg F.sub (h.cover r hw hJ K hK l t)
    simp only [sub_sup hf.exact, hf.exact.sub_range, AF.sub_top] at e
    exact e
  sheet hx _ hr _ hw J hJ hs _ _ hlt := by
    have e := congrArg (k * ·) (h.sheet hx hr hw J hJ hs hlt)
    rw [← hf.sb_mul] at e
    simp only [sub_sup hf.exact, hf.exact.sub_range, ← mul_assoc] at e
    exact e
  forward r _ _ _ _ hw hwu hJ hK hp _ _ hlt := by
    obtain ⟨f, hm, he⟩ := h.forward r hw hwu hJ hK hp hlt
    exact ⟨F.map f, hf.exact.map_monic hm, fun _ hx hr => seqAux F (he hx hr)⟩
  reverse hx _ hr _ _ _ _ _ hu' hu hw hJ hK hp _ _ _ hst hls hlt := by
    have e := F.sub_mono (h.reverse hx hr hu' hu hw hJ hK hp hst hls hlt)
    simp only [hf.exact.sub_sup, hf.exact.sub_range, F.map_seq] at e
    exact e

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.PlaceDiagram
