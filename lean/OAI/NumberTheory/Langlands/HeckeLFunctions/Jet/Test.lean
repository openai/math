module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Figures
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Play
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Tint
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Run
public import OAI.NumberTheory.Langlands.ED.ProductDomain
import OAI.NumberTheory.Langlands.ED.Width.WidthCone
import OAI.NumberTheory.Langlands.ED.BoxBasic
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.RankLaws
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Screen.Eddy

/-!
# Double evaluation and leakage test
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open CategoryTheory.Langlands

open scoped Ac
open ED Scope
variable {C : Ac.{0}} [Tensor C] {S : Scope C} {H K X Y : C}
  {k : Type} [Field k] [Algebra K0 k] {k₀ : Scalars C k}
  {B : Type} [CommRing B] [Algebra k B]
  {L : S.sys.Loader S.sys H} {M : S.sys.Loader S.sys K}
  [Division] [Division.Laws] [PencilExtension.{0}] {d : ℕ}
  {B' R : Type} [CommRing B'] [Algebra k B'] [CommRing R] [Algebra k R]
  {q : Key k₀ B S X} {p : Framed k (Stamp d) B}
  {q' : Key k₀ B' S Y} {p' : Framed k (Stamp d) B'}
  {r : Key k₀ R S (X ⊗ₒ Y)} {m : Framed k (Spread d) R}
  {A A' : Diagram (Stamp d) C} {D D' : Set (Width (Stamp d))}
  {G : Diagram (Spread d) C} {T : Target C}
  {a : StillEval L M q p A D} {b : StillEval M L q' p' A' D'}
  {w : Shape S H (X ⊗ₒ Y) (Spread d)} {e : Shape S K (X ⊗ₒ Y) (Spread d)}

omit [Division] [Division.Laws] [PencilExtension] in
private lemma mem {ι : Type} {D : Set (Width ι)} (h : Upper D) (h0 : 0 ∈ D)
    {W} (hW : W.Nonneg) : W ∈ D :=
  h.up h0 (by simpa using hW)

theorem test_eddy (mix : Blend r m q p q' p') (c : L.Commute M)
    (pres : T.Preserves (music S k₀) S.F.toAF)
    (dg : IsBox T (tensorBi C) D D' A A' G)
    (hd : Upper D) (hd' : Upper D') (z : 0 ∈ D) (z' : 0 ∈ D')
    (aw : a.West w) (be : b.East e)
    (hw : Shines L r m w) (he : Shines M r m e)
    {n : ℕ} {E : ℝ} {f : Width (Spread d) → ℝ}
    (hf : ∀ W ∈ joint D D', f W = S.sys.mass (G W))
    (bound : a.loss n * S.sys.mass (A' (tollSize d n)) +
      S.sys.mass (A (tollSize d n)) * b.loss n ≤ E) :
    Eddy n (overlap L M w e) f E := by
  have h := eff S k₀
  have hj := hd.joint hd'
  have hs := dg.pencil.post h pres
  have ht := ((r.load L).load M).pencil m hj.domain
  obtain ⟨i⟩ := dg.splits
  obtain ⟨v, hv, ev⟩ := joint_full h hd.domain hd'.domain hs ht
      (fun W _ V _ => S.val (band (i.hom W V) (a.ev W) (b.ev V))) (by
        intro W W' V V' hw hw' hv hv' u v
        have eq : r.op (m.eval (Division.box u v)) =
            stack (q.op (p.eval u)) (q'.op (p'.eval v)) := mix u v
        change S.i.map (G.map (Division.box u v)) ≫ₐ band (i.hom W' V') (a.ev _) (b.ev _) =
          band (i.hom W V) (a.ev _) (b.ev _) ≫ₐ L.comb M (r.op (m.eval _))
        rw [eq]
        exact band_nat L M _ _ _ c _ _ _ _ _ _ _ _ (i.natural hw hw' hv hv' u v)
          (a.natural hw hw' u) (b.natural hv hv' v) (a.still _) (b.still _))
  have sc : Screen _ _ _ _ v (fun W => pane L M (w W) (e W)) :=
    { effective := h
      mem := mem hj (zero_mem_joint z z')
      short := fun h => h
      source := hs
      target := ht
      natural := hv
      sends := by
        intro U V _ _ u
        erw [Mor.sends_iff_pull]
        change _ ≤ S.pull (L.comb M (r.op (m.eval u))) _
        rw [pane_pull L M c]
        exact pane_mono L M (hw u) (he u)
      split := by
        intro j hj
        let W := j • bulk d
        have hm := mem hd z ((bulk_nonneg d).smul hj)
        have hm' := mem hd' z' ((bulk_nonneg d).smul hj)
        rw [show j • major d = W.sum W from (Width.sum_smul ..).symm,
          ev W hm W hm', aw W hm W, be W hm' W]
        exact (pane_split L M _ _ (a.passive W hm) (b.passive W hm')).trans
          (band_beam _ _ (i.iso hm hm')).symm }
  refine sc.eddy hj (len S.D) (fun W hW => (hf W hW).trans (S.mass _)) ?_
  have hm := mem hd z (toll_nonneg d n)
  have hm' := mem hd' z' (toll_nonneg d n)
  rw [show scale n (major d + major d) = (tollSize d n).sum (tollSize d n) by
        simp only [tollSize, scale, Width.sum_smul, Width.sum_add, major], ev _ hm _ hm']
  exact (band_dark (a.ev _) (b.ev _) (i.iso hm hm')).trans bound

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
