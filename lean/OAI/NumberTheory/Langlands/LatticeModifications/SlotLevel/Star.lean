module

public import OAI.NumberTheory.Langlands.AG.EO.Profile.Rect
public import OAI.NumberTheory.Langlands.LatticeModifications.SlotLevel.Lit
import OAI.NumberTheory.Langlands.LatticeModifications.Label
import OAI.NumberTheory.Langlands.AG.Semantics

/-!
# Star tracking

The zone picked out by a postmark is stable among points on the eye.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.SlotLevel
open AG Space _root_.CategoryTheory Set

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E}
  {w : List (Step n E)} (L : SlotLevel w) (c : Mosaic w)
variable [ChowBM k] [Biv (Space k)] [TrayAPI p k n E]
  [Pristine p k n E] [PostmarkAPI p k n E]

variable (p k σ) in
def focal := ptMap (palette.proj (L.spine p k σ) Unit) ⁻¹'
  Set.range (ptMap (c.lid ..))

variable (z : Postmark p k n σ L.a)

lemma lit_focal : L.lit c z ⊆ L.focal p k σ c := by
  rintro _ ⟨x,rfl⟩
  rw [focal,mem_preimage,← ptMap_comp,(c.patch ..).eqn,ptMap_comp]
  exact mem_range_self _

lemma star (a) (h : ptMap (L.tray p k σ Unit).gd.src a ∈ L.lit c z)
    (t : ptMap (L.tray p k σ Unit).gd.tgt a ∈ L.focal p k σ c) :
    ptMap (L.tray p k σ Unit).gd.tgt a ∈ L.lit c z := by
  induction a using Pt.inductionField with
  | point K x =>
    rw [ptMap_point] at h t ⊢
    have hK := Field.toIsField K
    obtain ⟨w,pick,addr⟩ := (c.chroma_iff _ _ _ hK _ _ (L.lit_focal c z h)).mp h
    exact (c.chroma_iff _ _ _ hK _ _ t).mpr
      ⟨_,pick.act _ _ x.property (x.property.trans pick.over), addr⟩

omit [ChowBM k] [Biv (Space k)] in
private lemma stable_of {X : Space k} (G : GD X) {s : Set X.Pt}
    (h : ∀ a, ptMap G.src a ∈ s → ptMap G.tgt a ∈ s) : G.Stable s := by
  intro a
  have r := h (ptMap G.inv a)
  rw [← ptMap_comp,← ptMap_comp, show G.inv ≫ G.src = G.tgt from hom_ext fun _ => G.src_inv,
      show G.inv ≫ G.tgt = G.src from hom_ext fun _ => G.tgt_inv] at r
  exact ⟨h a,r⟩

lemma lit_stable {X : Space k} {G : GD X} {f} (F : G.Map (L.tray p k σ Unit).gd f)
    (focus : Set.range (ptMap f) ⊆ L.focal p k σ c) :
    G.Stable (ptMap f ⁻¹' L.lit c z) := by
  apply stable_of
  intro a
  rw [mem_preimage,mem_preimage,← F.pt_src,← F.pt_tgt]
  exact fun e => L.star c z _ e (by rw [F.pt_tgt]; exact focus (mem_range_self _))

lemma lit_rect {X : Space k} (t : EO.Profile (L.tray p k σ Unit).gd X)
    (inside : t.Cut (L.lit c z) univ)
    {g} (r : t.Rect g) (x : X.Pt) (focus : ptMap g x ∈ L.focal p k σ c) :
    ptMap g x ∈ L.lit c z := by
  obtain ⟨a,e,⟨T⟩⟩ := r
  obtain ⟨y,rfl⟩ := t.surj.fpqc.pt x
  have : a = t.cover ≫ g := e
  subst a
  have s : T.obj ≫ (L.tray p k σ Unit).gd.src = t.f := hom_ext fun _ x => (T.edge x).src
  have u : T.obj ≫ (L.tray p k σ Unit).gd.tgt = t.cover ≫ g :=
    hom_ext fun _ x => (T.edge x).tgt
  have h := L.star c z (ptMap T.obj y)
  rw [← ptMap_comp,← ptMap_comp,s,u,ptMap_comp] at h
  exact h ((inside.iff y).mp trivial) focus

end OAI.NumberTheory.Langlands.LatticeModifications.SlotLevel
