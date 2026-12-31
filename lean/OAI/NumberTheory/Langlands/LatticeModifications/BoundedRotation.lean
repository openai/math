module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inject
public import OAI.NumberTheory.Langlands.LatticeModifications.Rotation

/-! # Bounded rotation -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {σ : Equiv.Perm E}
    {u v : List (Step n E)} {a b : ℕ} {T : Space k}

lemma marked.MapsBounded.rotate {f : T ⟶ marked p k σ (u++v)}
    (hf : marked.MapsBounded f a) (h : v.length + a ≤ b) :
    marked.MapsBounded (f ≫ marked.rotate p k σ u v) b := by
  intro A x
  rw [marked.piece_mem]
  change Within b (f.app x).val.right.src _
  exact ((chain.near (f.app x).val.right).trans (hf x)).mono h

variable (p k σ u v) in
def marked.unrotate : marked p k σ (v.map (Step.map σ) ++ u) ⟶ marked p k σ (u++v) :=
  inv (rotate p k σ u v)

@[reassoc (attr := simp)]
lemma marked.unrotate_rotate :
    unrotate p k σ u v ≫ rotate p k σ u v = 𝟙 _ := IsIso.inv_hom_id _

lemma marked.MapsBounded.unrotate {f : T ⟶ marked p k σ (v.map (Step.map σ) ++ u)}
    (hf : marked.MapsBounded f a) (h : v.length + a ≤ b) :
    marked.MapsBounded (f ≫ marked.unrotate p k σ u v) b := by
  intro A x
  rw [marked.piece_mem]
  let y := (f ≫ marked.unrotate p k σ u v).app x
  have hb : Within a ((marked.rotate p k σ u v).app y).val.tgt (latSpace.std p n E A) := by
    unfold y
    rw [← comp_app, Category.assoc, marked.unrotate_rotate,Category.comp_id]
    exact hf _
  exact ((chain.near y.val.right).symm.trans hb).mono h

namespace bounded
variable (p k σ u v)

def rotate (h : v.length + a ≤ b) :
    bounded p k σ (u++v) a ⟶ bounded p k σ (v.map (Step.map σ) ++ u) b :=
  lift (ι_mapsBounded.rotate h)

@[reassoc (attr := simp)]
lemma rotate_ι (h : v.length + a ≤ b) :
    rotate p k σ u v h ≫ ι .. = ι .. ≫ marked.rotate p k σ u v := rfl

def unrotate (h : v.length + a ≤ b) :
    bounded p k σ (v.map (Step.map σ) ++ u) a ⟶ bounded p k σ (u++v) b :=
  lift (ι_mapsBounded.unrotate h)

@[reassoc (attr := simp)]
lemma unrotate_ι (h : v.length + a ≤ b) :
    unrotate p k σ u v h ≫ ι .. = ι .. ≫ marked.unrotate p k σ u v := rfl

end bounded

namespace MarkCH

variable [Finite E] [ChowBM k] [Biv (Space k)] [Good (pt k)] [ProperCancel (Space k)]
    [MarkProper p k n E] {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : J p k n σ →* Module.End ℂ W)

lemma rotate_inject (h : v.length + a ≤ b) (x : Op (bounded p k σ (u++v) a).toPt) (m : W) :
    rotate ρ u v (inject ρ x m) =
      inject ρ (x.post (bounded.rotate p k σ u v h) rfl) m := by
  rw [inject_eq, rotate_of, inject_post _ _ bounded.proper, bounded.rotate_ι]

lemma rotate_inject_unrotate (h : v.length + a ≤ b)
    (x : Op (bounded p k σ (v.map (Step.map σ) ++ u) a).toPt) (m : W) :
    rotate ρ u v (inject ρ (x.post (bounded.unrotate p k σ u v h) rfl) m) =
      inject ρ x m := by
  rw [inject_post _ _ bounded.proper, rotate_of, bounded.unrotate_ι, Category.assoc,
    marked.unrotate_rotate, Category.comp_id, inject_eq]

end MarkCH
end OAI.NumberTheory.Langlands.LatticeModifications
