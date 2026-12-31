module

public import OAI.NumberTheory.Langlands.LatticeModifications.Postmark.Atom

/-! Empty-word marked CH read at a unit-invariant functional. -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E}
  {a b : ℕ} {i j : J p k n σ}

namespace Postmark

variable {z : Postmark p k n σ a}

lemma Seal.expand (h : z.Seal i) (e : a ≤ b) : (z.expand e).Seal i := by
  unfold Seal mark
  rwa [← peg_expand, Category.assoc, bounded.expand_ι]

lemma Seal.translate (h : z.Seal i) (g : j.Allows a b) : (z.translate g).Seal (j*i) := by
  unfold Seal mark
  rw [← peg_translate, Category.assoc, bounded.translate_ι, ← Category.assoc]
  change z.mark ≫ _ = _
  rw [h, Category.assoc, marked.translate_mul]

lemma Seal.bounded (h : z.Seal i) : i.gauge.Bounded a := by
  let A := unitAlg k
  have m : (marked.piece _ _ _ _ a).mem (z.mark.app (A := A) ()) := (z.peg.app ()).property
  rw [h] at m
  exact (latSpace.within_translate_iff ..).mp m

lemma exists_seal_iff : (∃ z : Postmark p k n σ a, z.Seal i) ↔ i.gauge.Bounded a := by
  have : (std p k n σ 0).Seal 1 := by rw [Seal, mark_std, marked.translate_one, Category.comp_id]
  exact ⟨fun ⟨_,h⟩ => h.bounded, fun h => ⟨_, (mul_one i) ▸ this.translate ⟨_,h,by omega⟩⟩⟩

lemma Seal.unique (h : z.Seal i) {z' : Postmark p k n σ a} (h' : z'.Seal i) : z = z' :=
  peg_ext _ _ (bounded.hom_ext (h.trans h'.symm))

lemma Seal.iff [PostmarkAPI p k n E] (h : z.Seal i) :
    z.Seal j ↔ i⁻¹*j ∈ J.unit .. := by
  rw [← PostmarkAPI.seal_std (a := a), Seal, Seal, mark_std, h]
  symm
  rw [← cancel_mono (marked.translate i _), Category.assoc, ← marked.translate_mul,
    mul_inv_cancel_left]

end Postmark

namespace MarkCH

variable [PostmarkAPI p k n E] [ChowBM k] [Biv (Space k)] [Orientation k] [CycleAPI k]
    [Good (pt k)] [MarkProper p k n E] [FlatBasic k] [ChowPointAPI k]
    {W : Type*} {M : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup M] [Module ℂ M] [Module ℚ M]
    (ρ : J p k n σ →* Module.End ℂ W)
    (f : W →ₗ[ℂ] M) (hf : ∀ j ∈ J.unit .., ∀ m, f (ρ j m) = f m)

private def choose (z : Postmark p k n σ a) := (PostmarkAPI.exists_seal z).choose

private def packet (a : ℕ) : Op (pegs p k n σ a).toPt →ₗ[ℚ] W →ₗ[ℂ] M :=
  have := PostmarkAPI.finite (n := n) (p := p) (k := k) σ a
  let _ := Fintype.ofFinite (Postmark p k n σ a)
  ∑ z : Postmark p k n σ a, z.weight.smulRight (f.comp (ρ (choose z)⁻¹))

include hf
omit [ChowBM k] [Biv (Space k)] [Orientation k] [CycleAPI k] [Good (pt k)]
     [MarkProper p k n E] [FlatBasic k] [ChowPointAPI k] [Module ℚ M] in
private lemma cost (z : Postmark p k n σ a) (h : z.Seal j) (m : W) :
    f (ρ (choose z)⁻¹ m) = f (ρ j⁻¹ m) := by
  rw [← hf _ (h.iff.mp (PostmarkAPI.exists_seal z).choose_spec),
    ← Module.End.mul_apply, ← map_mul]
  simp [choose]

omit [ChowPointAPI k] in
private lemma eval (z : Postmark p k n σ a) (h : z.Seal j) (m : W) :
    packet ρ f _ z.atom m = f (ρ j⁻¹ m) := by
  classical
  unfold packet
  simp [LinearMap.sum_apply, Postmark.weight_atom]
  exact cost _ _ hf _ h _

private lemma stable (g : pegs p k n σ a ⟶ pegs p k n σ b)
    (j : J p k n σ) (h : g ≫ bounded.ι .. = bounded.ι .. ≫ marked.translate j _)
    (x : Op (pegs p k n σ a).toPt) (m : W) :
    packet ρ f _ ((Op.postₗ g (show g ≫ toPt _ = toPt _ from rfl)) x) (ρ j m) = packet ρ f _ x m := by
  induction x using Postmark.induction with
  | zero => simp only [map_zero]; rfl
  | add => simp_all only [map_add, LinearMap.add_apply]
  | scale => simp_all only [map_smul, LinearMap.smul_apply]
  | atom z =>
    obtain ⟨i,hi⟩ := PostmarkAPI.exists_seal z
    let w : Postmark p k n σ b := g.app z
    have hw : z.peg ≫ g = w.peg := hom_ext fun A _ => g.naturality (fromBase A) z
    have hs : w.Seal (j*i) := by
      rw [Postmark.Seal, Postmark.mark, ← hw, Category.assoc, h, ← Category.assoc]
      change z.mark ≫ _ = _
      rw [hi, Category.assoc, marked.translate_mul]
    have e : _ := Op.post_post (Op.unit _)
      (show BProper z.peg from bounded.proper_in (.id _))
      (show BProper g from bounded.proper_in bounded.proper)
      bounded.proper.rep rfl rfl rfl
    rw [hw] at e
    change (Op.postₗ g (show g ≫ toPt _ = toPt _ from rfl)) z.atom = w.atom at e
    rw [e, eval _ _ hf _ hs, eval _ _ hf _ hi,
      ← Module.End.mul_apply, ← map_mul, mul_inv_rev, inv_mul_cancel_right]

private def book (hf : ∀ j ∈ J.unit .., ∀ m, f (ρ j m) = f m) : Family ρ [] M where
  app a := (packet ρ f a).toAddMonoidHom
  expand h x := by
    ext m
    have h := stable ρ f hf (bounded.expand _ _ _ _ h) 1 (by simp [marked.translate_one]) x m
    rw [map_one] at h
    exact h
  translate h x m := stable _ _ hf _ _ rfl x m

/-- Evaluate a unit-invariant functional on empty marked classes. -/
def hecke (hf : ∀ j ∈ J.unit .., ∀ m, f (ρ j m) = f m) : MarkCH ρ [] →ₗ[ℂ] M :=
  (book ρ f hf).lift

lemma hecke_inject [Fintype (Postmark p k n σ a)] (x : Op (pegs p k n σ a).toPt) (m)
    (j : Postmark p k n σ a → J p k n σ) (h : ∀ z, Postmark.Seal z (j z)) :
    hecke ρ f hf (inject ρ x m) =
      ∑ z, z.weight x • f (ρ (j z)⁻¹ m) := by
  rw [hecke, Family.lift_inject]
  change packet ρ f a x m = _
  conv => lhs; rw [← Postmark.sum_atom x, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl (fun z _ => by rw [map_smul, LinearMap.smul_apply, eval _ _ hf z (h z)])

end MarkCH
end OAI.NumberTheory.Langlands.LatticeModifications
