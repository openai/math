module

public import OAI.NumberTheory.Langlands.WireSys.Action
public import OAI.NumberTheory.Langlands.TimeGroup.Skew

/-!
# Assembling a skew transition

Two continuous actions on wire systems over time groups. Suppose the
second system is smaller, and each element of the first group acts
on it as some element of the second group, over the same time.
If the second fiber group acts faithfully the resulting skew map
is automatically unique and a continuous homomorphism.
-/

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

open Function TimeGroup

variable {C : Ac} [Tensor C] {S : WireSys C}
  {G H : Type} [Group G] [Group H]
  {a : S.SubRightAct (TimeGroup G)} {b : S.SubRightAct (TimeGroup H)}

private def Match (a : S.SubRightAct (TimeGroup G)) (b : S.SubRightAct (TimeGroup H))
    (z : TimeGroup G) (w : H) : Prop :=
  ∀ ⦃X⦄ ⦃p : S.pred X⦄, b.sub.mem p → b.eval (z.1, w) p = a.eval z p

private theorem Match.mul {z z'} {w w'} (h : Match a b z w) (h' : Match a b z' w') :
    Match a b (z * z') (w * w') := by
  intro X p hp
  change b.eval ((z.1, w) * (z'.1, w')) p = _
  rw [eval_mul, eval_mul, h' (b.eval_mem ..), h hp]

private theorem Match.unique {z} {w w'} (h : Match a b z w) (h' : Match a b z w')
    (hb : Injective b.fiber.action.act) : w = w' := by
  refine hb (Emb.ext fun p => b.fiber.sub.incl.injective ?_)
  rw [← b.fiber.eval_incl, ← b.fiber.eval_incl]
  change b.eval (1, w) _ = b.eval (1, w') _
  have key (g : H) : ((1, g) : TimeGroup H) = (z.1⁻¹, 1) * (z.1, g) :=
    Prod.ext (inv_mul_cancel _).symm (one_mul _).symm
  rw [key, key w', eval_mul, eval_mul, h (b.eval_mem ..), h' (b.eval_mem ..)]

variable [TopologicalSpace G] [TopologicalSpace H]

private theorem closed_match (ha : a.IsContinuous) (hb : b.IsContinuous) :
    IsClosed {x : TimeGroup G × H | Match a b x.1 x.2} := by
  simp only [Match, Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_eq ((hb.eval p).comp (continuous_fst.fst.prodMk continuous_snd))
      ((ha.eval p).comp continuous_fst)

public theorem exists_skew [CompactSpace H] (ha : a.IsContinuous) (hb : b.IsContinuous)
    (hi : Injective b.fiber.action.act) (hle : b.sub ≤ a.sub)
    (hm : ∀ z : TimeGroup G, ∃ g, ∀ ⦃X⦄ ⦃p : S.pred X⦄, b.sub.mem p →
      b.eval (z.1, g) p = a.eval z p) :
    ∃ f : TimeGroup G →ₜ* TimeGroup H, TimePreserving f ∧ b.comp f.toMonoidHom ≤ a := by
  choose g hg using (show ∀ z, ∃ w, Match a b z w from hm)
  have hc : Continuous g := by
    rw [continuous_iff_isClosed]
    intro s hs
    let D := {x : TimeGroup G × H | Match a b x.1 x.2} ∩ Prod.snd ⁻¹' s
    have e : g ⁻¹' s = Prod.fst '' D := by
      ext z
      constructor
      · exact fun h => ⟨(z,g z), ⟨hg z,h⟩, rfl⟩
      · rintro ⟨⟨z,w⟩,⟨h,h'⟩,rfl⟩
        show g z ∈ s
        rwa [(hg z).unique h hi]
    rw [e]
    exact isClosedMap_fst_of_compactSpace _ ((closed_match ha hb).inter (hs.preimage continuous_snd))
  let f : TimeGroup G →ₜ* TimeGroup H := {
    toFun := fun z => (z.1, g z)
    map_mul' := fun z w => Prod.ext rfl ((hg _).unique ((hg z).mul (hg w)) hi)
    map_one' := Prod.ext rfl ((hg _).unique (fun _ _ hp =>
      (b.eval_one hp).trans (a.eval_one (hle hp)).symm) hi)
    continuous_toFun := continuous_fst.prodMk hc
  }
  exact ⟨f, ⟨fun _ => rfl⟩, hle, fun z _ _ hp => hg z hp⟩

end OAI.NumberTheory.Langlands.WireSys.SubRightAct
