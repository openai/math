module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cotangent
import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic

/-!
# Monic relation for pure panel coordinates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Tangent Space

variable {R : Roster} {X : Space R.k} {G : GD X} {M : Span G} {L : ELine G}

private lemma covered
    (u : EQC.unit G ⟶ L.sheaf)
    {ι : Type} {E : ι → EQC G} (c : ∀ j, E j ⟶ L.sheaf)
    (h : ∀ x, x ∈ QC.surjLocus u.hom ∨ ∃ j, x ∈ QC.surjLocus (c j).hom)
    {Y : Space R.k} {H : GD Y} {N : Span H}
    (i : Test M N)
    (hz : ∀ j, ((EQC.pull i.g).map (c j)).hom = 0) :
    QC.Surjective ((EQC.pull i.g).map u).hom := by
  refine (L.isLine.isBundle.isFinite.surjective_pull_iff _ i.f).mpr ?_
  intro t
  rcases h (ptMap i.f t) with hx | ⟨j,hx⟩
  · exact hx
  rw [← Set.mem_preimage, ← QC.surjLocus_pull] at hx ⊢
  have h0 : (QC.pull i.f).map (c j).hom = 0 := hz j
  rw [h0] at hx
  induction t using Pt.inductionField with
  | point K x =>
    rw [QC.surjLocus_field] at hx ⊢
    intro v
    obtain ⟨a, rfl⟩ := hx v
    exact ⟨0, by rw [QC.Hom.app_zero]; rfl⟩

private lemma wt_zero (q : EQC.unit G ⟶ L.sheaf) (hq : QC.Surjective q.hom) :
    wt L = 0 := by
  change (ELine.one G).sheaf ⟶ _ at q
  have : IsIso q.hom :=
    (QC.isIso_iff_surjective_rank q.hom (QC.unit_isLine _).isBundle L.isLine.isBundle).mpr
      ⟨hq,fun _ => ((QC.unit_isLine _).fiberRank _).trans (L.isLine.fiberRank _).symm⟩
  have e : (ELine.one G).cls = L.cls := ELine.cls_eq (EQC.mkIso (asIso q.hom) q.app_act)
  simp [wt, ← e]

private lemma blockIso {E E' : EQC G} {x : M} {r}
    (e : E ≅ E') (h : Block r x E') : Block r x E where
  rank _ t := (h.rank t).equiv (QC.appEquiv ((EQC.forget G).mapIso e.symm) t)
  pow := h.pow
  quot i L hL q hq := h.quot i L hL ((EQC.pull i.g).map e.inv ≫ q)
    ((QC.Surjective.of_isIso ((EQC.forget _).map ((EQC.pull i.g).map e.inv))).comp hq)

variable {S : Shape R} {f : X ⟶ S.atlas 1}

lemma cotangent_dzero (law : CotangentLaw) (rule : CoordinateRule R.k)
    (hr : S.RankOne) (g : GD.Map G (S.gd 1) f)
    {ξ : M} {t : ℝ} (hξ : ξ.val = t • wt L)
    {x : S.Panel → M} (hx : ∀ j, (x j).val = wt ((S.panelLine j).pull g))
    {m : S.Panel → ℕ} {ν : S.Panel → ℝ}
    (hm : ∀ j, 0 < m j) (hν : ∀ j, ν j * t = 1 / (m j : ℝ))
    (u : EQC.unit G ⟶ L.sheaf)
    {E : S.Panel → EQC G}
    (e : ∀ i, E i ≅ (EQC.pull g).obj (S.cotangent i).eqc)
    (c : ∀ j, EQC.word E
       (List.replicate (m j) j) ⟶ L.sheaf)
    (hp : ∀ j, FiberPure (c j))
    (hc : ∀ z, z ∈ QC.surjLocus u.hom ∨ ∃ j, z ∈ QC.surjLocus (c j).hom) :
    Dzero M (SymmetricAlgebra.ι ℝ M ξ *
      ∏ j : S.Panel, poly (((S.profile j.1).step j.2).dim)
        (SymmetricAlgebra.ι ℝ M (x j)) (ν j • SymmetricAlgebra.ι ℝ M ξ)) := by
  rw [mul_comm]
  simp only [← map_smul]
  apply rule.prod _ _ x (fun j => ν j • ξ) _ m (fun _ => L) c
    ?_ (fun j _ => hm j) ?_ (fun j _ => hp j)
  · intro Y H N i hz
    have h0 : wt (L.pull i.g) = 0 :=
      wt_zero ((EQC.pull i.g).map u)
        (covered u c hc i (fun j => hz j (Finset.mem_univ j)))
    have : i.lin ξ = 0 := Subtype.ext (by
      change RealCoeff.map (EPic.pull i.g) ξ.val = 0
      rw [hξ, map_smul]
      unfold wt
      rw [RealCoeff.map_of]
      change t • wt (L.pull i.g) = 0
      rw [h0, smul_zero])
    rw [Test.pull_ι, this, map_zero]
    exact .zero
  · intro j _
    have hv k : wt ((S.panelLine k).pull g) ∈ M := (hx k) ▸ (x k).property
    rw [show x j = ⟨_, hv j⟩ from Subtype.ext (hx j)]
    exact blockIso (e j) (law S hr g M hv j)
  · intro j _
    change wt L = m j • (ν j • ξ.val)
    have hn : (m j : ℝ) ≠ 0 := by exact_mod_cast (hm j).ne'
    rw [hξ, ← mul_smul, hν, ← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul, one_div,
        mul_inv_cancel₀ hn, one_smul]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
