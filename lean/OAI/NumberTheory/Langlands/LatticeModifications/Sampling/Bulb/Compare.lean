module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Edge
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Selects
import OAI.NumberTheory.Langlands.AG.LocalPush

/-!
# Comparing selected local degrees
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open _root_.CategoryTheory AG Space

variable {k : Type} [Field k]
variable [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)] [Kit k]
variable {X E Y S T : Space k} [Good X] [Good E] [Good Y] [Good S] [Good T]
  {θ : X ⟶ E} {φ : Y ⟶ S} {f : S ⟶ T} {y : pt k ⟶ Y}
  {n : ℤ} {b : CH Y} {b' : CH S}

private lemma costs {Y' S' : Space k} {g : Y' ⟶ Y} {h : S' ⟶ S} {φ' : Y' ⟶ S'}
    (sq : φ' ≫ h = g ≫ φ) (hg : OpenImm g) (hh : OpenImm h) (p : BProper φ')
    (post : push φ' (pull g b) = pull h b')
    (y' : pt k ⟶ Y') (ey : y' ≫ g = y)
    (unique : ∀ u, ptMap φ u = bpt (y ≫ φ) → u = bpt y)
    (hy : IsolatedAt (φ ≫ f) y) (hs : IsolatedAt f (y ≫ φ))
    {c : CH T} (hc : Duality c n) :
    localDegree (φ ≫ f) y b c = localDegree f (y ≫ φ) b' c := by
  subst y
  have := hg.bsmooth.rep.source
  have := hh.bsmooth.rep.source
  have e : (y' ≫ φ') ≫ h = (y' ≫ g) ≫ φ := by rw [Category.assoc, sq, Category.assoc]
  rw [← e] at hs ⊢
  rw [← cost_open hh hc _ hs, ← post,
    localDegree_push_one p ((isolated_open hh _).comp hs) y' rfl _ _ hc, ← Category.assoc,
    sq, Category.assoc, cost_open hg hc _ hy]
  intro u eq
  apply hg.pt.injective
  rw [← bpt_comp]
  apply unique
  rw [← ptMap_comp, ← sq, ptMap_comp, eq, ← bpt_comp, e]

variable {i : Y ⟶ X} {j : S ⟶ E}
  {t : (QC.unit X).Sec} {s : (QC.unit E).Sec} {a : CH X} {a' : CH E}
  {d : Set Y.Pt} {d' : Set S.Pt}

private lemma post (hx : Edge t i) (he : Edge s j)
    (w : φ ≫ j = i ≫ θ) (ht : t = s.pull θ)
    (hb : Selects n d ((eulerAt t i).eval a) b)
    (hb' : Selects n d' ((eulerAt s j).eval a') b')
    (bound : Bound S n) (p : BProper θ) (post : push θ a = a')
    (compat : ∀ u, iDim (ptMap φ u) = n → (ptMap φ u ∈ d' ↔ u ∈ d)) :
    push φ b = b' := by
  have m := hb.post (hx.across he w p) (fun u _ => compat u)
  rw [Edge.eval_push hx he w p ht, post] at m
  exact m.unique bound hb'

/-- Comparing selected costs in two models; `θ`, `φ` compare total spaces
and special fibers, respectively.

```
      Y -> X
    φ |    | θ
      S -> E
```

We assume `θ` proper, and a comparison of classes on total spaces,
**only over an open neighborhood `E'` of the site**. Selection of cycles
must agree only over the neighborhood and only over dimension `n`
on `S`. We also assume a singleton preimage under `φ` at the sites,
so pushed local degree recovers local degree. -/
lemma compare (hx : Edge t i) (he : Edge s j)
    (w : φ ≫ j = i ≫ θ) (ht : t = s.pull θ)
    (hb : Selects n d ((eulerAt t i).eval a) b)
    (hb' : Selects n d' ((eulerAt s j).eval a') b')
    (bound : Bound S n)
    {X' E' : Space k} {o : E' ⟶ E} {u : X' ⟶ X} {θ' : X' ⟶ E'}
    (sq : IsPullback u θ' θ o) (ho : OpenImm o)
    (p : BProper θ') (eq : push θ' (pull u a) = pull o a')
    (compat : ∀ v, iDim (ptMap φ v) = n →
      ptMap j (ptMap φ v) ∈ Set.range (ptMap o) → (ptMap φ v ∈ d' ↔ v ∈ d))
    (mem : bpt ((y ≫ i) ≫ θ) ∈ Set.range (ptMap o))
    (unique : ∀ v, ptMap φ v = bpt (y ≫ φ) → v = bpt y)
    (hy : IsolatedAt (φ ≫ f) y) (hs : IsolatedAt f (y ≫ φ))
    {c : CH T} (hc : Duality c n) :
    localDegree (φ ≫ f) y b c = localDegree f (y ≫ φ) b' c := by
  let g := pb.fst i u
  let i' := pb.snd i u
  let h := pb.fst j o
  let j' := pb.snd j o
  have s₁ : IsPullback g i' i u := pb.isPullback ..
  have s₂ : IsPullback h j' j o := pb.isPullback ..
  have hu := ho.base sq.flip
  have hg := hu.base s₁.flip
  have hh := ho.base s₂.flip
  have := ho.bsmooth.rep.source
  have := hu.bsmooth.rep.source
  have := hg.bsmooth.rep.source
  have := hh.bsmooth.rep.source
  let φ' := pb.lift (g ≫ φ) (i' ≫ θ') (by
    rw [Category.assoc, w, ← Category.assoc, s₁.w, Category.assoc, sq.w, Category.assoc])
  have w' : φ' ≫ j' = i' ≫ θ' := rfl
  have sq' : φ' ≫ h = g ≫ φ := rfl
  obtain ⟨z, hz⟩ := ho.exists_lift ((y ≫ i) ≫ θ) (by
    rintro _ ⟨w, rfl⟩; rw [eq_basePt w]; exact mem)
  let x' := sq.lift _ _ hz.symm
  let y' := pb.lift y x' (sq.lift_fst ..).symm
  have hx' := hx.base s₁
  have he' := he.base s₂
  apply costs sq' hg hh (hx'.across he' w' p) _ y' rfl unique hy hs hc
  have b₁ := hb.pullback hg.bsmooth.flat
  have b₂ := hb'.pullback hh.bsmooth.flat
  rw [← hx.eval_pull s₁ hu.bsmooth.flat] at b₁
  rw [← he.eval_pull s₂ ho.bsmooth.flat] at b₂
  refine post hx' he' w' ?_ b₁ b₂ (bound_flat hh.bsmooth.flat bound) p eq ?_
  · rw [ht]
    let p : (X' ⟶ E) → (QC.unit X').Sec := fun f => s.pull f
    exact congrArg p sq.w
  intro v dv
  rw [Set.mem_preimage, Set.mem_preimage]
  have m : ptMap h (ptMap φ' v) = ptMap φ (ptMap g v) := by
    rw [← ptMap_comp, sq', ptMap_comp]
  rw [m]
  apply compat
  · rw [← m, dim_flat hh.bsmooth.flat, dv]
  · rw [← m, ← ptMap_comp, s₂.w, ptMap_comp]
    exact Set.mem_range_self _

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
