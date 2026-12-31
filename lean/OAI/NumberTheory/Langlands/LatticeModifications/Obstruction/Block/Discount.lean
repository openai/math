module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block.Fare
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Panel

/-!
# Corner discount via a spectator decomposition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block

open CategoryTheory.Langlands

open scoped Ac
variable {C D M : Ac.{0}} [Tensor C] [Tensor D]
    [Abel C] [Abel D] [Abel M] [Measured D] [LengthComplete D]
    {W : Backstage C M} {f : TFun C D}
variable {I K : Type} [Fintype I] [Fintype K]
    {X : Block W f I} {Y : Block W f K}
    {R : ℝ} {d : I → M → ℝ} {g : K → M → ℝ}
variable {d' : I → M → ℝ} {g' : K → M → ℝ}
    [TensorExact C] [TensorMeasured D]

open _root_.Filter Finset
open scoped BigOperators

omit [Tensor D] [TensorMeasured D] in
lemma iso_d {U V : D} (e : IsoA U V) (F G : Score (Sb U)) :
    (e.score F).nd2 (e.score G) = F.nd2 G :=
  e.rankHom.nd2_mapScore (by simp) F G

/-- Add padding before doing the comparison. -/
private lemma padded {q : Params} (hq : q.Valid)
    (hs : Fintype.card I ≤ q.R ^ 2)
    (h : X.Fair d q.R) (h' : X.Fair d' q.R) {v μ Δ}
    (k : Y.Steady g q.R μ v) (k' : Y.Steady g' q.R (μ+Δ) v)
    {F : Score (Sb X.out)} (hf : F.InRange (-q.R) q.R)
    (c : Cell f)
    (hr : (X.pad c.stage).Ripe d' q.R ((pre c.stage.out X.out).mapScore F))
    (p : 0 < len D Y.out)
    {G : Score (Sb (X.out ⊗ₒ Y.out))} (hg : G.Bounded)
    (close : G.nd2 ((post Y.out X.out).mapScore F) ≤ 1) :
    ((X.tensor Y).pad c.stage).Fare (Sum.elim d g) (Sum.elim d' g') q.R
      ((pre c.stage.out _).mapScore G) Δ
      (6 + 4*(v+μ^2) +
        (X.pad c.stage).surprise d d' q.R ((pre c.stage.out X.out).mapScore F)) := by
  let e := X.tensorPad Y h.good c.stage

  have b := hg.mapScore (pre c.stage.out _)
  refine fare_wire e.symm (g := Sum.elim d g) (g' := Sum.elim d' g')
    ((h.tensor k.toFair).pad _) ((h'.tensor k'.toFair).pad _)
    (fun _ => rfl) (fun _ => rfl) b ?_
  refine fare_tensor hq hs (h.pad _) (h'.pad _) k k'
    (hf.mapScore _) hr p (b.mapScore e.symm.out.rankHom) ?_
  erw [← iso_d e.out, e.out.score_symm_score]
  erw [assoc_mid F c.stage.out Y.out, (pre c.stage.out _).nd2_mapScore c.pos]
  exact close

variable {N J L : Type} [Fintype N] [Fintype J] [DecidableEq J]
    {B : Book M J L} {q : Params}

/-- Eventually for batteries, the family indexed by a single varying
row-corner can be compared after padding, with small average error. -/
def Discount (B : Book M J L) (q : Params)
    (Z : (J → Bool) → Block W f N) (G : ∀ ξ, Score (Sb (Z ξ).out))
    (s : N → Dial L) (Δ budget : ℝ) : Prop :=
  ∀ᶠ c : Cell f in atTop, ∃ err : (J → Bool) → ℝ, (𝔼 ξ, err ξ) ≤ budget ∧
    ∀ ξ, ((Z ξ).pad c.stage).Fare (B.resting q) (B.rates q s (corner ξ)) q.R
      ((pre c.stage.out _).mapScore (G ξ)) Δ (err ξ)

theorem discount
    (Z : (J → Bool) → Block W f N) (w : ∀ ξ, (Z ξ).Works B q)
    (G : ∀ ξ, Score (Sb (Z ξ).out)) (hg : ∀ ξ, (G ξ).Bounded)
    (s : N → Dial L) {v μ Δ : ℝ}
    (h : X.Works B q) (hs : Fintype.card I ≤ q.R ^ 2)
    {F : Score (Sb X.out)} (hf : F.InRange (-q.R) q.R)
    (Y : (J → Bool) → Block W f K) (p : ∀ ξ, 0 < len D (Y ξ).out)
    (σ : I ⊕ K ≃ N)
    (k : ∀ ξ, (Y ξ).Steady (B.resting q) q.R μ v)
    (k' : ∀ ξ, (Y ξ).Steady (B.rates q (fun j => s (σ (.inr j))) (corner ξ)) q.R (μ+Δ) v)
    (near : ∀ ξ, Beside σ (Z ξ) (G ξ) X F (Y ξ)) :
    Discount B q Z G s Δ (8 + 4*(v+μ^2)) := by
  let a := fun i => s (σ (.inl i))
  let b := fun i => s (σ (.inr i))
  have ripe := Filter.eventually_all.mpr
    (fun ξ => (h.spin a (corner_inCube ξ)).ripe hf.bounded)
  unfold Discount
  filter_upwards [ripe] with c hc
  refine ⟨fun ξ => 6 + 4*(v+μ^2) + (X.pad c.stage).surprise (B.resting q)
    (B.rates q a (corner ξ)) q.R ((pre c.stage.out _).mapScore F), ?_, ?_⟩
  · rw [expect_add_distrib, Fintype.expect_const]
    linarith only [(h.pad c.stage).surprise a hs (hf.mapScore (pre c.stage.out X.out))]
  intro ξ
  obtain ⟨e,close⟩ := near ξ
  have t := padded h.valid hs h.rest (h.spin a (corner_inCube ξ)) (k ξ) (k' ξ)
    hf c (hc ξ) (p ξ) ((hg ξ).mapScore e.out.rankHom) close
  refine fare_wire (g := Sum.elim (B.resting q) (B.resting q))
    (g' := Sum.elim (B.rates q a (corner ξ)) (B.rates q b (corner ξ)))
    (e.pad h.good (.refl _)) ((w ξ).rest.pad _)
    (((w ξ).spin s (corner_inCube ξ)).pad _)
    ?_ ?_ ((hg ξ).mapScore _) ?_
  · rintro i
    cases σ.symm i <;> rfl
  · intro i
    obtain ⟨j,rfl⟩ := σ.surjective i
    rw [σ.symm_apply_apply]
    cases j <;> rfl
  · erw [pre_nat (.refl _) e.out (G ξ)]
    exact t

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block
