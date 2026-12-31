module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Match
import OAI.NumberTheory.Langlands.AG.Stack

/-! # Basic properties of matching -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
open _root_.CategoryTheory AG Space

variable {k : Type} [Field k] {X Y Z : Node k}

namespace Map

lemma kPull_trans (u : Map X Y) (v : Map Y Z) (x) :
    (u.trans v).kPull x = u.kPull (v.kPull x) := WK.pullG_trans ..

lemma kPull_refl (x) : (refl X).kPull x = x := WK.pullG_refl ..

lemma Agrees.kPull_eq {u v : Map X Y} (h : u.Agrees v) : u.kPull = v.kPull :=
  WK.pullG_eq h.some _ _

lemma univ (u : Map X Y) (h : Set.univ ⊆ Y.cap) : Set.univ ⊆ X.cap :=
  fun _ _ => u.sub (h trivial)

lemma slice (u : Map X Y) {s : EStamp Y.gd} (h : s.supp ⊆ Y.cap) :
    (s.pull u.map).supp ⊆ X.cap := by
  rw [EStamp.pull_supp]
  exact (Set.preimage_mono h).trans u.sub

lemma kPull_line (u : Map X Y) (h : Set.univ ⊆ Y.cap) (L : ELine Y.gd) :
    u.kPull (WK.enlarge h (WK.LE L)) = WK.enlarge (u.univ h) (WK.LE (L.pull u.map)) := by
  rw [← WK.pull_LE]
  set x := WK.LE L
  induction x using WK.inductionOn <;> simp [*]
  exact WK.pullG_of ..


lemma kPull_slice (u : Map X Y) {s : EStamp Y.gd} (h : s.supp ⊆ Y.cap) (L : ELine Y.gd) :
    u.kPull (WK.mul Set.inter_subset_right (WK.LE L) (WK.koszE s h)) =
      WK.mul Set.inter_subset_right (WK.LE (L.pull u.map)) (WK.koszE _ (u.slice h)) := by
  rw [kPull, WK.pullG_mul _ (Set.subset_univ _) u.sub _ Set.inter_subset_right,
    WK.pull_LE, WK.pull_koszE]

end Map

variable {ι τ : Type} [Finite ι] [Finite τ]
  {H : (ι → ℝ) →ₗ[ℝ] EPicR Y.gd} {j : ℕ}

lemma Match.pull {x A} (h : Y.Match H j x A) (u : Map X Y) :
    X.Match ((EPicR.pull u.map).comp H) j (u.kPull x) A := by
  induction h with
  | line L _ e =>
    rw [Map.kPull_line]
    exact .line _ _ (by simp [← e])
  | slice L s _ e p =>
    rw [Map.kPull_slice]
    exact .slice _ _ _ (by simp [← e]) (by simp [← p]; rfl)
  | zero => rw [map_zero]; exact .zero
  | add _ _ a b => rw [map_add]; exact a.add b
  | smul _ _ a => rw [map_smul]; exact a.smul _

lemma Match.remap {K : (τ → ℝ) →ₗ[ℝ] EPicR Y.gd} {x A} (h : Y.Match H j x A)
    (F : (ι → ℝ) →ₗ[ℝ] (τ → ℝ)) (p : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial τ ℂ)
    (key : ∀ z, K (F z) = H z)
    (exp : ∀ z, p (expPart j z) = expPart j (F z)) :
    Y.Match K j x (p A) := by
  induction h with
  | line L _ e =>
    rw [exp]
    exact .line _ _ (by rw [key,e])
  | slice L s _ e q =>
    rw [map_sub,exp,exp,map_add]
    exact .slice _ _ _ (by rw [key,e]) (by rw [key,q])
  | zero => rw [map_zero]; exact .zero
  | add _ _ a b => rw [map_add]; exact a.add b
  | smul _ _ a => rw [map_rat_smul]; exact a.smul _

lemma Match.neg {x A} (h : Y.Match H j x A) : Y.Match H j (-x) (-A) := by
  simpa using h.smul (-1)

lemma Match.sub {x y A B} (h : Y.Match H j x A) (g : Y.Match H j y B) :
    Y.Match H j (x-y) (A-B) := by simpa only [sub_eq_add_neg] using h.add g.neg

lemma MatchOn.pull {t x A} (h : Y.MatchOn H j t x A) (u : Map X Y) :
    X.MatchOn ((EPicR.pull u.map).comp H) j (ptMap u.f ⁻¹' t) (u.kPull x) A := by
  intro W v r a
  have b := h (v.trans u) r (fun y => by simpa [Map.trans] using a y)
  rw [Map.kPull_trans] at b
  convert b using 1

  exact LinearMap.ext fun _ => (EPicR.pull_comp _ _ _).symm

lemma matchOn_of_red {t x A}
    (h : let m := Y.fromRestrict (Y.space.red t).ι
         Match _ ((EPicR.pull m.map).comp H) j (m.kPull x) A) :
    Y.MatchOn H j t x A := by
  intro W v r a
  let m := Y.fromRestrict (Y.space.red t).ι
  let f := (Y.space.red t).lift v.f fun z => map_mem_red v.f (fun _ _ => a _) (r z)
  let u : Map W (Y.restrict (Y.space.red t).ι) :=
    ⟨f,v.map.lift f rfl,fun z hz => v.sub (by
      change ptMap _ (ptMap f z) ∈ Y.cap at hz
      rw [← ptMap_comp] at hz
      exact hz)⟩
  have b := h.pull u
  rw [← Map.kPull_trans] at b
  convert b using 1
  · exact LinearMap.ext fun z => EPicR.pull_comp u.map m.map (H z)
  · rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
