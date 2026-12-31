module

public import OAI.NumberTheory.Langlands.Noise.Channel.Tree
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.EN.ReadLine

/-! # Channel laws on rational channels -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise.Channel

open EN Lab _root_.Filter Topology

variable {G : Geo finiteKit} (hG : Physical G)
variable {α β γ δ : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
  [Finite γ] [Nonempty γ] [Finite δ] [Nonempty δ]

include hG

lemma IsRat.stable {C : Channel α β} (hc : C.IsRat)
    {Z} (hz : Stable (G := G) Z) :
    rational G C ∈ Z _ := by
  choose A H using Roll.exists_roll hc
  let R n := (H n).some
  refine hz.unpad A (fun n => center G C (R n)) ?_ (limit C hG R)
  intro n
  apply tree_mem (hz.convex _)
  intro i
  exact hz.push _ (hz.tensor (hz.anchor _ _) (hz.zero _))

lemma IsRat.dist_zero {C : Channel α β} (hc : C.IsRat) :
    dist (rational G C) 0 ≤ √(rate G (ofFinite β)) := by
  choose A H using Roll.exists_roll hc
  let R n := (H n).some
  refine dist_le_limit C hG R _ _ _ tendsto_const_nhds (fun n => ?_)
  rw [zero_tens_zero, ← tree_const (n := n) (0 : State G _)]
  exact tree_dist _ _ _ (fun _ => (dist_tag_zero ..).le)

lemma rational_det (p : Piece (ofFinite α) (ofFinite β)) :
    rational G (det p) = tag G p := by
  choose A H using Roll.exists_roll (isRat_det p)
  let R n := (H n).some
  refine eq_limit _ hG R _ _ tendsto_const_nhds (fun n => ?_)
  apply dist_le_zero.mpr
  rw [center, ← tree_const (n := n) (tag G p ⊗ₑ (0 : State G (A n)))]
  apply congrArg tree
  funext i
  have h := tag_extend G p ((R n).piece (det p) i) (.refl _) (by
    intro z
    exact Roll.deterministic p (R n) z.1 z.2 i)
  rwa [push_refl] at h

lemma rational_relabel (C : Channel α β) (hc : C.IsRat) (e : α ≃ γ) (f : β ≃ δ) :
    rational G (C.relabel e f) = push (B := ofFinite γ) ⟨e, trivial⟩ (rational G C) := by
  choose A H using Roll.exists_roll hc
  let R n := (H n).some
  let D := C.relabel e f
  let S n : Roll D n (A n) := (R n).map e.symm f (fun _ => rfl)
  let g : Gate (ofFinite α) (ofFinite γ) := ⟨e, trivial⟩
  refine eq_limit D hG S (push g (rational G C)) _ (limit C hG R) (fun n => ?_)
  have h : center G D (S n) = push (g.prod (.refl _)) (center G C (R n)) := by
    rw [center, center, ← tree_push]
    apply congrArg tree
    funext i
    symm
    apply push_tag
    intro x y
    change (R n).out x.1 x.2 i = (R n).out y.1 y.2 i ↔
      f ((R n).out (e.symm (e x.1)) x.2 i) = f ((R n).out (e.symm (e y.1)) y.2 i)
    simp
  apply le_of_eq
  rw [h, ← dist_push (g.prod (.refl _)) (center G C (R n)), push_prod, push_refl]

lemma rational_prod (C : Channel α β) (D : Channel γ δ) (hc : C.IsRat) (hd : D.IsRat) :
    rational G (C.prod D) = rational G C ⊗ₑ rational G D := by
  choose A H using Roll.exists_roll hc
  choose B J using Roll.exists_roll hd
  let R n := (H n).some
  let S n := (J n).some
  let T n : Roll (C.prod D) n ((A n).prod (B n)) := (R n).prod (S n)
  have t := (limit C hG R).add (limit D hG S)
  rw [add_zero] at t
  refine eq_limit (C.prod D) hG T _ _ t (fun n => ?_)
  let g := Gate.shuffle (ofFinite α) (A n) (ofFinite γ) (B n)
  have h : push g (center G C (R n) ⊗ₑ center G D (S n)) =
      center G (C.prod D) (T n) := by
    rw [center, center, center, ← tree_tens, ← tree_push]
    apply congrArg tree
    funext i
    rw [← tag_prod]
    exact push_tag _ _ _ _ (fun _ _ => Iff.rfl)
  have h' := push_shuffle (rational G C) (0 : State G (A n)) (rational G D) (0 : State G (B n))
  rw [zero_tens_zero] at h'
  rw [← h]
  change dist (push g _) ((rational G C ⊗ₑ rational G D) ⊗ₑ 0) ≤ _
  rw [← h', dist_push]
  apply (dist_triangle _ ((rational G C ⊗ₑ 0) ⊗ₑ center G D (S n)) _).trans
  rw [dist_tens_tens_left, dist_tens_tens_right]

open FinLaw

omit hG [Finite β] [Nonempty β] [Finite γ] [Nonempty γ] in
/-- Coupling bound in terms of output law. -/
@[expose]
def cost (w : ℝ) (q : FinLaw (β × γ)) : ℝ :=
  √(w * q.condEntropy Prod.fst Prod.snd) + √(w * q.condEntropy Prod.snd Prod.fst)

lemma rational_coupling [ReadingComparisonResults] {w} (h : HasRate G w)
    {C : Channel α β} {D : Channel α γ} (c : Coupling C D)
    (hc : ∀ x, (c.kernel x).IsRat) :
    dist (rational G C) (rational G D) ≤ cost w c.out := by
  have := hG.cone
  choose A H using Roll.exists_roll hc
  let T n := (H n).some
  let R n : Roll C n (A n) := (T n).map id Prod.fst c.fst
  let S n : Roll D n (A n) := (T n).map id Prod.snd c.snd
  have t := (limit D hG S).const_add (cost w c.out)
  rw [add_zero] at t
  refine dist_le_limit C hG R _ _ _ t (fun n => ?_)
  apply (dist_triangle _ (center G D (S n)) _).trans
  refine add_le_add (tree_dist _ _ _ (fun i => ?_)) le_rfl
  have law : c.out = (unif ((ofFinite α).prod (A n))).map
      (fun z => ((R n).piece C i z, (S n).piece D i z)) :=
    ((T n).cellLaw i).symm
  rw [law]
  simp only [cost, condEntropy, FinLaw.entropy, FinLaw.map_map]
  exact dist_tag_le h _ _

end OAI.NumberTheory.Langlands.Noise.Channel
