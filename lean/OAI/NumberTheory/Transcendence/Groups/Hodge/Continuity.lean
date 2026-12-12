module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Complex.Basic

/-!
# Continuity of the Deligne torus action

For a family of mixed Hodge structures with eventually constant weights,
one may approximate every exists_tendsto_hodgeAction_mulVec of a limiting Hodge filtration weightHodge_step by
vectors in the nearby steps. Opposition transfers the approximation to
the Deligne pieces. The resulting convergence of the Deligne torus
action holds along any filter.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.Subspace

open Filter Matrix
open scoped Topology

variable {n : Type}

abbrev Sub (n : Type) := Submodule ℂ (n → ℂ)

variable {I : Type*}

/-- Every vector in the limiting subspace is a limit of vectors eventually
lying in the varying subspaces. -/
@[expose] public def Approaches (l : Filter I) (G₀ : Submodule ℂ (n → ℂ)) (G : I → Submodule ℂ (n → ℂ)) : Prop :=
  ∀ x ∈ G₀, ∃ u, Tendsto u l (𝓝 x) ∧ ∀ᶠ i in l, u i ∈ G i

namespace Approaches

variable {l : Filter I} {G₀ H₀ : Sub n} {G H : I → Sub n}

lemma congr (g : Approaches l G₀ G) (e₀ : G₀ = H₀) (e : G =ᶠ[l] H) :
    Approaches l H₀ H := by
  subst H₀
  intro x hx
  obtain ⟨u, a, p⟩ := g _ hx
  refine ⟨u, a, ?_⟩
  filter_upwards [p,e] with i hi eq
  rwa [← eq]

lemma const (V : Sub n) : Approaches l V (fun _ => V) :=
  fun x hx => ⟨fun _ => x, tendsto_const_nhds, Eventually.of_forall fun _ => hx⟩

lemma conj (g : Approaches l G₀ G) :
    Approaches l (conjSub G₀) (fun i => conjSub (G i)) := by
  intro x hx
  obtain ⟨u, a, p⟩ := g _ ((mem_conjSub ..).mp hx)
  exact ⟨fun i => star (u i), by simpa using a.star, p.mono fun i hi => by simpa⟩

lemma sup (g : Approaches l G₀ G) (h : Approaches l H₀ H) :
    Approaches l (G₀ ⊔ H₀) (fun i => G i ⊔ H i) := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨u, a, p⟩ := g x hx
  obtain ⟨v, b, q⟩ := h y hy
  exact ⟨_, a.add b, (p.and q).mono fun _ h => Submodule.add_mem_sup h.1 h.2⟩

lemma iSup {J : Sort*} {V : J → Sub n} {T : J → I → Sub n}
    (h : ∀ j, Approaches l (V j) (T j)) :
    Approaches l (⨆ j, V j) (fun i => ⨆ j, T j i) := by
  intro x hx
  refine Submodule.iSup_induction (motive := fun y =>
    ∃ u, Tendsto u l (𝓝 y) ∧ ∀ᶠ i in l, u i ∈ ⨆ j, T j i) V hx ?_ ?_ ?_
  · intro j y hy
    obtain ⟨u, a, p⟩ := h j _ hy
    exact ⟨_, a, p.mono fun _ hi => Submodule.mem_iSup_of_mem j hi⟩
  · exact ⟨_,tendsto_const_nhds,Eventually.of_forall fun _ => Submodule.zero_mem _⟩
  · rintro _ _ ⟨_,a,p⟩ ⟨_,b,q⟩
    exact ⟨_,a.add b,(p.and q).mono fun _ h => Submodule.add_mem _ h.1 h.2⟩

lemma tendsto_of_columns {X : I → Matrix n n ℂ} {A : Matrix n n ℂ}
    (h : ∀ j, Tendsto (fun i => (X i).col j) l (𝓝 (A.col j))) :
    Tendsto X l (𝓝 A) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => (tendsto_pi_nhds.mp (h j)) i

variable [Fintype n] [DecidableEq n]

lemma tendsto_inv_near_one {M : I → Matrix n n ℂ} (h : Tendsto M l (𝓝 1)) :
    Tendsto (fun i => (M i)⁻¹) l (𝓝 1) ∧ ∀ᶠ i in l, M i * (M i)⁻¹ = 1 := by
  have cont := continuousAt_matrix_inv (1 : Matrix n n ℂ) (by
    rw [funext Ring.inverse_eq_inv, det_one]
    exact continuousAt_inv₀ one_ne_zero)
  have dt := continuous_id.matrix_det.continuousAt.tendsto.comp h
  exact ⟨by simpa using! cont.tendsto.comp h,
    (dt.eventually_ne (by simp)).mono fun i hi => mul_nonsing_inv _ hi.isUnit⟩

omit [DecidableEq n] in
lemma tendsto_mulVec {X : I → Matrix n n ℂ} {A v w}
    (h : Tendsto X l (𝓝 A)) (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun i => X i *ᵥ v i) l (𝓝 (A *ᵥ w)) :=
  (continuous_fst.matrix_mulVec continuous_snd).continuousAt.tendsto.comp (h.prodMk_nhds hv)

omit [DecidableEq n] in
lemma mulVec_mem_of_columns {G : Sub n} {M : Matrix n n ℂ} (h : ∀ j, M.col j ∈ G) (x) :
    M *ᵥ x ∈ G := by
  have le : M.mulVecLin.range ≤ G := by
    rw [range_mulVecLin, Submodule.span_le]; rintro _ ⟨_,rfl⟩; exact h _
  exact le ⟨_,rfl⟩

lemma inf_of_sup_eq_top (g : Approaches l G₀ G) (h : Approaches l H₀ H) (top : G₀ ⊔ H₀ = ⊤) :
    Approaches l (G₀ ⊓ H₀) (fun i => G i ⊓ H i) := by
  choose x hx y hy eq using fun j => Submodule.mem_sup.mp
    (show (1 : Matrix n n ℂ).col j ∈ G₀ ⊔ H₀ by rw [top]; trivial)
  choose s a p using fun j => g _ (hx j)
  choose t b q using fun j => h _ (hy j)
  let X i := Matrix.of fun k j => s j i k
  let Y i := Matrix.of fun k j => t j i k
  let M i := X i + Y i
  have hm : Tendsto M l (𝓝 1) :=
    tendsto_of_columns fun j => eq j ▸ (a j).add (b j)
  have hx' : Tendsto X l (𝓝 (Matrix.of fun k j => x j k)) := tendsto_of_columns a
  obtain ⟨mi,minv⟩ := tendsto_inv_near_one hm
  intro z hz
  obtain ⟨u,c,hu⟩ := g z hz.1
  obtain ⟨v,d,hv⟩ := h z hz.2
  let w i := (M i)⁻¹ *ᵥ (u i - v i)
  refine ⟨fun i => u i - X i *ᵥ w i, ?_, ?_⟩
  · simpa only [sub_self, mulVec_zero, sub_zero] using! c.sub (tendsto_mulVec hx' (tendsto_mulVec mi (c.sub d)))
  filter_upwards [minv, eventually_all.mpr p, eventually_all.mpr q, hu,hv] with i hm hp hq hx hy
  have r : X i *ᵥ w i + Y i *ᵥ w i = u i - v i := by
    rw [← add_mulVec]
    change M i *ᵥ (_ *ᵥ _) = _
    rw [mulVec_mulVec,hm, one_mulVec]
  refine ⟨(G i).sub_mem hx (mulVec_mem_of_columns hp _), ?_⟩
  rw [show u i = _ from (eq_sub_iff_add_eq.mp r).symm, add_assoc, add_sub_cancel_left]
  exact (H i).add_mem (mulVec_mem_of_columns hq _) hy

lemma inf_of_eventually_sup_eq (g : Approaches l G₀ G) (h : Approaches l H₀ H)
    (eq : ∀ᶠ i in l, G i ⊔ H i = G₀ ⊔ H₀) :
    Approaches l (G₀ ⊓ H₀) (fun i => G i ⊓ H i) := by
  obtain ⟨W,c⟩ := (G₀ ⊔ H₀).exists_isCompl
  have aux (U V : Sub n) (e : U ⊔ V = G₀ ⊔ H₀) :
      U ⊓ (V ⊔ W) = U ⊓ V := by
    have d : IsCompl (U ⊔ V) W := e.symm ▸ c
    calc
      U ⊓ (V ⊔ W) = (U ⊓ (U ⊔ V)) ⊓ (V ⊔ W) := by rw [inf_of_le_left (le_sup_left : U ≤ U ⊔ V)]
      _ = U ⊓ V := by rw [inf_assoc, sup_comm V W, ← inf_sup_assoc_of_le W (le_sup_right : V ≤ U ⊔ V),
        d.inf_eq_bot,bot_sup_eq]
  exact (g.inf_of_sup_eq_top (h.sup (const W)) (by rw [← sup_assoc,c.sup_eq_top])).congr
    (aux _ _ rfl) (eq.mono fun _ => aux _ _)

variable {M : I → MHS n} {N : MHS n}

private abbrev weightHodge (A : MHS n) (w p) := A.W w ⊓ A.F p
private abbrev weightConjugateHodge (A : MHS n) (w q) := A.W w ⊓ conjSub (A.F q)

lemma approaches_weightConjugateHodge {w q} (h : Approaches l (weightHodge N w q) (fun i => weightHodge (M i) w q)) :
    Approaches l (weightConjugateHodge N w q) (fun i => weightConjugateHodge (M i) w q) := by
  simpa only [weightHodge, InfHomClass.map_inf, MHS.conjSub_W] using h.conj

lemma weightHodge_step (A : MHS n) (w p q : ℤ) (e : p + q = w+1) :
    weightHodge A w p ⊔ (A.W (w-1) ⊔ weightConjugateHodge A w q) = A.W w ∧
    weightHodge A w p ⊓ (A.W (w-1) ⊔ weightConjugateHodge A w q) = weightHodge A (w-1) p := by
  have low : A.W (w-1) ≤ A.W w := A.opposed.monoW (by omega)
  constructor
  · rw [← sup_assoc, sup_comm (weightHodge ..)]
    exact le_antisymm (sup_le (sup_le low inf_le_left) inf_le_left)
      (A.opposed.spanning w p q e)
  · exact le_antisymm
      (le_inf ((inf_le_inf_right _ le_sup_right).trans (A.opposed.disjoint w p q e))
        (inf_le_left.trans inf_le_right))
      (le_inf (inf_le_inf_right _ low) (inf_le_left.trans le_sup_left))

variable (W : ∀ w, ∀ᶠ i in l, (M i).W w = N.W w)
  (F : ∀ p, Approaches l (N.F p) (fun i => (M i).F p))
include W F

lemma approaches_weightHodge (w) : ∀ p, Approaches l (weightHodge N w p) (fun i => weightHodge (M i) w p) := by
  obtain ⟨b,hb⟩ := N.opposed.topW
  have top (k : ℤ) (hk : b ≤ k) (p) :
      Approaches l (weightHodge N k p) (fun i => weightHodge (M i) k p) := by
    have h : N.W k = ⊤ := top_unique (hb ▸ N.opposed.monoW hk)
    exact (F p).congr (by simp [weightHodge,h]) ((W k).mono fun _ hi => by simp [weightHodge,hi,h])
  induction w using Int.inductionOn' (b := b) with
  | zero => exact top b le_rfl
  | succ k hk _ => exact top _ (by omega)
  | pred k _ ih =>
    intro p
    let q := k+1-p
    have s (A : MHS n) := weightHodge_step A k p q (by dsimp [q]; omega)
    have z : Approaches l (N.W (k-1)) (fun i => (M i).W (k-1)) :=
      (const _).congr rfl ((W _).mono fun _ => Eq.symm)
    exact ((ih p).inf_of_eventually_sup_eq (z.sup (approaches_weightConjugateHodge (ih q)))
      ((W k).mono fun _ h => by rw [(s _).1,(s _).1,h])).congr
      (s N).2 (Eventually.of_forall fun _ => (s _).2)

public theorem delignePiece_approaches (j) : Approaches l (N.piece j) (fun i => (M i).piece j) := by
  obtain ⟨p,q⟩ := j
  let w := p+q
  let t (A : MHS n) := deligneTail A.W (fun r => conjSub (A.F r)) w p
  have ht : Approaches l (t N) (fun i => t (M i)) :=
    iSup fun _ => iSup fun _ => approaches_weightConjugateHodge (approaches_weightHodge W F _ _)
  have top (A : MHS n) :
      weightHodge A w p ⊔ (weightConjugateHodge A w q ⊔ t A) = A.W w := by
    rw [sup_comm (weightConjugateHodge ..), ← sup_assoc,
      show weightHodge A w p ⊔ t A = _ from A.opposed.sup_tail w p]
    exact sup_eq_left.mpr inf_le_left
  exact (approaches_weightHodge W F w p).inf_of_eventually_sup_eq ((approaches_weightConjugateHodge (approaches_weightHodge W F w q)).sup ht)
    ((W w).mono fun _ h => by rw [top,top,h])

lemma exists_tendsto_hodgeAction_mulVec (z : HT) (v) :
    ∃ u, Tendsto u l (𝓝 v) ∧
      Tendsto (fun i => ((M i).action z).val *ᵥ u i) l (𝓝 ((N.action z).val *ᵥ v)) := by
  induction v using N.induction with
  | piece j x hx =>
    obtain ⟨u,a,h⟩ := delignePiece_approaches W F j x hx
    rw [N.action_mulVec z hx]
    exact ⟨_, a, (a.const_smul _).congr' (h.mono fun _ hi => (MHS.action_mulVec _ z hi).symm)⟩
  | add _ _ hx hy =>
    obtain ⟨u, a, p⟩ := hx
    obtain ⟨v, b, q⟩ := hy
    exact ⟨_, a.add b, by simpa only [mulVec_add] using p.add q⟩

lemma tendsto_hodgeAction_matrix (z : HT) :
    Tendsto (fun i => ((M i).action z).val) l (𝓝 (N.action z).val) := by
  choose v a h using fun j => exists_tendsto_hodgeAction_mulVec W F z ((1 : Matrix n n ℂ).col j)
  let X (i) := Matrix.of fun k j => v j i k
  have hx : Tendsto X l (𝓝 1) := tendsto_of_columns a
  have hy : Tendsto (fun i => ((M i).action z).val * X i) l (𝓝 ((N.action z).val * 1)) :=
    tendsto_of_columns h
  obtain ⟨c,p⟩ := tendsto_inv_near_one hx
  have g := hy.mul c
  rw [mul_one,mul_one] at g
  exact g.congr' (p.mono fun _ hi => by rw [mul_assoc,hi,mul_one])

public theorem tendsto_hodgeAction (z : HT) : Tendsto (fun i => (M i).action z) l (𝓝 (N.action z)) := by
  have inv := tendsto_hodgeAction_matrix W F z⁻¹
  simp only [map_inv] at inv
  exact Units.isInducing_embedProduct.tendsto_nhds_iff.mpr
    ((tendsto_hodgeAction_matrix W F z).prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp inv))

end Approaches
end OAI.NumberTheory.Transcendence.Groups.Subspace
