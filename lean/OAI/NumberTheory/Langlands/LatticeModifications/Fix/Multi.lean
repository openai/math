module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fix.Single
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Idxs.Depth
import OAI.NumberTheory.Langlands.AG.Op.RightFactor

/-!
# Fundamental chain expansion
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fix
open AG _root_.CategoryTheory Step

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E]
  [ChowBM k] [Biv (Space k)] [ChainOrientation p k n E]
  {K : Type 1} [Field K]

private def Multi (φ : A (torus p k n E) →+* K)
    (z : E → Fin n → K) (w : List (Step n E)) : Prop :=
  ∀ {D : E → Fin n → ℤ} {Y : Space k} {h : Y ⟶ chain p k w}
    {g : Y ⟶ torus p k n E}
    {B : _} (Q : IsPullback h g (chain.src ..) B) (_ : B = splitMap p k D)
    {t : Idxs w → (torus p k n E ⟶ Y)} (e : ∀ a, t a ≫ g = 𝟙 _),
    (∀ a i, i ≤ w.length →
      t a ≫ h ≫ chain.vertex _ _ _ i = splitMap p k (D + a.depth i)) →
    Op.Expansion φ ((chain.orient ..).base Q) t e (fun a => (total z a)⁻¹)

variable [ProperCancel (Space k)]
  {φ : A (torus p k n E) →+* K} {z : E → Fin n → K}
  {u v : List (Step n E)}

private lemma multi_nil : Multi φ z [] := by
  rintro D Y h g B Q rfl t e ht
  rw [chain.orient_nil,BEquiv.op_base]
  let : Unique (Idxs ([] : List (Step n E))) := ⟨⟨Idxs.empty⟩, Idxs.eq_empty⟩
  have b := (BEquiv.iso _).base Q
  have m : b.op = Op.point (t Idxs.empty) (e _) := by
    apply (Op.post_bijective (.id _) b (Category.comp_id _)).1
    have r := Op.thenEquiv_post (.id _) b (Op.unit _) (Category.comp_id _)
    rw [Op.unit_thenAs _ b.proper.rep] at r
    beta_reduce
    rw [r, Op.point_post b.proper (.id _) _ (t Idxs.empty) (e _) (by rw [e,Category.comp_id])]
    exact (Op.point_id _).symm.trans (Op.point_congr (e _).symm)
  rw [m]
  exact (Op.Expansion.single φ (I := Idxs _) _ _).congr
    (fun _ => congrArg t (Idxs.eq_empty _).symm) (fun _ => by simp)

omit [Finite E] in
private lemma inhabited_idxs : Nonempty (Idxs v) := by
  have hs (s : Step n E) : Nonempty s.Idx := by
    obtain ⟨t,_,h⟩ := Finset.exists_subset_card_eq
      (show s.rank ≤ (Finset.univ : Finset (Fin n)).card by simpa using s.rank_le)
    exact ⟨⟨t,h⟩⟩
  exact ⟨fun i => (hs (v.get i)).some⟩

variable [ChainOrientationLaws p k n E]
open chain

private lemma multi_append (hu : Multi φ z u) (hv : Multi φ z v) :
    Multi φ z (u ++ v) := by
  rintro D Y h g B Q rfl t e ht
  let c := Idxs.join u v
  obtain ⟨X,m,x,P⟩ := obtain_pb (src p k u) (splitMap p k D)
  obtain ⟨f,F,hf⟩ := split_pb (g := left p k u v) Q P
  let b₀ : Idxs v := inhabited_idxs.some
  let s a := t (c (a,b₀)) ≫ f
  have ex a b : (t (c (a,b)) ≫ f) ≫ x = 𝟙 _ := by rw [Category.assoc,hf,e]
  have ev a b i (hi : i ≤ u.length) :
      (t (c (a,b)) ≫ f) ≫ m ≫ vertex p k _ i = splitMap p k (D + a.depth i) := by
    rw [Category.assoc, ← F.w_assoc, left_vertex hi,
      ht _ _ (by rw [List.length_append]; omega), Idxs.depth_join_left _ _ hi]
  have eq a b : t (c (a,b)) ≫ f = s a := by
    refine P.hom_ext (hom_ext_of_le ?_) ((ex a b).trans (ex a b₀).symm)
    intro i hi
    rw [Category.assoc,Category.assoc (s a)]
    exact (ev a b i hi).trans (ev a b₀ i hi).symm
  have A := (isPullback p k u v).flip
  have ru := (src_proper p k u).rep
  have rl := (src_proper p k v).rep.base A
  rw [orient_append, Op.thenAs_base _ _ ru rl P F hf]
  refine ((hu P rfl (t := s) (fun a => ex a b₀) (fun a => ev a b₀)).thenAs
    (L := fun _ => Idxs v) (sx := fun a b => t (c (a,b))) (ex := fun a b => e _)
    (d := fun _ b => (total z b)⁻¹)
    (ru.base P) (rl.base F) hf ?_).reindex
      ((Equiv.sigmaEquivProd ..).trans c) (fun _ => rfl) ?_
  swap
  · rintro ⟨a,b⟩
    change _ = (total z (Idxs.join u v (a,b)))⁻¹
    rw [total_join,mul_inv]
  intro a
  obtain ⟨Z,n,q,W⟩ := obtain_pb f (s a)
  let l b := W.lift (t (c (a,b))) (𝟙 _) ((eq a b).trans (Category.id_comp _).symm)
  refine Op.Expansion.fiber (rl.base F) (ru.base P) hf _ W
    (t := l) (et := fun _ => W.lift_snd ..) ?_ (fun _ => W.lift_fst ..)
  rw [Op.base_base, Op.base_base]
  have tail : s a ≫ m ≫ tgt .. = splitMap p k (D + a.wt) := by
    rw [← vertex_length]
    exact ev a b₀ _ le_rfl
  refine hv _ (D := D + a.wt) ((Category.assoc ..).trans tail) _ ?_
  intro b i hi
  simp only [Category.assoc]
  rw [← Category.assoc,show l b ≫ n = _ from W.lift_fst ..]
  rw [right_vertex,ht _ _ (by rw [List.length_append]; omega),
    Idxs.depth_join_right,add_assoc]

variable [Orientation k] [Grass.API] [ChowModelAPI k]
  [GrassChowAPI k] [FlatBasic k] [GrassExpansionAPI k] [PanelNormalization p k n E]

private lemma all_multi
    (hz : ∀ D e, (splitSlices p k D e).Weight φ (z e))
    (w : List (Step n E)) : Multi φ z w := by
  induction w with
  | nil => exact multi_nil
  | cons s w ih =>
    refine multi_append (u := [s]) ?_ ih
    rintro D Y h g B Q rfl t e ht
    rw [orient_singleton]
    let b := Idxs.singleton s
    refine (single D Q (t := t ∘ b) (fun i => e _) ?_ (hz ..)).reindex b
      (fun _ => rfl) (fun i => by simp [b])
    intro i
    rw [Function.comp_apply, ← vertex_length,ht _ _ le_rfl,
      Idxs.depth_last _ _ le_rfl,Idxs.wt_singleton]

theorem multi {D : E → Fin n → ℤ} {Y : Space k} {h : Y ⟶ chain p k u}
    {g : Y ⟶ torus p k n E}
    (Q : IsPullback h g (chain.src ..) (splitMap p k D))
    {t : Idxs u → (torus p k n E ⟶ Y)} (e : ∀ a, t a ≫ g = 𝟙 _)
    (hy : ∀ a i, i ≤ u.length →
      t a ≫ h ≫ chain.vertex _ _ _ i = splitMap p k (D + a.depth i))
    (hz : ∀ D e, (splitSlices p k D e).Weight φ (z e)) :
    Op.Expansion φ ((chain.orient ..).base Q) t e (fun a => (total z a)⁻¹) :=
  all_multi hz u Q rfl e hy

variable {ι : Frac n E ℚ →+* K}

theorem multi_z {D : E → Fin n → ℤ} {Y : Space k} {h : Y ⟶ chain p k u}
    {g : Y ⟶ torus p k n E}
    (Q : IsPullback h g (chain.src ..) (splitMap p k D))
    {t : Idxs u → (torus p k n E ⟶ Y)} (e : ∀ a, t a ≫ g = 𝟙 _)
    (hy : ∀ a i, i ≤ u.length →
      t a ≫ h ≫ chain.vertex _ _ _ i = splitMap p k (D + a.depth i))
    (hz : ∀ e i, φ (chern (weightLine p k e i) 1) = ι (Fix.z ℚ e i)) :
    Op.Expansion φ ((chain.orient ..).base Q) t e (fun a => (ι (total (Fix.z ℚ) a))⁻¹) := by
  simp only [map_total]
  exact multi Q e hy fun _ e => ⟨hz e, ι.injective.comp (z_injective ℚ e)⟩

theorem multi_fixed {Y : Space k} {h : Y ⟶ chain p k u}
    {g : Y ⟶ torus p k n E}
    (Q : IsPullback h g (chain.src ..) (input p k n E))
    {t : Idxs u → (torus p k n E ⟶ Y)} (e : ∀ a, t a ≫ g = 𝟙 _)
    (hy : ∀ a, t a ≫ h = fixedChain p k a)
    (hz : ∀ e i, φ (chern (weightLine p k e i) 1) = ι (Fix.z ℚ e i)) :
    Op.Expansion φ ((chain.orient ..).base Q) t e (fun a => (ι (total (Fix.z ℚ) a))⁻¹) :=
  multi_z Q e (fun a i _ => by rw [← Category.assoc,hy,fixedChain_vertex,zero_add]) hz

end OAI.NumberTheory.Langlands.LatticeModifications.Fix
