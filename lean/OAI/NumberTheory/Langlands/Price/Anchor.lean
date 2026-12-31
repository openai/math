module

public import OAI.NumberTheory.Langlands.Price.Scripts

/-!
# Slow diagonals of strong convergence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Filter Topology DG

lemma slow_diagonal {S : ℕ → ℕ → Prop} (h : ∀ i, ∀ᶠ j in atTop, S i j) :
    ∃ k : ℕ → ℕ, Monotone k ∧ Tendsto k atTop atTop ∧ ∀ᶠ j in atTop, S (k j) j := by
  choose f hf using fun i => eventually_atTop.1 (h i)
  let k j := Nat.findGreatest (fun i => f i ≤ j) j
  refine ⟨k,?_,tendsto_atTop.2 (fun i => ?_),?_⟩
  · intro a b hab
    exact Nat.findGreatest_mono (fun _ u => le_trans u hab) hab
  · filter_upwards [eventually_ge_atTop i,eventually_ge_atTop (f i)] with j h g
    exact Nat.le_findGreatest h g
  · filter_upwards [eventually_ge_atTop (f 0)] with j hj
    exact hf _ _ (Nat.findGreatest_spec (P := fun i => f i ≤ j) (Nat.zero_le _) hj)

lemma rankNull_diagonal {C : TriCat.{0}} {P : Price C}
    {X : ℕ → ℕ → C} (h : ∀ i, P.RankNull atTop (X i)) :
    ∃ k : ℕ → ℕ, Monotone k ∧ Tendsto k atTop atTop ∧
      P.RankNull atTop (fun j => X (k j) j) := by
  obtain ⟨k,m,t,e⟩ := slow_diagonal (fun i =>
    ((h i).piece (-i) i).eventually (gt_mem_nhds (show 0 < 1/((i:ℝ)+1) by positivity)))
  refine ⟨k,m,t,fun p => squeeze_zero' (Eventually.of_forall (fun _ => P.r_nonneg ..))
    ?_ (tendsto_one_div_add_atTop_nhds_zero_nat.comp t)⟩
  have u : Tendsto (fun j => (k j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp t
  filter_upwards [e,u.eventually (eventually_ge_atTop (p+1)),
    u.eventually (eventually_ge_atTop (-p))] with j g a b
  exact (P.r_le_piece (neg_le.mp b) a _).trans (le_of_lt g)

variable {D : DGCat.{0}} [Stable D] {P : Price D.triCat}
variable {X Y Z : Diag seq (seq ⤇ D)}

def Anchor (P : Price D.triCat) (k : ℕ → ℕ) (X : Diag seq (seq ⤇ D)) : Prop :=
  ∃ Z, ∃ v : X ⟶ Z, seq.IsConst Z ∧ seq.Flat Z ∧
    P.VanishingErrors (atTop : Filter ℕ) (fun j => atV (atV v (k j)) j)

private lemma exists_both (hy : seq.Flat Y) (dc : P.DirectComplete)
    (h : P.StrongSeq ((seq.here seq D).h.obj Y)) :
    ∃ Z, ∃ u : Y ⟶ Z, seq.IsConst Z ∧ seq.Flat Z ∧ P.SRC ((seq.here seq D).h.map u) := by
  obtain ⟨T,f,c⟩ := h.exists_src dc
  let Z := seq.const (seq.const (T.ob 0))
  have z : seq.IsConst Z := seq.isConst_const _
  have b : seq.Flat Z := fun _ => seq.isConst_const _
  have zz : seq.IsConst ((seq.here seq D).h.obj Z) := z.post _
  let e : T ≅ (seq.here seq D).h.obj Z :=
    c.isConst.iso_const.some ≪≫ zz.iso_const.some.symm
  obtain ⟨u,p⟩ := (hy.bij Z).2 (f ≫ e.hom)
  beta_reduce at p
  exact ⟨Z,u,z,b,c.iso (Iso.refl _) e (by rw [Iso.refl_hom,Category.id_comp,p])⟩

lemma rcost_flat (u : Y ⟶ Z) (a : seq.Flat Y) (b : seq.Flat Z)
    (p : ℝ) (i j : ℕ) :
    P.rcost p (atV (atV u i) j) = P.rcost p (atV ((seq.here seq D).h.map u) i) := by
  have := (a i).go (Nat.zero_le j)
  have := (b i).go (Nat.zero_le j)
  unfold seq.here
  rw [atV_post]
  exact P.rcost_square p (seq.go_naturality (atV u i) (Nat.zero_le j)).symm

lemma rcost_const (u : Y ⟶ Z) (a : seq.IsConst Y) (b : seq.IsConst Z)
    (p : ℝ) (i j : ℕ) :
    P.rcost p (atV (atV u i) j) = P.rcost p (atV (atV u 0) j) := by
  have := a.go (Nat.zero_le i)
  have := b.go (Nat.zero_le i)
  have : IsIso (atV (Y.go (Nat.zero_le i)) j) := (vert D (K := seq) j).h.map_isIso (Y.go _)
  have : IsIso (atV (Z.go (Nat.zero_le i)) j) := (vert D (K := seq) j).h.map_isIso (Z.go _)
  refine P.rcost_square p (u := atV (Y.go (Nat.zero_le i)) j)
    (v := atV (Z.go (Nat.zero_le i)) j) ?_
  rw [← atV_comp, ← atV_comp, seq.go_naturality]

lemma exists_anchor {w : X ⟶ Y} (dc : P.DirectComplete)
    (r : ∀ i, P.SRC (atV w i)) (h : P.StrongSeq ((seq.here seq D).h.obj Y)) :
    ∃ k : ℕ → ℕ, Monotone k ∧ Tendsto k atTop atTop ∧ P.Anchor k X := by
  have a : seq.Flat Y := fun i => (r i).isConst
  obtain ⟨Z,u,z,b,c⟩ := exists_both a dc h
  obtain ⟨k,m,t,e⟩ := rankNull_diagonal (P := P)
    (X := fun i j => D.triCat.coneObj (atV (atV w i) j))
    (fun i => (r i).error)
  have g : P.VanishingErrors (atTop : Filter ℕ) (fun j => atV (atV w (k j)) j) := e
  refine ⟨k,m,t,Z,w ≫ u,z,b,?_⟩
  simp only [atV_comp]
  refine g.comp (fun p => ?_)
  simp only [rcost_flat u a b]
  exact (c.error p).comp t

variable {k : ℕ → ℕ}

lemma diag_vanish (f : Y ⟶ X) (h : ∀ j : ℕ, IsIso (atV (atV f (k j)) j)) :
    P.VanishingErrors (atTop : Filter ℕ) (fun j => atV (atV f (k j)) j) := by
  intro p
  exact tendsto_const_nhds.congr (fun j => by have := h j; exact (P.rcost_iso _ _).symm)

lemma Anchor.pre (a : P.Anchor k X) (f : Y ⟶ X)
    (h : ∀ j : ℕ, IsIso (atV (atV f (k j)) j)) : P.Anchor k Y := by
  obtain ⟨Z,v,z,b,e⟩ := a
  exact ⟨Z,f ≫ v,z,b,by simp only [atV_comp]; exact (diag_vanish f h).comp e⟩

lemma Anchor.post (a : P.Anchor k X) {f : X ⟶ Y} (c : seq.IsColim f)
    (h : ∀ j : ℕ, IsIso (atV (atV f (k j)) j)) : P.Anchor k Y := by
  obtain ⟨Z,v,z,b,e⟩ := a
  obtain ⟨u,rfl⟩ := (c.universal Z z).2 v
  simp only [atV_comp] at e
  exact ⟨Z,u,z,b,e.right (diag_vanish f h)⟩

lemma Anchor.strong (a : P.Anchor k X) (x : seq.IsConst X) (i) :
    P.StrongSeq (X.ob i) := by
  obtain ⟨Z,v,z,b,e⟩ := a
  suffices P.SRC (atV v i) from this.strong
  refine ⟨b i,fun p => (e p).congr (fun j => ?_)⟩
  exact (rcost_const v x z _ _ _).trans (rcost_const v x z _ _ _).symm

end OAI.NumberTheory.Langlands.Price
