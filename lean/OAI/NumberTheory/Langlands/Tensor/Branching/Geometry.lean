module

public import OAI.NumberTheory.Langlands.Tensor.Branching.Perfect
public import OAI.CategoryTheory.Langlands.Canopy

/-!
# Iterating the branching step

Canopy projects to finite products of tripods. Each tripod embeds in
a pair of pages, respecting positive dilations. Arbitrary powers of
these larger products admit successful prices, so the grid argument
yields perfect prices.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Branching

open CategoryTheory.Langlands Geometry.Langlands

open Grid Finset

variable {K : Type} [Field K] (P : Round K → Prop)

@[expose] public def EuclideanSuccess : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E], ∃ p : Price E K, Successful P p

private abbrev Rack (E I : Type) := Box E (ArraySpace I Page)

private theorem array_frame (I : Type) [Fintype I] : Frame (ArraySpace I Page) where
  smul_zero t := PiLp.ext fun _ => Page.frame.smul_zero t
  center t x := by
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [Grid.dist_sq,mul_pow,Grid.dist_sq,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    change dist (t • x i) 0 ^ 2 = |t| ^ 2 * dist (x i) 0 ^ 2
    rw [Page.frame.center,mul_pow]
  ray s t x := by
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [Grid.dist_sq,mul_pow,Grid.dist_sq,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    change dist (s • x i) (t • x i) ^ 2 = |s-t| ^ 2 * dist (x i) 0 ^ 2
    rw [Page.frame.ray,mul_pow]

section Iteration

variable [PlacementAPI] [GaugeAPI] [WidthAPI] [CurvatureAPI] [ExtensionAPI]

private theorem rack (h : EuclideanSuccess P)
    (I : Type) [inst : Fintype I] :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E], ∃ p : Price (Rack E I) K, Successful P p := by
  revert I
  refine Fintype.induction_empty_option ?_ ?_ ?_
  · intro A B _ e ih E _ _ _
    obtain ⟨p,hp⟩ := ih E
    let f (x : Rack E B) : Rack E A :=
      WithLp.toLp 2 (x.fst,WithLp.toLp 2 (fun i => x.snd (e i)))
    let : Fintype A := Fintype.ofEquiv B e.symm
    refine ⟨_,hp.along f ?_ (fun _ _ _ => rfl)⟩
    intro x y
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [box_sq,box_sq,Grid.dist_sq,Grid.dist_sq]
    exact congrArg (_ + ·) (e.sum_comp (fun i => dist (x.snd i) (y.snd i) ^ 2))
  · intro E _ _ _
    obtain ⟨p,hp⟩ := h E
    refine ⟨_,hp.along (fun x => x.fst) ?_ (fun _ _ _ => rfl)⟩
    intro x y
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [box_sq,Grid.dist_sq]
    simp
  · intro I _ ih E _ _ _
    have old (n : ℕ) (_ : 0 < n) :
        ∃ p : Price (Box (Rack E I) (Space n)) K, Successful P p := by
      obtain ⟨p,hp⟩ := ih (Box E (Space n))
      let f (x : Box (Rack E I) (Space n)) : Rack (Box E (Space n)) I :=
        WithLp.toLp 2 (WithLp.toLp 2 (x.fst.fst,x.snd),x.fst.snd)
      refine ⟨_,hp.along f ?_ (fun _ _ _ => rfl)⟩
      intro x y
      apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      rw [box_sq,box_sq,box_sq,box_sq]
      exact add_right_comm ..
    obtain ⟨p,hp⟩ := Step.step ((Frame.normed E).box (array_frame I)) old
    let f (x : Rack E (Option I)) : Book (Rack E I) :=
      WithLp.toLp 2 (WithLp.toLp 2 (x.fst,WithLp.toLp 2 (fun i => x.snd (some i))), x.snd none)
    refine ⟨_,hp.along f ?_ (fun _ _ _ => rfl)⟩
    intro x y
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [box_sq,box_sq,box_sq,Grid.dist_sq,Grid.dist_sq,Fintype.sum_option,
      add_assoc,add_comm (dist (x.snd none) (y.snd none) ^ 2)]
    rfl

private theorem rack_perfect (h : EuclideanSuccess P)
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (I : Type) [Fintype I] :
    ∃ p : Price (Rack E I) K, Perfect P p := by
  refine grid P ((Frame.normed E).box (array_frame I)) (fun m => ?_)
  let J := Fin (m^2)
  obtain ⟨p,hp⟩ := rack P h (J × I) (ArraySpace J E)
  let f (x : ArraySpace J (Rack E I)) : Rack (ArraySpace J E) (J × I) :=
    WithLp.toLp 2 (WithLp.toLp 2 (fun j => (x j).fst),
      WithLp.toLp 2 (fun ji => (x ji.1).snd ji.2))
  refine ⟨_,hp.along f ?_ (fun _ _ _ => rfl)⟩
  intro x y
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [box_sq,Grid.dist_sq,Grid.dist_sq,Grid.dist_sq,Fintype.sum_prod_type,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [box_sq,Grid.dist_sq]
  rfl

end Iteration

private abbrev Star := Branch (Fin 3)

private def includeStar : Star → Page
  | .origin => ⟨false,0⟩
  | .point a t _ => ⟨decide (a = 2), if a = 1 then -t else t⟩

private theorem includeStar_dist (x y : Star) :
    dist (includeStar x) (includeStar y) = dist x y := by
  have h (a : Fin 3) (t ht) :
      dist (includeStar (.point a t ht)) (includeStar .origin) =
      dist (Branch.point a t ht) .origin := by
    rw [Page.dist_eq,includeStar,includeStar]
    fin_cases a <;> simp [abs_of_pos ht]
  rcases x with _ | ⟨a,t,ht⟩ <;> rcases y with _ | ⟨b,s,hs⟩
  · simp
  · rw [dist_comm,h,dist_comm]
  · exact h ..
  rw [Page.dist_eq,Branch.dist_point]
  fin_cases a <;> fin_cases b <;>
    simp +decide [includeStar,abs_of_pos ht,abs_of_pos hs,
      abs_of_pos (add_pos ht hs)]
  · rw [show -t - s = -(t+s) by ring,abs_neg,abs_of_pos (add_pos ht hs)]
  · rw [show -t + s = -(t-s) by ring,abs_neg]

private theorem includeStar_smul (t : ℝ) (ht : 0 < t) (x : Star) :
    includeStar (t • x) = t • includeStar x := by
  rcases x with _ | ⟨a,s,hs⟩
  · exact (Page.frame.smul_zero t).symm
  change includeStar (Branch.ray _ (t*s)) = _
  rw [Branch.ray_pos _ (mul_pos ht hs)]
  refine Page.ext rfl ?_
  change (if a=1 then -(t*s) else t*s) = t * (if a=1 then -s else s)
  split <;> simp

open Filter

public theorem perfect_canopy [PlacementAPI] [GaugeAPI] [WidthAPI]
    [CurvatureAPI] [ExtensionAPI] (h : EuclideanSuccess P)
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (ι : Type) :
    ∃ p : Price (Canopy E ι (Fin 3)) K, Perfect P p := by
  classical
  have : Nonempty (Canopy E ι (Fin 3)) := ⟨0⟩
  let f (s : Finset ι) (x : Canopy E ι (Fin 3)) : Rack E s :=
    WithLp.toLp 2 (x.base,WithLp.toLp 2 (fun i => includeStar (x.tree i)))
  have d s x y : dist (f s x) (f s y) = √(dist x.base y.base ^ 2 +
      ∑ i ∈ s, dist (x.tree i) (y.tree i) ^ 2) := by
    rw [←Real.sqrt_sq dist_nonneg,box_sq,Grid.dist_sq]
    change √(dist x.base y.base ^ 2 +
      ∑ i : s, dist (includeStar (x.tree i)) (includeStar (y.tree i)) ^ 2) = _
    simp only [includeStar_dist]
    rw [← attach_eq_univ, s.sum_attach (fun i => dist (x.tree i) (y.tree i) ^ 2)]
  refine perfect_project atTop f ?_ ?_ ?_ P (fun s => rack_perfect P h E s)
  · intro s x y
    rw [d,Canopy.dist_finset (s:=s ∪ (x.tree.support ∪ y.tree.support))
        (Subset.trans subset_union_left subset_union_right)
        (Subset.trans subset_union_right subset_union_right)]
    exact Real.sqrt_le_sqrt (add_le_add le_rfl
      (sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => sq_nonneg _)))
  · intro x y
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop x.tree.support,eventually_ge_atTop y.tree.support]
      with s hx hy
    rw [d]
    exact Canopy.dist_finset hx hy
  · intro s t ht x
    refine congrArg (WithLp.toLp 2) (Prod.ext rfl (PiLp.ext ?_))
    intro i
    exact includeStar_smul t ht (x.tree i)

end OAI.NumberTheory.Langlands.Tensor.Branching
