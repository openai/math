module

public import OAI.NumberTheory.Langlands.AG.Op.Gap
import OAI.NumberTheory.Langlands.AG.Op.RightFactor

/-! # Transferring a defect computation between equivalent cut loci -/

public section
noncomputable section
open CategoryTheory Limits
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
open AG Op

variable {C : Type 1} [Category.{1} C] [BM C] [Biv C] [HasPullbacks C]
  {X B : C} {f : X ⟶ B}
variable {a : Op f} {ξ : A X} {r : ℕ}

/-- One may shift the hyperplane by a base class. -/
lemma proj_shift (ha : a.ProjLaw ξ r) (b : A B) :
    a.ProjLaw (ξ + A.pull f b) r := by
  refine ⟨ha.proper, ?_⟩
  intro T U _ _ u v p s
  let η := ξ + A.pull f b
  have get (x : A X) (i : ℕ) (z : CH U) :
      projGet x s i z = push p (A.cap v (x^i) z) := rfl
  have mul (x y : A X) (z : CH U) :
      A.cap v x (A.cap v y z) = A.cap v (x*y) z := by rw [map_mul]; rfl
  have pin (z : CH U) :
      push p (A.cap v (A.pull f b) z) = A.cap u b (push p z) := by
    rw [A.cap_pull, s.w, A.cap_push (ha.proper.base s)]
  have extra (i : ℕ) (z : CH U) (h : projGet ξ s i z = 0) :
      projGet ξ s i (A.cap v η z) = projGet ξ s (i+1) z := by
    rw [get, get, mul, mul_add, ← pow_succ, map_add, LinearMap.add_apply, map_add,
      add_eq_left, mul_comm _ (A.pull f b), ← mul, pin, ← get, h, map_zero]
  have same (i : ℕ) (z : CH U) (hz : ∀ k < i, projGet ξ s k z = 0) :
      projGet η s i z = projGet ξ s i z := by
    induction i generalizing z with
    | zero => simp [get]
    | succ i ih =>
      rw [get, pow_succ, ← mul, ← get, ih, extra _ _ (hz i (by omega))]
      intro k hk
      rw [extra _ _ (hz k (by omega)), hz (k+1) (by omega)]
  have pair (x : A X) (i j : ℕ) (z : CH T) :
      projGet x s i (projPut a x s j z) = projGet x s (i+j) (a.act s z) := by
    change projGet x s i (A.cap v _ _) = _
    rw [get, get, mul, pow_add]
  refine Triangular.basis_of_detect ⟨?_⟩ ?_
  · intro i j hij z
    rw [← (ha.basis s).pair hij, pair, pair, same]
    intro k hk
    have h := (ha.basis s).pair (i := k) (j := 0) (by omega) z
    rwa [pair, Nat.add_zero, ite_eq_right (by omega)] at h
  · intro z w h
    refine (ha.basis s).detect fun i hi => ?_
    rw [← sub_eq_zero, ← map_sub]
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rw [← same, map_sub, h _ hi, sub_self]
      exact fun k hk => ih k hk (hk.trans hi)

variable {E E' : C} {j : E ⟶ X} {j' : E' ⟶ X} {k : E ⟶ E'}
  {μ : Op f} {J : Op j}

lemma gap_post (h : μ.Gap J) (pj : BProper j') (hk : BEquiv k) (e : k ≫ j' = j) :
    μ.Gap (J.post k e) := by
  subst j
  intro ZX ZP ZE z zp ze fz jz rz sf sj a m da
  obtain ⟨V, kv, ev, s⟩ := obtain_pb ze k
  have r := s.paste_horiz sj
  obtain ⟨κ, dκ, eq⟩ := h rz sf r da
  refine ⟨hk.op.cutPush s κ, by simpa using hk.op_degree.cutPush dκ s, eq.trans ?_⟩
  congr 1
  have d := rz.base sf
  have v := hk.proper.base s.flip
  simp only [cutPush, thenOp]
  have w : kv ≫ ze ≫ j' = ev ≫ k ≫ j' := by rw [← Category.assoc, s.w, Category.assoc]
  rw [thenAs_post _ _ pj.rep v (d.base sj) _ _ (Category.assoc _ _ _) w,
    post_post _ v (pj.base sj.flip) d _ _ r.w,
    ← assoc _ _ _ pj.rep hk.proper.rep (d.base r) rfl rfl,
    post_thenEquiv pj.rep]

lemma ugap_post (h : μ.UGap J) (pj : BProper j') (hk : BEquiv k) (e : k ≫ j' = j) :
    μ.UGap (J.post k e) := by
  subst j
  intro _ _ _ _ _ e _ _ sf sj
  obtain ⟨_, _, _, s⟩ := obtain_pb k e
  rw [post_base _ hk.proper pj.rep _ s rfl (s.paste_vert sj)]
  exact gap_post (h _ _) (pj.base sj) (hk.base s) _

end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
