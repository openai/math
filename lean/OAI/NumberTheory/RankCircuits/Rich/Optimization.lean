module
public import OAI.NumberTheory.RankCircuits.Rich.Tokens
public import OAI.NumberTheory.EllipticRank.Oracle.Maximize

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
universe u
variable {G : Scale} {I J : Obj}

theorem Reward.which_max [Testable I] {f : I → J → G.R} (ne : Nonempty J)
    (hf : Reward (fun p : I ×ᵢ J => f (ifst p) (isnd p))) :
    ∃ t : I ⟶ᵢ J, ∀ i y, f i y ≤ f i (t i) := by
  obtain ⟨s,h⟩ := hf.maximize (fun i p => ifst p = i) (fun i => ⟨ipair i ne.some,by simp⟩)
  obtain ⟨t,e⟩ : IsInternal (fun i => isnd (s i)) := by is_internal
  refine ⟨t,fun i y => ?_⟩
  simpa only [ifst_ipair,isnd_ipair,(h i).1,congrFun e] using
    (h i).2 (ipair i y) (by simp)

theorem Reward.is_max {f : I → J → G.R} {g : I → G.R}
    (le : ∀ i j, f i j ≤ g i) (eq : ∀ i, ∃ j, f i j = g i)
    (hf : Reward (fun p : I ×ᵢ J => f (ifst p) (isnd p))) : Reward g :=
  hf.of_max (fun i p => ifst p = i)
    (by rintro _ _ rfl; apply le)
    (fun i => let ⟨j,e⟩ := eq i; ⟨ipair i j,by simp,by simpa⟩)

section
variable {α : I → Type u} {S : Space} [∀ i, Law (α i) S] {U : RSpace} [∀ i, RLaw (α i) U]

/-- A payoff maximizable over stocked sets, in families. -/
def RewardOn (f : ∀ i, α i → G.R) :=
  ∀ (J : Obj.{3}) (u : J → I), IsInternal u → ∀ x : (j : J) → α (u j), Richly x →
    Reward (fun j => f (u j) (x j))

def PenaltyOn (f : ∀ i, α i → G.R) :=
  ∀ (J : Obj.{3}) (u : J → I), IsInternal u → ∀ x : (j : J) → α (u j), Richly x →
    Penalty (fun j => f (u j) (x j))

/-- Can optimize even in testable families; lift payoff function
along token access, thus it is a Reward on the internal domain. -/
theorem Stocked.max [Testable I] (s : Stocked α) (f : ∀ i, α i → G.R) (hf : RewardOn f) :
    ∃ x : (i : I) → α i, Legal x ∧ ∀ i y, f i y ≤ f i (x i) := by
  obtain ⟨z⟩ := s
  obtain ⟨P,r,u,e⟩ := Testable.exists_retract (A := I)
  let g (p : P) (t : z.T) := f (r p) (z.get _ t)
  obtain ⟨t,h⟩ := Reward.which_max (f := g) z.ne
    (hf _ (fun p => r (ifst p)) (by is_internal) _
      (z.rich _ _ (by is_internal) (by is_internal)))

  have lz : Legal z.get := by
    legal_intro J a ha b hb
    exact plot_iff_legal.mpr (z.rich _ _ ha.internal hb.internal).legal
  refine ⟨fun i => z.get i (t (u i)),by legal,fun i y => ?_⟩
  obtain ⟨v,rfl⟩ := z.surj i y
  have w := h (u i) v
  unfold g at w
  rwa [e] at w

theorem Stocked.min [Testable I] (s : Stocked α) (f : ∀ i, α i → G.R) (hf : PenaltyOn f) :
    ∃ x : (i : I) → α i, Legal x ∧ ∀ i y, f i (x i) ≤ f i y := by
  simpa only [neg_le_neg_iff] using s.max (fun i y => -f i y) hf
end

section
variable {I : Obj.{3}}
variable {α : I → Type u} {S : Space} [∀ i, Law (α i) S] {U : RSpace} [∀ i, RLaw (α i) U]

/-- Over a stocked type, a maximum is a Reward, even without joint argmax choices. -/
theorem Stocked.reward (s : Stocked α) (f : ∀ i, α i → G.R) {g : I → G.R}
    (le : ∀ i x, f i x ≤ g i)
    (eq : ∀ i, ∃ x, f i x = g i) (hf : RewardOn f) : Reward g := by
  obtain ⟨z⟩ := s
  refine Reward.is_max (f := fun i t => f i (z.get i t)) (fun _ _ => le _ _) (fun i => ?_)
    (hf _ _ (by is_internal) _ (z.rich _ _ (by is_internal) (by is_internal)))
  exact (z.surj i).exists.mp (eq i)

theorem Stocked.penalty (s : Stocked α) (f : ∀ i, α i → G.R) {g : I → G.R}
    (le : ∀ i x, g i ≤ f i x)
    (eq : ∀ i, ∃ x, f i x = g i) (hf : PenaltyOn f) : Penalty g :=
  s.reward (fun i x => -f i x) (fun i x => neg_le_neg (le i x))
    (by simpa only [neg_inj]) hf
end

end OAI.NumberTheory.RankCircuits.NSA
