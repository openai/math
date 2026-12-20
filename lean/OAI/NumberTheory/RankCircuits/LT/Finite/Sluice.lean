module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Haar

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open Filter Topology

namespace Amp

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K J : Subgroup G}

lemma eval_inter [T2Space G]
    (hk : IsCompact (K : Set G)) (H : ℕ → Subgroup G)
    (desc : ∀ i, H (i+1) ≤ H i) (compact : ∀ i, IsCompact (H i : Set G))
    (core : ∀ x, x ∈ K ↔ ∀ i, x ∈ H i)
    {f : G → ℂ} (hf : Continuous f)
    (c : ℂ) (e : ∀ i, sub (H i) f = c) :
    sub K f = c := by
  let g x := (sub K).act f x - sub K f
  have cg : Continuous g := by unfold g; fun_prop
  let r := ‖c - sub K f‖
  let s := {x | r ≤ ‖g x‖}
  have hs : IsClosed s := isClosed_le continuous_const cg.norm
  have step (i) : ((H i : Set G) ∩ s).Nonempty := by
    obtain ⟨x,hx,m⟩ := (compact i).exists_isMaxOn ⟨_,(H i).one_mem⟩ cg.norm.continuousOn
    refine ⟨x,hx,?_⟩
    have z := (sub_bound (H i)).le cg (norm_nonneg (g x)) (fun _ hy => m hy)
    have le : K ≤ H i := fun y hy => (core y).mp hy i
    unfold g at z
    rwa [eval_sub _ (by fun_prop) continuous_const, ← mul_apply_act _ _ hf,
         sub_mul_smaller hk le, e, eval_const, mass_sub_of_compact (compact i),
         one_mul, one_mul] at z
  obtain ⟨x,h⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i => (H i : Set G) ∩ s)
    (fun i y hy => ⟨desc i hy.1,hy.2⟩) step ((compact 0).inter_right hs)
    (fun i => (compact i).isClosed.inter hs)
  rw [Set.mem_iInter] at h
  have hx : x ∈ K := (core x).mpr (fun i => (h i).1)
  have m : ‖c - sub K f‖ ≤ ‖(sub K).act f x - sub K f‖ := (h 0).2
  rw [← point_mul_apply_act _ _ hf, sub_left hx] at m
  symm
  simpa [sub_eq_zero] using m

/-- Collapse a compact subgroup in the middle by sliding representatives on
the left while allowing a right factor that is absorbed on the right. -/
lemma sluice {A B : Amp G} (hk : IsCompact (K : Set G)) (d : G)
    (h : ∀ x ∈ K, ∃ y z, d * x = y * d * z ∧
        A * point y = A ∧ point z * B = B) :
    A * point d * sub K * B = A * point d * B := by
  have e (x) (hx : x ∈ K) : A * point d * point x * B = A * point d * B := by
    obtain ⟨y,z,r,l,t⟩ := h x hx
    rw [mul_assoc A, ← point_mul, r, point_mul, point_mul,
      ← mul_assoc, ← mul_assoc, l, mul_assoc, t]
  rw [(sub_within K).sandwich e, mass_sub_of_compact hk, one_smul]

variable {M : Type*}

lemma sluice_rotate (τ : Amp G → M)
    (hk : IsCompact (K : Set G)) (hj : IsCompact (J : Set G)) (le : J ≤ K)
    (rot : ∀ x, τ (sub J * x) = τ (x * sub J))
    (d : G)
    (h : ∀ x ∈ K, ∃ y ∈ J, ∃ z ∈ J, d * x = y * d * z) :
    τ (point d * sub K) = τ (point d * sub J) := by
  have e : sub J * point d * sub K * sub J = sub J * point d * sub J :=
    sluice hk d (by
      intro x hx
      obtain ⟨y,hy,z,hz,he⟩ := h x hx
      exact ⟨y,z,he,sub_right hy,sub_left hz⟩)
  have he := congrArg τ e
  rwa [mul_assoc, sub_mul_smaller hj le,
       mul_assoc, rot, mul_assoc, sub_mul_smaller hj le,
       mul_assoc, rot, mul_assoc, sub_idem] at he

end Amp

end OAI.NumberTheory.RankCircuits.LT
