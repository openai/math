module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Probe
public import OAI.NumberTheory.RankCircuits.XL.Reef.ChordSum

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal Matrix
variable {p q : Nat.Primes}
variable {A : Mat ℤ_[p]}

namespace Probe

private lemma two_plus (h : Probe q A) : ∃ v, v + A *ᵥ v + v ≠ 0 := by
  by_contra! he
  have ha : A = (-2 : ℤ_[p]) • (1 : Mat ℤ_[p]) := by
    apply ext_of_mulVec_single
    intro i
    generalize (Pi.single i 1 : Lane p) = v
    rw [smul_mulVec,one_mulVec,neg_smul,two_smul,← add_eq_zero_iff_eq_neg,
      ← add_assoc,add_comm (A *ᵥ v),he]
  have ed := congrArg Matrix.det ha
  rw [h.det,det_smul,Fintype.card_fin,det_one,mul_one,neg_sq] at ed
  have : q.val = 2^2 := by exact_mod_cast ed
  have hq := q.prop
  rw [this] at hq
  exact (by decide : ¬Nat.Prime 4) hq

private lemma plus_two (h : Probe q A) : ∃ v, v + A *ᵥ v + A *ᵥ v ≠ 0 := by
  by_contra! he
  have ha : (2 : ℤ_[p]) • A = -(1 : Mat ℤ_[p]) := by
    apply ext_of_mulVec_single
    intro i
    rw [smul_mulVec,neg_mulVec,one_mulVec,two_smul,← add_eq_zero_iff_eq_neg,
      add_comm,← add_assoc,he]
  have ed := congrArg Matrix.det ha
  rw [det_smul,h.det,det_neg,det_one,Fintype.card_fin,neg_sq,one_pow,mul_one] at ed
  have : 2^2 * q.val = 1 := by exact_mod_cast ed
  omega

private lemma both (h : Probe q A) : ∃ v, v + A *ᵥ v + v ≠ 0 ∧ v + A *ᵥ v + A *ᵥ v ≠ 0 := by
  obtain ⟨v,hv⟩ := h.two_plus
  obtain ⟨w,hw⟩ := h.plus_two
  by_cases e : v + A *ᵥ v + A *ᵥ v ≠ 0
  · exact ⟨v,hv,e⟩
  by_cases e' : w + A *ᵥ w + w ≠ 0
  · exact ⟨w,e',hw⟩
  refine ⟨v+w,?_⟩
  rw [mulVec_add,add_add_add_comm v w]
  exact ⟨by rw [add_add_add_comm,not_ne_iff.mp e',add_zero]; exact hv,
    by rw [add_add_add_comm,not_ne_iff.mp e,zero_add]; exact hw⟩

private def drift (A : Mat ℤ_[p]) : Lane p →+ Lane p :=
  let a := (toLin' A).toAddMonoidHom
  a + a.comp a

private lemma regular (h : Probe q A)
    (plus : ∀ v, A *ᵥ v = v → v = 0)
    (minus : ∀ v, A *ᵥ v = -v → v = 0) :
    ∃ v t, v ≠ 0 ∧ t = A *ᵥ v + A *ᵥ (A *ᵥ v) ∧
      A *ᵥ t - t ≠ 0 ∧ t + A *ᵥ t + t ≠ 0 ∧ t + A *ᵥ t + A *ᵥ t ≠ 0 := by
  have pass (v) : A *ᵥ drift A v = drift A (A *ᵥ v) := mulVec_add ..
  have nz {v} (hv : v ≠ 0) : drift A v ≠ 0 :=
    fun e => h.output_ne hv (minus _ (by rw [← add_eq_zero_iff_eq_neg,add_comm]; exact e))
  obtain ⟨v,h₁,h₂⟩ := h.both
  have hv : v ≠ 0 := fun e => h₁ (by rw [e,mulVec_zero,add_zero,add_zero])
  refine ⟨v,drift A v,hv,rfl,sub_ne_zero.mpr (fun e => nz hv (plus _ e)), ?_,?_⟩
  · rw [pass, ← map_add, ← map_add]
    exact nz h₁
  · rw [pass, ← map_add, ← map_add]
    exact nz h₂

open Filter
open Island

variable {D : WeierstrassCurve (ZMod q.val)} [D.IsElliptic]
  {K : Type} [Field K] [CharP K q.val] [IsAlgClosed K]
  {G : Type} [AddCommGroup G]

theorem good_trace (h : Probe q A) (m : Mesh p G) (f : G →+ Pt (island D K))
    (hf : ∀ k v, f (m.node k v) = 0 → m.node k v = 0)
    (act : ∀ k v, f (m.node k (A *ᵥ v)) = fr D K (f (m.node k v))) :
    A.trace = echo D := by
  let u k := f.comp (m.node k)
  change ∀ k v, u k (A *ᵥ v) = fr D K (u k v) at act
  have sep {v} (hv : v ≠ 0) : ∀ᶠ k in atTop, u k v ≠ 0 := by
    filter_upwards [m.eventually_ne hv] with k hk e
    exact hk (hf k v e)
  have crash (v) (hv : (Set.range (fun k => u k v)).Finite) : v = 0 :=
    m.zero_of_frequently (Eventually.of_forall
      (fun k => hf k v (m.finite_thread_zero f v hv k))).frequently
  have hp (v) (e : A *ᵥ v = v) : v = 0 := by
    refine crash v ((plus_finite D K).subset ?_)
    rintro _ ⟨k,rfl⟩
    change fr D K (u k v) = u k v
    rw [← act,e]
  have hn (v) (e : A *ᵥ v = -v) : v = 0 := by
    refine crash v ((minus_finite D K).subset ?_)
    rintro _ ⟨k,rfl⟩
    change fr D K (u k v) = -u k v
    rw [← act,e,map_neg]
  obtain ⟨v,t,hv,ht,ha,hb,hc⟩ := h.regular hp hn
  apply h.trace hv
  rw [Int.cast_smul_eq_zsmul,Nat.cast_smul_eq_nsmul]
  apply smul_right_injective _ (by decide : (2:ℕ) ≠ 0)
  dsimp only
  rw [smul_zero]
  apply m.zero_of_frequently
  apply Eventually.frequently
  filter_upwards [sep ha,sep hb,sep hc] with k a b c
  apply hf
  change u k _ = 0
  rw [map_nsmul,map_add,map_sub,map_zsmul,map_nsmul,act,act]
  apply characteristic (T := u k t)
  · rw [ht,map_add, act k (A *ᵥ v),act]
  · rwa [map_sub,act,Ne,sub_eq_zero] at a
  · rwa [map_add,map_add,act] at b
  · rwa [map_add,map_add,act] at c

end Probe
end OAI.NumberTheory.RankCircuits.XL.Reef
