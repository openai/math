module

public import OAI.NumberTheory.Langlands.Recording.Console.Cue
public import OAI.NumberTheory.Langlands.Recording.Console.Inverse

/-! Solving endomorphic cues by two calls for inner inverses. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

namespace Cue

variable {I : Type} {C : Ac.{0}} [Tensor C]
    {A : Room I C}

/-- Projector to the feasible witnesses. -/
def Gate (g r : A.End) : Prop := r ≫ₛ g = 0 ∧ ∃ h, A.id = r + g ≫ₛ h

theorem Gate.patch {g r : A.End} (l : Gate g r) {W B} (a : Plug A W B) :
    Gate (a.patch a g) (a.patch a r) := by
  obtain ⟨v,h,k⟩ := l
  exact ⟨by rw [Plug.patch_chain,v,Plug.patch_zero],a.patch a h,
    by rw [Plug.patch_chain, ← a.patch_add a, ← k,a.patch_id]⟩

theorem Gate.response (u : Cue A A A) {r t} (l : Gate u.g r)
    (h : (r ≫ₛ u.p) ≫ₛ t ≫ₛ (r ≫ₛ u.p) = r ≫ₛ u.p) :
    u.Response A.id (t ≫ₛ r) := by
  obtain ⟨g,b,k⟩ := l
  refine ⟨by rw [assoc,g,chain_zero],b ≫ₛ (u.p - u.p ≫ₛ (t ≫ₛ r) ≫ₛ u.p), ?_⟩
  let f := u.p - u.p ≫ₛ (t ≫ₛ r) ≫ₛ u.p
  have z : r ≫ₛ f = 0 := by
    unfold f
    rw [chain_sub, ← assoc r,assoc (t) _ _,h,sub_self]
  have v : f = u.g ≫ₛ b ≫ₛ f := calc
    _ = A.id ≫ₛ f := by simp
    _ = _ := by rw [k,add_chain,z,zero_add,assoc]
  rw [chain_id]
  exact sub_eq_iff_eq_add'.mp v

theorem after_gate [HasMixer] (L : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ w > 0, ∀ {I : Type} {C : Ac.{0}} [Tensor C] [Abel C] [Measured C]
      [TensorMeasured C] [QLinear C] [Flex C]
      {m : Motion I C} {δ : ℝ} {A},
      Play m L δ A → δ ≤ w → ∀ (u : Cue A A A) {r}, Gate u.g r →
        m.shear _ r ≤ w → m.shear _ u.p ≤ w → m.shear _ u.q ≤ w →
        ∃ (W B : Room I C) (a : Plug A W B), W.Pos ∧ (u.patch a a a).Star m ε := by
  obtain ⟨v,p,cheap⟩ := attenuate he 528
  obtain ⟨w,k,g⟩ := inner L p
  refine ⟨min v (w/32),lt_min p (by positivity),?_⟩
  intro I C _ _ _ _ _ _ m δ A z l u r gate cr cp cq
  obtain ⟨r1,r2⟩ := le_min_iff.mp cr
  obtain ⟨p1,p2⟩ := le_min_iff.mp cp
  have t0 := z.pay r2 p2
  obtain ⟨W,B,a,s,t,ct,it⟩ := g z ((le_min_iff.mp l).2.trans (by linarith only [k]))
    (d := r ≫ₛ u.p) (t0.trans_eq (by ring))
  have b (f) (c : m.shear A f ≤ v) :
      m.shear _ ((t ≫ₛ a.patch a r) ≫ₛ a.patch a f) ≤ ε := by
    have z' := z.patch a s
    rw [assoc,Plug.patch_chain]
    refine (z'.pay ct ((z.patch_shear a s _).trans_le (z.pay r1 c))).trans ?_
    linarith only [cheap]
  rw [← a.patch_chain a a] at it
  exact ⟨W,B,a,s,t ≫ₛ a.patch a r,
    Gate.response _ (gate.patch a) it,b _ p1,b _ (le_min_iff.mp cq).1⟩

theorem double [HasMixer] (L : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ w > 0, ∀ {I : Type} {C : Ac.{0}} [Tensor C] [Abel C] [Measured C]
      [TensorMeasured C] [QLinear C] [Flex C]
      {m : Motion I C} {δ : ℝ} {A},
      Play m L δ A → δ ≤ w → ∀ (u : Cue A A A),
        m.shear _ u.g ≤ w → m.shear _ u.p ≤ w → m.shear _ u.q ≤ w →
        ∃ (W B : Room I C) (a : Plug A W B), W.Pos ∧ (u.patch a a a).Star m ε := by
  obtain ⟨b,k,h⟩ := after_gate L he
  have p : 0 < b/32 := by positivity
  have le : b/32 ≤ b := by linarith only [k]
  obtain ⟨w,s,x⟩ := inner L p
  refine ⟨min w (b/32),lt_min s p, ?_⟩
  intro I C _ _ _ _ _ _ m δ A z l u cg cp cq
  obtain ⟨W,B,a,r,t,ct,it⟩ := x z (le_min_iff.mp l).1 (le_min_iff.mp cg).1
  let g := a.patch a u.g
  have z' := z.patch a r
  have gate : Gate g (B.id - g ≫ₛ t) :=
    ⟨by rw [sub_chain,id_chain,assoc,it,sub_self], t, by simp⟩
  have cost : m.shear _ (B.id - g ≫ₛ t) ≤ b := by
    refine (z'.sub ..).trans ?_
    rw [z'.left (Local.id _),zero_add]
    exact (z'.pay ((z.patch_shear a r _).trans_le (le_min_iff.mp cg).2) ct).trans_eq (by ring)
  obtain ⟨V,D,d,v,e⟩ := h z' ((le_min_iff.mp l).2.trans le) (u.patch a a a) gate cost
    ((z.patch_shear a r _).trans_le ((le_min_iff.mp cp).2.trans le))
    ((z.patch_shear a r _).trans_le ((le_min_iff.mp cq).2.trans le))
  rw [patch_patch] at e
  exact ⟨_,_,_,join_pos r v,e⟩

end Cue

end OAI.NumberTheory.Langlands.Recording.Console
