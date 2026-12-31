module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Stock

/-!
# Slow refinement calculus
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


open Filter

namespace Forge.Slow

variable {I : Type} {U : UFrame I} {P Q : (I → ℕ) → Prop}

theorem «exists» (h : Slow U P) : ∃ k, Tendsto k U.f atTop ∧ P k :=
  let ⟨k,t,w⟩ := h
  ⟨k,t,w _ t (.of_forall fun _ => le_rfl)⟩

theorem below {n} (t : Tendsto n U.f atTop) : Slow U fun k => k ≤ᶠ[U.f] n :=
  ⟨_,t,fun _ _ => id⟩

theorem mono (h : Slow U P) (f : ∀ k, Tendsto k U.f atTop → P k → Q k) : Slow U Q :=
  let ⟨_,t,w⟩ := h
  ⟨_,t,fun k t e => f _ t (w k t e)⟩

theorem and (h : Slow U P) (g : Slow U Q) : Slow U fun k => P k ∧ Q k := by
  obtain ⟨m,t,w⟩ := h
  obtain ⟨n,u,x⟩ := g
  have a : Tendsto (fun i => min (m i) (n i)) U.f atTop :=
    tendsto_atTop.mpr fun b =>
      ((t.eventually (eventually_ge_atTop b)).and (u.eventually (eventually_ge_atTop b))).mono
        fun _ h => le_min h.1 h.2
  exact ⟨_,a,fun k t f => ⟨w k t (f.mono fun _ e => e.trans (min_le_left ..)),
    x k t (f.mono fun _ e => e.trans (min_le_right ..))⟩⟩

end Forge.Slow

open Supply

namespace Forge

variable {I D ι : Type} {M : Machine I}
variable {p : Forge M} {P : I → LoomPlan}


theorem ready_slow {s : Station I} {g : Guard M} {r}
    (plan : LoomPlan.Sound P s r)
    (xs : s.F.supports p.x) (xp : 0 ≤ p.x) (stock : p.Stocks s g) (t) :
    Slow s.U fun k => p.Ready s g r (p.pack P t s.F g k) :=
  ((Slow.below (grows_max plan p)).and (stock _ (footprint_reserve plan p t))).mono
    fun _ g h => ready_pack plan xs xp g h.1 h.2

theorem deploy_slow [AddCommGroup D] {θ} {e : Edict M D ι}
    (plan : LoomPlan.Sound P e.st e.roles)
    (stock : p.Stocks e.st e.guard)
    (back : p.Backs θ e)
    (t) :
    Slow e.st.U fun k => p.Deploy θ e (p.pack P t e.st.F e.guard k) :=
  ((ready_slow plan back.axis.supports back.axis.nonneg stock t).and
    (back.licenses (footprint_reserve plan p t))).mono fun _ _ h => ⟨h.1,back.axis,h.2⟩

end Forge

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
