module

public import OAI.NumberTheory.Langlands.CostWindow
public import OAI.NumberTheory.Langlands.RankUL

@[expose] public section

namespace OAI.NumberTheory.Langlands.RankUL

open Filter Topology

variable {C : Ac} {I : Type} {U : UFrame I} {S : I → RankPP C ℝ} {T : RankPP C ℝ}
  (Q : RankPP.UL U S T)

/-- Window ultraproduct: target ultraproduct intertwining specialization. -/
structure WindowUL (W : ∀ i, (S i).Window) (V : T.Window) extends
    RankUL U (fun i => (W i).dst.len) V.dst where
  cls_sp {X} (p : ∀ i, (S i).pred X) :
    cls (fun i => (W i).sp (p i)) = V.sp (Q.cls p)
  tendsto_scale : Tendsto (fun i => (W i).scale) U.f (𝓝 V.scale)

namespace WindowUL

variable {Q} {W : ∀ i, (S i).Window} {V : T.Window}

/-- Gap ultralimit. -/
theorem tendsto_wgap (h : Q.WindowUL W V) {X} (p q : ∀ i, (S i).pred X) :
    Tendsto (fun i => (W i).gap (p i) (q i)) U.f (𝓝 (V.gap (Q.cls p) (Q.cls q))) := by
  unfold RankPP.Window.gap
  rw [← h.cls_sp, ← h.cls_sp]
  exact h.tendsto_gap _ _

theorem tendsto_bonus (h : Q.WindowUL W V) {X} (p q : ∀ i, (S i).pred X) :
    Tendsto (fun i => (W i).bonus (p i) (q i)) U.f (𝓝 (V.bonus (Q.cls p) (Q.cls q))) := by
  unfold RankPP.Window.bonus
  rw [← Q.cls_inf, ← h.cls_sp, ← h.cls_sp, ← h.cls_sp, ← h.cls_inf]
  exact (h.tendsto_len _).sub (h.tendsto_len _)


theorem depth {W₁ W₂ : ∀ i, (S i).Window} {V₁ V₂ : T.Window}
    (h₁ : Q.WindowUL W₁ V₁) (h₂ : Q.WindowUL W₂ V₂) (h : Q.WindowUL W V)
    (d : ∀ᶠ i in U.f, (W₁ i).Depth (W₂ i) (W i)) :
    V₁.Depth V₂ V := by
  intro X a b c
  obtain ⟨p, rfl⟩ := Q.surj a
  obtain ⟨q, rfl⟩ := Q.surj b
  obtain ⟨r, rfl⟩ := Q.surj c
  rw [← Q.cls_sup, ← Q.cls_sup]
  exact le_of_tendsto_of_tendsto (h.tendsto_wgap _ _)
    ((h₁.tendsto_wgap _ _).add (h₂.tendsto_wgap _ _))
    (d.mono fun i hi => hi (p i) (q i) (r i))

end WindowUL
end OAI.NumberTheory.Langlands.RankUL
