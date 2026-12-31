module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Border
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Face
public import OAI.NumberTheory.Langlands.Curtain

/-! The hot tails and resolution on X. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Stereo Stand

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F : Face} {m : S.Records}
    [Serre.Available.{0}]

private theorem tail {b : Tide.Bay F} (mem : b.hub ∈ F) (nn : 0 ≤ b.bound)
    {a : Qty} (sa : F.supports a) :
    (test x U F m).Tail (fun q => spread b (a + q.val.tag.width)) := by
  refine ⟨fun c => b.bound - a c,fun q h => ?_⟩
  let w := a + q.val.tag.width
  have s : F.supports w := sa.add q.ok.approaches.supports
  have k (c) (m : c ∈ F) : b.bound < w c := by
    have j : 0 < (q.val.tag.width c : ℝ) - (b.bound - a c) := h ⟨_,m⟩
    dsimp [w]; rw [Rat.cast_add]; linarith
  have p (c) (m : c ∈ F) : 0 < w c := Rat.cast_pos.mp (nn.trans_lt (k _ m))
  refine ⟨⟨⟨s, fun c => ?_, ?_⟩, k _ mem⟩, p⟩
  · by_cases m : c ∈ F
    · exact (p _ m).le
    · exact (s _ m).ge
  · intro r hr
    obtain ⟨⟨r,i⟩,m,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨i,p _ m⟩


section
variable {t : Twin} {h : Perch x U t.fx t.fy m} {M : Type}
    {σ : Tide.Strait t} {c : Trolley h M} {p : x.Buttons} {s : ℕ → ℕ}
    (k : Market p s σ c)

include k

theorem Market.tailX (v) : h.tX.Tail (c.HotX v) := by
  have g : h.hedgeX.Grown v.grain := v.2
  unfold Trolley.HotX
  rw [k.lx]
  exact tail k.sound.left k.sound.nonneg g.width.supports

theorem Market.tailY : h.tY.Tail c.HotY := by
  unfold Trolley.HotY
  rw [k.ly]
  exact tail k.sound.right k.sound.nonneg k.eligible.width.supports

theorem Market.sill [RoofLaw]
    (hh : Shuttle.Hinged h.hedgeX (x.viewer m)) (r : h.tX.Resolves) :
    (sill c).Valid := by
  refine ⟨?_,h.tX.high, fun a ha => (r a ha).curtain,k.tailX⟩
  intro v w f ne u
  obtain ⟨e,_⟩ := (hh.split f).resolve_left ne
  exact k.hot_add (seed_le e) le_rfl

end
end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
