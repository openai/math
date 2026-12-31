module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BackdropAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FollowsMap
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MotionBounds.JetLift
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TubeAPI

/-!
# Short-background consequences

For a fixed positive depth `δ`, once legs are short, paths following
the background through `δ` have useful properties; one also can
lift truncated data matched through `2δ`.

The general motion estimates are more flexible and apply on any
path, charging its size instead of a background-specific bound.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Backdrop

open AlgebraicGeometry.Langlands

open Scene Shape

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {D : CFF.FunctionField R.k} {T U : Finset D.Places}
  {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

/-- Path results work through depth `δ`; lift when matched through `2δ`. -/
def Ready (b : Backdrop S D T) (Γ : CFF.Frame F.K U A) (h : T ⊆ U) (δ : ℝ) : Prop :=
  0 < δ ∧ ∃ c r, MotionBounds S c ∧ (3 + 2*c)*r ≤ δ ∧
    ∀ {u}, b.Reading Γ h u → u.Size r

lemma short_ready [ReadingAPI] [MotionAPI]
    (F : FieldOver R.toGround) (b : Backdrop S D T) {δ} (hδ : 0 < δ) :
    ∃ r > (0 : ℝ), ∀ {U} (h : T ⊆ U)
      {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
      [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
      (Γ : CFF.Frame F.K U A), LegsBound Γ T r → b.Ready Γ h δ := by
  obtain ⟨c,hc⟩ := MotionAPI.bounds S
  have := hc.pos
  obtain ⟨k,hk,l⟩ := ReadingAPI.bound F b
  let r := δ / (3 + 2*c) / k
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r, hr, ?_⟩
  intro _ h _ _ _ _ _ _ _ Γ hΓ
  refine ⟨hδ, c, k*r, hc, ?_, fun k => l h Γ hr.le hΓ k⟩
  unfold r
  exact le_of_eq (by field_simp)

namespace Ready

variable {b : Backdrop S D T} {Γ : CFF.Frame F.K U A} {h : T ⊆ U}
  {δ} (hr : b.Ready Γ h δ) {C : Scene S F}

include hr

lemma pos : 0 < δ := hr.1

private lemma shadow' {x : (residual S F).Path A} (hx : b.Reading Γ h x.tune)
    {u : C.MerTune (F.perf A)} (hu : u.Follows b Γ h δ) :
    ∃ y : C.Path A, x.Shadows y (δ/2) ∧ y.tune = u := by
  obtain ⟨hδ,c,r,hc,p,size⟩ := hr
  exact hc.shadow (size hx) (half_pos hδ)
    ((hu.agrees hx).symm.mono (by linarith [(size hx).nonneg]))

lemma shadow {x : (residual S F).Path A} (hx : b.Reading Γ h x.tune)
    {y : C.Path A} (hy : y.Follows b Γ h δ) :
    x.Shadows y (δ/2) := by
  obtain ⟨y',hy',e⟩ := hr.shadow' hx hy
  rwa [← Scene.Path.ext e]

variable [ReadingAPI]

lemma path {u : C.MerTune (F.perf A)} (hu : u.Follows b Γ h δ) :
    ∃ y : C.Path A, y.tune = u := by
  obtain ⟨_, hx, -⟩ := ReadingAPI.path b Γ h
  exact (hr.shadow' hx hu).imp fun _ => And.right

lemma voltage {x : C.Path A} (hx : x.Follows b Γ h δ) (i z) :
    x.voltage i z = Γ.slope (fun w => (b.order i w : ℝ)) (Berk.pt z) := by
  obtain ⟨y,hy,-,hv⟩ := ReadingAPI.path b Γ h
  rw [← (hr.shadow hy hx).voltage]
  exact hv ..

lemma collar [TubeAPI] {x : C.Path A} (hx : x.Follows b Γ h δ) (z) :
    ∃ v : C.Tune F.osc, v.toFramed.strings = x.strings z ∧
      v.mer.Agrees (b.localTune (Γ.branch z)).mer (δ/2) := by
  obtain ⟨y,hy,loc,-⟩ := ReadingAPI.path b Γ h
  have hh := hr.shadow hy hx
  exact TubeAPI.relay _ (half_pos hr.pos) hh.agrees.tagsNear (by rw [← loc]; exact hh.crossNear z)

lemma lift [JetLiftAPI] {u₀} (hx : b.Reading Γ h u₀)
    {m : ℕ∞} {j : S.Matrices ((F.perf A).MerJet m)}
    (hj : Matrices.JetAgrees _ j (u₀.jet m) (2*δ))
    {z : A →ₐ[F.K] F.K} {u : C.MerTune F.osc} (hu : u.Agrees (u₀.map (F.eval z)) (2*δ))
    (he : Matrices.map ((F.eval z).merJet m) j = u.jet m) :
    ∃ y : C.Path A, y.Follows b Γ h δ ∧ y.tune.jet m = j ∧ y.evalTune z = u := by
  obtain ⟨hδ,c,r,hc,p,size⟩ := hr
  obtain ⟨x,hx',-⟩ := ReadingAPI.path b Γ h
  obtain rfl := hx.unique hx'
  obtain ⟨y,hy,k⟩ := hc.lift hδ (by linarith) (size hx) hj hu.symm he
  exact ⟨y,⟨_,hx,hy.agrees.symm⟩,k⟩

end Ready

lemma ready_harbor [ReadingAPI] [HarborAPI]
    (F : FieldOver R.toGround) (b : Backdrop S D T)
    {m} (hb : b.Bounded m) (w₀ : D.Places) (hw : w₀ ∉ T) :
    ∃ T', ∃ h' : T ⊆ T', w₀ ∉ T' ∧
    ∃ c > (0 : ℝ), ∀ {U} (h : T' ⊆ U)
      {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
      [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
      (Γ : CFF.Frame F.K U A) {r}, 0 ≤ r → LegsBound Γ T' r →
      ∀ {δ}, b.Ready Γ (h'.trans h) δ →
      ∀ {C : Scene S F} {y : C.Path A}, y.Follows b Γ (h'.trans h) δ →
        y.Harbor (c*r) (dockBound R m) := by
  obtain ⟨T',h',hw',c,hc,l⟩ := HarborAPI.dock F b hb w₀ hw
  refine ⟨T', h', hw', c, hc, ?_⟩
  intro U h A _ _ _ _ _ _ Γ r hr hΓ δ p C y hy
  obtain ⟨_, hx,-⟩ := ReadingAPI.path b Γ (h'.trans h)
  exact (p.shadow hx hy).harbor (l h Γ hr hΓ hx)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Backdrop
