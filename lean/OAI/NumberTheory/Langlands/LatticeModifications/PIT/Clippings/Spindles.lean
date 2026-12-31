module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Greenery
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Equivalent
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-! # Clipping resolutions also for a palette -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open _root_.CategoryTheory DG Filter

namespace Clippings

variable {I L : Type} {W : UFrame L} {H : L → Type}
  {M : Machine I} {p : ∀ i, H i → I} {c : Clippings W M p}

/-- Slow parameter from any outer projection. -/
theorem Valid.slack [W.CI] (v : c.Valid) (proj : I → L)
    (h : ∀ᶠ i in W.f, ∀ᶠ j in (c.row i).st.U.f, proj (p i j) = i) :
    c.Slack := by
  intro N T
  obtain ⟨m,t,f⟩ := W.diagonal fun b => (v.ae _).mp (tendsto_atTop.mp T b)
  refine ⟨fun i => m (proj i), tendsto_atTop.mpr fun b => (v.ae _).mpr ?_,
    (v.ae _).mpr ?_,?_⟩
  · filter_upwards [tendsto_atTop.mp t b,h] with i d e using
      e.mono fun _ j => j.symm ▸ d
  · filter_upwards [f,h] with i d e
    filter_upwards [d _ le_rfl,e] with j d e
    rwa [e]
  · exact h.mono fun i e => ⟨_,e.mono fun _ => congrArg m⟩

theorem Valid.slack_bij [W.CI] (v : c.Valid)
    (h : Function.Bijective (fun a : Sigma H => p a.1 a.2)) : c.Slack := by
  let e := Equiv.ofBijective _ h
  exact v.slack (fun i => (e.symm i).1) (.of_forall fun _ => .of_forall fun _ =>
    congrArg Sigma.fst (e.symm_apply_apply ⟨_,_⟩))


variable {C : Type} [Category.{0} C] [Preadditive C]

theorem plant {X : c.flat.grove.graph.Rep C} (h : c.flat.grove.Plants X) :
    c.grove.Plants (X.pre c.erase) where
  same x y := h.same (c.erase.map x) (c.erase.map y)
  id x := h.id (c.erase.map x)
  seq x y z := h.seq (c.erase.map x) (c.erase.map y) (c.erase.map z)
  sums x y := h.sums (fun i => c.erase.map (x i)) (c.erase.map y)

/-- Resolve on clip representatives still. -/
theorem Valid.resolve_equivalent (v : c.Valid) (l : c.Slack) {A : Graph}
    {u : A.Map c.grove.graph} (e : c.grove.Equivalent u)
    {D : Type} [AddCommGroup D] {eff : D → Prop}
    {X : (c.flat.grove.seeds eff).Rep C} (w : c.flat.grove.Green X) :
    X.Resolves ((u.comp c.erase).box (.id _)) :=
  let s := Grove.Green.solvent w
  Graph.Rep.resolves_box w.quiet <|
    (v.shelters l s).resolves.trans (e.resolves (plant s.plants))

end Clippings
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
