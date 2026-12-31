module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Face
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Lumina
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Aura
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.ScannerMove

/-! A countably supported ray of year evaluations. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Filter Stand Lab

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F : Face} {m : S.Records}
    [Serre.Available.{0}]
    {D : Gleaner x U m}

/-- A countably supported scanner, eventually seeing any tail of packets. -/
def Ray (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records) (D : Gleaner x U m) :=
  ∃ l, (aerial x U F m D l).Good ∧ l ≤ (test x U F m).high ∧ ∃ s ∈ l, Set.Countable s

abbrev autoStencil (F : Face) : Stencil Unit F := ⟨0,fun _ => 1⟩

omit [Serre.Available] in
private theorem pos : F.cone.Pos (qr 1) := fun _ => Rat.cast_pos.mpr one_pos

section

variable {d : Unit → ℕ} (p : (test x U F m).Pencil d (autoStencil F))

private abbrev f (t : Unit → ℚ) := p.f.obj (Probe.bundle d t)

private theorem label (t) : (test x U F m).label (f p t) = t () • 1 := by
  unfold f; rw [p.label]; simp [Stencil.label, Stencil.mat, Euler.columns_apply]

private theorem high : Tendsto (f p) atTop (test x U F m).high := by
  rintro _ ⟨v,h⟩
  have b : Tendsto (fun t : Unit → ℚ => (t () : ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun r => ?_
    obtain ⟨a,ha⟩ := exists_rat_gt r
    exact (eventually_ge_atTop (fun _ => a)).mono fun _ k => ha.le.trans (Rat.cast_le.mpr (k ()))

  apply (b.eventually (F.cone.ray_eventually_above pos v)).mono
  intro t k
  apply h (f p t)
  rw [label, map_smul, ← Rat.cast_smul_eq_qsmul ℝ]
  exact k

end

variable {b : ℕ} (r : (test x U F m).Rich b)
include r

theorem ray (n : Stand.Lit x U F m D) : Ray x U F m D := by
  obtain ⟨d,_,p⟩ := r.pencil (autoStencil F) (fun _ => pos)
  obtain ⟨p⟩ := p
  have a := n.scan p ⟨fun _ _ => zero_le_one,fun _ => ⟨(),one_pos⟩⟩
  refine ⟨atTop.map (f p),?_, high p,_,range_mem_map,Set.countable_range _⟩
  exact a.move _ _ _ tendsto_map (Eventually.of_forall fun _ => ⟨Iso.refl _⟩)

theorem flint {hot} (h : (test x U F m).Tail hot) :
    Flint (test x U F m) hot := by
  obtain ⟨d,_,⟨p⟩⟩ := r.pencil (autoStencil F) (fun _ => pos)
  refine ⟨1,pos,?_⟩
  have u : Tendsto (fun q : ℚ => fun _ : Unit => q) atTop atTop :=
    tendsto_atTop.2 fun a => (eventually_ge_atTop (a ())).mono fun _ b _ => b
  exact (u.eventually ((high p).eventually h)).mono fun _ a =>
    ⟨_,p.rank _,label p _,a⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
