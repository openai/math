module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.SaddleLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw

/-! # Stretching links -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
open _root_.CategoryTheory DG Emission Supply PIT Antennas

open Filter

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m : S.Records} {G : Face} {h : Perch x U F G m} {p : x.Buttons} {s : ℕ → ℕ}
variable {A B : x.Layouts}

omit [Serre.Available] in
private lemma bridge_growth (v : h.ValidAt p s) : x.Growth U h.A h.C where
  roles := .of_forall fun _ => le_rfl
  region := (plus h).le
  common := by
    change ManyRoles U (fun i => (h.A i).rolesTest ∩ (h.A i).rolesTest)
    simp only [Set.inter_self]
    exact v.gx.choose_spec.scenery.rolesTest

private lemma graph_eq (w : x.Growth U A B) :
    (w.includes F m).graph = stretch w F m := by
  unfold Hedge.Includes.graph stretch
  congr 1
  funext i j e
  congr 1
  funext k
  exact (Car.Twin.refl _).clone_eq

variable [EnlargeLaw] [BareLaw]

private lemma linked (w : x.Enlarges U A B p s F m) :
    Linked (x.enlarge U A B .direct F m) (stretch w.toGrowth F m) where
  reach := fun _ hz => (w.points .direct).toPassport.shows
    ((bareLaw K .direct).base.bench w.src)
    ((bareLaw K .direct).base.bench w.tgt)
    hz ⟨hz,rfl⟩
  carries := by
    rw [← graph_eq]
    exact ⟨Graph.Rep.isoPre (w.points .direct).gen.some (row ..)⟩
  width _ := rfl

omit [Serre.Available] in
theorem saddleLaw : SaddleLaw where
  stretch_linked := linked
  plus_enlarges v := ⟨bridge_growth v,v.gx,v.gz⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
