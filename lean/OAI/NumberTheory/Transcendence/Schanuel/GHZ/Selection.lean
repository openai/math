module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.GaugeExistence
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Ridges
import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Series

/-!
# High probability template selection

Combine axial tests, an endpoint control, preservation of ridge
geometry and the templates in cells, for high-mass tests on samples.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ

namespace Width

open Presentation Places Tensor Tensor.Flat Circuit Filter Figure

variable [Sound] [Frames] [HasCellAction]
variable {ι : Type} {s : Season ι} {X Y : ThermalReg s.thermalScale}

section
variable {m : Model s}

omit [HasCellAction] in
private lemma endpoint_perm (ok : m.OK)
    (hX : X.Warm) (hY : Y.Warm) (c : ∀ i, Config (X i))
    (e : ∀ i, X i × Y i ≃ X i × Y i) (he : ∀ i p, (e i p).1 = p.1) :
    let p := (signed hX c 0 1).prod (Figure.wire hY 0)
    (p.relabel e).pt m = p.pt m := by
  intro p
  apply ShiftedLattice.Component.val_injective
  rw [Figure.val_pt _ _ ok, Figure.val_pt _ _ ok]
  refine (Series.lat_relabel (Y := X ◇ Y) m p.toSeries e).trans ?_
  exact fixed_endpoint (m := m) (X := X) (Y := Y)
    (perm_unitary m (X := X ◇ Y) e) (perm_control m e he) c zero_le_one (.inl rfl)

variable [Basic m]

lemma control (ok : m.OK) : Control m := by
  intro X hX c e he
  let p := (signed hX c 0 1).prod (Figure.wire hX 0)
  let w (i) : X i × X i ≃ X i × X i := .prodComm ..
  have west' : (west hX c 0 0 0 1).pt m = (p.relabel (Y := X ◇ X) w).pt m :=
    (Basic.prod_congr (Basic.pt_signed_diag hX _ _) rfl).trans (Basic.pt_swap ..).symm
  let f i := ((w i).trans (e i)).trans (w i)
  have fixed : (p.relabel f).pt m = p.pt m :=
    endpoint_perm ok hX hX c f (fun i p => he i p.swap)
  rw [Basic.relabel_congr west', west']
  refine Eq.trans ?_ (Basic.relabel_congr (Y := X ◇ X) fixed w)
  rw [Basic.pt_relabel_trans, Basic.pt_relabel_trans]
  rfl

lemma val_wire (r : Ridge m) (ok : m.OK) (hX : X.Warm) (a : ℝ) :
    (shape r X a a).val = (Rep.wire m.W (m.post X) _ (mildPos m.W a)).lat := by
  rw [Cell.val, ← pt_shape_wire r hX, Figure.val_pt _ _ ok]
  exact Series.lat_wire m (X := X) a

lemma unitary (r : Ridge m) (ok : m.OK) (hX : X.Warm) (a : ℝ)
    (g : m.post X ⇝ m.post X)
    (he : ∀ j, (g.mat j).conjTranspose * g.mat j = 1) :
    run g (shape r X a a) = shape r X a a := by
  apply Cell.ext
  rw [Cell.run_val, val_wire r ok hX]
  exact fixed_wire he _

end

variable {v : Profile}

def ghzSystem (ht : v.Tight) (hc : PeriodRelations.Score.Conic v) (a : Batch s v)
    [Basic (s.warm a)] (ok : (s.warm a).OK) (r : Ridge (s.warm a)) :
    System (s.warm a).W where
  ghz := shape r
  ghz_zero := shape_zero r
  val_wire := val_wire r ok
  balanced_ghz := balanced r
  pack_ghz := pack_shape r
  dist_ghz_sq hX b t b' t' _ _ := dist_shape_sq r hX b t b' t'
  run_ghz := run_shape r
  ghz_ctrl := ghz_ctrl r ok
  ghz_unitary g he hX b := unitary r ok hX b g he
  unit_ctrl hX hY _ _ _ ha hb g := unit_ctrl r ok hX hY ha hb (g := g)
  call_decay hX b t b' t' _ _ := shape_decay r hX b t b' t'
  shear_chord := shear_chord r
  sampled := ⟨v, ht, hc, fun i => ⟨a i, rfl⟩⟩

end Width

open Width Presentation Places

theorem Select.of_estimates [Sound] [Frames] [HasCellAction] [MetricLaw]
    (test : TestWidths) (inst : GaugeExistence) : Select := by
  intro v ht hc
  by_cases h : ∃ μ, Source v μ
  · obtain ⟨⟨g⟩, ok⟩ := inst ht hc h
    obtain ⟨p⟩ := test g
    refine ⟨⟨p.good, fun _ => p.mass, ?_⟩⟩
    rintro ι ⟨pace, t, price, side, le⟩ he
    change t = pace.eps at he
    subst t
    dsimp only
    intro a he
    have hp : price = fun i => (a i).P := funext he
    subst price
    let s : Season ι := ⟨pace, side⟩
    intro hg
    have := g.basic_cold s
    have := g.basic_warm s a
    have r := MetricLaw.warm (g.ridge s) (g.contracts s a) (p.axial s a hg) (control (ok s a))
    exact fun _ _ => ⟨ghzSystem (s := s) ht hc a (ok s a) r⟩
  · refine ⟨⟨fun _ => ∅, fun hμ => (h ⟨_, hμ⟩).elim, fun _ _ _ _ hg => ?_⟩⟩
    obtain ⟨i, hi⟩ := hg.exists
    exact hi.elim

end OAI.NumberTheory.Transcendence.Schanuel.GHZ
