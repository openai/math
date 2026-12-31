module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.PanelFace

/-! # Time-zero vanishing -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type} {Y : Deck O σ}
    {s : Y.special.gd.Pixel} {d : ℕ} {H : Hasse s d}

namespace Pane

noncomputable def clock (p : Pane Y.space) : p.A := Y.timeSec.eval p.x

lemma clock_eq (p : Pane Y.space) {B} (f : p.A ⟶ B) :
    f p.clock = Y.timeSec.eval (Y.space.map f p.x) := Y.timeSec.naturality f rfl

lemma dry (v : Y.Firm d) (p : Pane Y.space) (q : PrimeSpectrum p.A) :
    point p.x q ∈ Set.range (ptMap Y.spIncl) ↔ p.clock ∈ q.asIdeal := by
  rw [v.range, ←point_toResidue,Y.timeSec.zeroSet_field,←p.clock_eq]
  exact (show p.clock ∈ (primeMap (toResidue q) ⊥).asIdeal ↔ _ by rw [primeMap_toResidue])

lemma closed_clock (p : Pane Y.space) :
    IsClosed {r : PrimeSpectrum p.A | p.clock ∈ r.asIdeal} := by
  convert (PrimeSpectrum.basicOpen p.clock).isOpen.isClosed_compl using 1
  ext r
  exact not_not.symm

variable [ChartDimAPI R.k] (v : Y.Firm d) (p : Pane Y.space)

include v in
lemma coheight (q : PrimeSpectrum p.A) {z} (e : ptMap Y.spIncl z = point p.x q) :
    Order.coheight q = dimCl z := by
  rw [p.height v.charted, ← e]
  exact v.sp.dimCl_immersion v.charted (ChartDimAPI.closed_immersion v.closed) _

include v in
lemma pure : PureDim (Spec p.A) (O.count d + 1) := by
  intro q h
  rw [←p.chart.charted.dimCl_etale v.charted p.chart.etale]
  exact v.pure _ ((p.chart.charted.min_etale v.charted p.chart.etale q).mpr h)

end Pane

namespace Face

variable [NeZero O.level] (P : H.Proper (S.overhead O.level))

omit [NeZero O.level] in
lemma step_values (v : Y.Firm d) (P : H.Proper (S.overhead O.level))
    (p : Face H) {z} (x : p.A ⟶ R.home) (e : p.point x = Y.spIncl.app z)
    {j} (hj : j ≤ d) (hz : Space.point z ⊥ ∈ (H.step j).set) :
    x p.clock = 0 ∧ ∀ i, x (p.wire.head hj i) = 0 := by
  refine ⟨(p.dry v (pin x)).mp ⟨Space.point z ⊥,?_⟩,fun i =>
    (p.wire.cut P e (GD.Pixel.le_iff.mp (H.sub j) hz) hj).mp hz _ i.isLt⟩
  rw [ptMap_point,←e]
  exact point_map ..

include P

lemma trim [ChartDimAPI R.k] (v : Y.Firm d)
    (p : Face H) (q : PrimeSpectrum p.A) {j} (hj : j ≤ d) :
    ∃ w : H.Wire Y.spIncl p.x, CapAt q
      (cutBy {r | p.clock ∈ r.asIdeal} (w.head hj)) (O.count d - j) := by
  have := p.noeth
  refine p.wire.adjust P (fun _ => closed_step v _) ?_ (Nat.le_add_left ..) ?_ ?_ hj
  · exact p.closed_clock
  · intro r m _
    obtain ⟨z,e⟩ := (p.dry v r).mpr m
    rw [p.coheight v r e]
    exact v.gravity z
  · intro r _ _ i z hz e
    rw [p.coheight v r e]
    exact v.step_dim P i.isLt hz

end Face
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
