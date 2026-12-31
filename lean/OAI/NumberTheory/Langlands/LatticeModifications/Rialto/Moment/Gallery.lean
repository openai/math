module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment.Knot
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fort
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Refine

/-!
# Gallery on a peak

Extend each horizontal counter by one knob, offering WP access
and still containing the horizontal knobs unchanged.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment

open Wall AG

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]

namespace Gallery

open LinearAlgebra.Langlands

open Lab

def inlet {k : Type} [Field k] : (σ → k) →ₗ[k] (Option σ → k) where
  toFun x := fun i => i.elim 0 x
  map_add' := by intros; ext i; cases i <;> simp
  map_smul' := by intros; ext i; cases i <;> simp

omit [Finite σ] in
lemma inlet_nonneg {x : σ → ℝ} (hx : 0 ≤ x) : 0 ≤ inlet x := by
  intro i; cases i
  · exact le_rfl
  · exact hx _

lemma rx_inlet : rx (inlet (σ := σ)) = inlet := by
  ext1 x
  refine congrFun (dense_qr.equalizer (rx inlet).continuous_of_finiteDimensional
    inlet.continuous_of_finiteDimensional (funext fun y => ?_)) x
  simp
  ext i; cases i <;> simp [inlet]

variable {A : Ordnance S} {f : Fan S}
variable (d : Dial S σ) (t : ℝ) (X : A.PeakBody f)

def knobs : (Option σ → ℝ) →ₗ[ℝ] EPicR X.farm.special.gd where
  toFun y := X.farm.hrz (d.width (y ∘ some)) +
    y none • (t • X.farm.hrz (d.width 1) + X.P.xi)
  map_add' y z := by
    rw [show (y + z) ∘ some = y ∘ some + z ∘ some from rfl]
    simp [add_smul]
    abel
  map_smul' c y := by
    rw [show (c • y) ∘ some = c • (y ∘ some) from rfl]
    simp [mul_smul]

def counter : Counter S (Option σ) :=
  ⟨X.O, X.farm, knobs d t X⟩

section
omit [Finite σ]

lemma counter_L (y) :
    (counter d t X).L y = X.farm.hrz (d.width (y ∘ some)) +
      y none • (t • X.farm.hrz (d.width 1) + X.P.xi) := rfl

lemma counter_inlet (x) :
    (counter d t X).L (inlet x) = X.farm.hrz (d.width x) := by
  rw [counter_L, show inlet x none = 0 from rfl, zero_smul, add_zero]
  rfl

lemma aligned {u} (hu : d.Lifts u) :
    Aligned (counter d t X) (inlet ∘ u) := by
  intro i; rw [Function.comp_apply, counter_inlet, hu]; rfl

def highKnob : Option σ → ℝ :=
  fun i => i.elim 1 (-t • 1)

set_option backward.isDefEq.respectTransparency.types false in
lemma xi :
    (counter d t X).L (highKnob t) = X.P.xi := by
  rw [counter_L]
  simp [show (highKnob t ∘ some) = -t • (1 : σ → ℝ) from rfl,
    show (highKnob (σ := σ) t none) = 1 from rfl]

variable {X}

lemma pull {Y : A.PeakBody f} (b : X.Arrow Y) (x) :
    (counter d t Y).L x =
      EPicR.pull b.transplant.map ((counter d t X).L x) := by
  rw [counter_L, counter_L, map_add, map_smul, map_add, map_smul, b.pull_hrz, b.pull_hrz,
    b.pull_xi]

end

open Filter Topology

/-- Common budget for the extra knob, over a Fort. -/
structure Funds (F : A.Fort f) : Prop where
  nonneg : 0 ≤ t
  horiz (i) {w} : S.ValidWidth w → (F.X i).farm.hrz w ∈ (F.X i).G.weak
  plus (i) : t • (F.X i).farm.hrz (d.width 1) + (F.X i).P.xi ∈ (F.X i).G.weak

variable {d t} {F : A.Fort f}

omit [Finite σ] in
lemma Funds.weak (g : Funds d t F) (hd : d.Valid) (i)
    {y} (hy : 0 ≤ y) : (counter d t (F.X i)).L y ∈ (F.X i).G.weak := by
  rw [counter_L]
  refine (F.X i).G.weak.add_mem ?_ ((F.X i).G.weak.smul_mem (hy _) (g.plus i))
  by_cases ne : y ∘ some = 0
  · simp [ne]
  · exact g.horiz i (hd.valide (fun _ => hy _) ne)

omit [Finite σ] in
lemma Funds.healthy (g : Funds d t F) (solid : F.Solid) (hd : d.Valid) (i) :
    (counter d t (F.X i)).Healthy where
  nonempty := inferInstance
  good := (solid.policy.day i).good
  rows := (solid.policy.day i).rows
  weak := g.weak hd i
  access := by
    have := hd.nonempty
    have hv := hd.valide (x := 1) (fun _ => zero_le_one) one_ne_zero
    obtain ⟨ε, ⟨a, ha⟩, pos, le⟩ :=
      ((solid.width i hv).and (Ioc_mem_nhdsGT zero_lt_one)).exists
    refine ⟨a, ?_⟩
    rw [counter_L, Pi.one_apply, one_smul, show (1 : Option σ → ℝ) ∘ some = 1 from rfl]
    have hz := (F.X i).G.weak.add_mem
      ((F.X i).G.weak.smul_mem pos.le ((F.X i).G.weak.smul_mem g.nonneg (g.horiz i hv)))
      ((F.X i).G.weak.smul_mem (sub_nonneg.mpr le) (g.plus i))
    have := PointedCone.add_mem_algInterior ha hz
    rw [sub_smul, one_smul, smul_add] at this
    change _ - (F.X i).farm.cl a ∈ (F.X i).G.positive
    convert this using 1
    abel

variable {P : Pattern S.Panel} {u : S.Panel → σ → ℝ} {n : ℕ}

private lemma inheritKnot {Q : Counter S σ} {Q' : Counter S (Option σ)}
    {a v} (h : Knot Q P u n a v)
    (healthy : Q'.Healthy) (sees : Q'.M.Sees)
    {r : Q.M.Transplant Q'.M} (ok : r.OK)
    (top : r.fee (VDivR.scalar _) = VDivR.scalar _)
    (cols : ∀ x, Q'.L (inlet x) = EPicR.pull r.map (Q.L x)) :
    ∃ a' v' : Q'.E, Q'.costs.eCost a' = r.fee (Q.costs.eCost a) ∧
      Q'.costs.eCost v' = r.fee (Q.costs.eCost v) ∧
      Knot Q' P (inlet ∘ u) n a' v' := by
  let s : Q.Map Q' := ⟨inlet, r.fee⟩
  have wd : s.wd = inlet := rx_inlet
  have g : s.Good :=
    Counter.Map.good_transplant sees (fun _ hx => wd ▸ inlet_nonneg hx) ok rfl
      (fun x => by rw [wd, cols])
  refine ⟨_, _, g.eCost_depth healthy _, g.eCost_depth healthy _, h.push (g.deskHom healthy) ?_ ?_⟩
  · change g.depth healthy Q.costs.scalar = Q'.costs.scalar
    apply healthy.full.eCost_inj
    rw [g.eCost_depth, Costs.eCost_scalar, Costs.eCost_scalar]
    exact top
  · intro i; change s.vec _ = _
    rw [s.vec_hor, wd, Function.comp_apply]

lemma Funds.dock (g : Funds d t F) (solid : F.Solid) (hd : d.Valid)
    {i} {X : A.Rig} (b : X.Dock (F.X i)) (ok : b.transplant.OK)
    {a v} (h : Knot ((A.alcove d).q X) P u n a v) :
    let Q := (A.alcove d).q X
    let Q' := counter d t (F.X i)
    ∃ a' v' : Q'.E, Q'.costs.eCost a' = b.transplant.fee (Q.costs.eCost a) ∧
      Q'.costs.eCost v' = b.transplant.fee (Q.costs.eCost v) ∧
      Knot Q' P (inlet ∘ u) n a' v' := by
  refine inheritKnot h (g.healthy solid hd i) (solid.policy.day i).sees ok b.scalar ?_
  intro x
  exact (counter_inlet ..).trans (b.pull_hrz solid.high _).symm

end Gallery
end OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment
