module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Assumptions
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Isometries
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Admissibility

/-!
# Changes of coordinates on zones

API for the action of active twists on zones, in particular that
of movements. It preserves calls and distances.

Lifts of `OperatorBounds.Turn` API; similar to the earlier Schanuel proofs (`Schanuel.Presentation.MatrixAction`,
`Presentation.HasCellAction` and related files).
Also compatibility with shifted action under proportionality,
using `AmbientLattice.push_cash` (cf. prior scalar action in
`PadicSchanuel.LatticeGeometry.PresentationEstimates`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice CAT Circuit Filter Topology

variable {ι : Type} {C : PriceSystem ι} {X Y Z : Safe C.mood} {σ : Kind}

namespace Twist

section
variable [Hot]

lemma move_congr {g g' : Twist X Y} (e : ∀ᶠ i in C.U, g.mat i = g'.mat i) (x : Ground C X) :
    g.move C x = g'.move C x :=
  AmbientLattice.push_congr _ e

lemma move_factor {g g' : Twist X Y} {c : ι → ℂ} (hc : ∀ i, c i ≠ 0)
    (e : ∀ᶠ i in C.U, g.mat i = c i • g'.mat i)
    {s : ℝ} (h : Tendsto (fun i => C.t i * Real.log (C.v (c i))) C.U (𝓝 s))
    (x : Ground C X) :
    g.move C x = shift (g'.move C x) s := by
  rw [← AmbientLattice.push_cash _ (cap_dim ..) _ hc h, move, move]
  erw [AmbientLattice.push_push]
  exact AmbientLattice.push_congr _ (e.mono fun i hi => by simpa using hi)

end

variable [ClosureTheory]

lemma act_congr {g g' : Twist X Y} {hg : g.Active C} {hg' : g'.Active C}
    (e : ∀ᶠ i in C.U, g.mat i = g'.mat i) (x : Zone σ C X) :
    g.act C hg x = g'.act C hg' x :=
  Zone.ext (g.move_congr e _)

lemma act_factor {g g' : Twist X Y} {hg : g.Active C} {hg' : g'.Active C}
    {c : ι → ℂ} (hc : ∀ i, c i ≠ 0) (e : ∀ᶠ i in C.U, g.mat i = c i • g'.mat i)
    {s : ℝ} (h : Tendsto (fun i => C.t i * Real.log (C.v (c i))) C.U (𝓝 s))
    (x : Zone σ C X) :
    g.act C hg x = shift (g'.act C hg' x) s :=
  Zone.ext (g.move_factor hc e h _)

@[simp] lemma act_ident (x : Zone σ C X) :
    (ident X).act C (active_ident ..) x = x :=
  Zone.ext (move_ident ..)

lemma act_seq (g : Twist X Y) (h : Twist Y Z)
    (hg : g.Active C) (hh : h.Active C) (x : Zone σ C X) :
    (g.seq h).act C (hg.seq hh) x = h.act C hh (g.act C hg x) :=
  Zone.ext (move_seq ..)

variable (g : Twist X Y) (hg : g.Active C)

@[simp] lemma act_inv_act (x : Zone σ C X) :
    g.inv.act C hg.inv (g.act C hg x) = x :=
  Zone.ext (move_inv_move ..)

@[simp] lemma act_act_inv (y : Zone σ C Y) :
    g.act C hg (g.inv.act C hg.inv y) = y :=
  Zone.ext (move_move_inv ..)

lemma point_act (x : Zone σ C X) :
    (g.act C hg x).point = g.enter C hg x.point := rfl

variable (x y : Zone σ C X)

@[simp] lemma act_shift (r : ℝ) :
    g.act C hg (shift x r) = shift (g.act C hg x) r :=
  Zone.ext (move_shift ..)

@[simp] lemma act_sup :
    g.act C hg (x ⊔ y) = g.act C hg x ⊔ g.act C hg y :=
  Zone.ext (move_sup ..)

@[simp] lemma act_inf :
    g.act C hg (x ⊓ y) = g.act C hg x ⊓ g.act C hg y :=
  Zone.ext (move_inf ..)

@[simp] lemma act_le_act :
    g.act C hg x ≤ g.act C hg y ↔ x ≤ y :=
  move_le_move ..

@[simp] lemma call_act :
    call (g.act C hg x) (g.act C hg y) = call x y :=
  g.call_enter C hg x.point y.point

@[simp] lemma gap_act :
    gap (g.act C hg x) (g.act C hg y) = gap x y := by
  rw [← call_zero, call_act, call_zero]

@[simp] lemma strip_act (R : ℝ) :
    Strip (g.act C hg x) (g.act C hg y) R ↔ Strip x y R := by
  simp only [Strip, ← act_shift, act_le_act]

lemma vol_sub_act :
    vol (g.act C hg x) - vol (g.act C hg y) = vol x - vol y := by
  rw [← gap_sub_gap, gap_act, gap_act, gap_sub_gap]

lemma vol_act :
    vol (g.act C hg x) = vol x + vol (g.act C hg (zoneO σ C X)) := by
  rw [← sub_eq_iff_eq_add, vol_sub_act, vol_zoneO, sub_zero]

@[simp] lemma dist_act :
    dist (g.act C hg x) (g.act C hg y) = dist x y :=
  (g.isometry_enter C hg).dist_eq x.point y.point

lemma isometry_act : Isometry (g.act (σ := σ) C hg) :=
  Isometry.of_dist_eq (dist_act g hg)

@[fun_prop] lemma continuous_act : Continuous (g.act (σ := σ) C hg) :=
  (g.isometry_act hg).continuous

lemma act_chord (t) :
    g.act C hg (chord x y t) = chord (g.act C hg x) (g.act C hg y) t :=
  (g.isometry_act hg).map_chord ..

lemma act_zoneO [DisplacementTheory] (h : AdmissibleGate.Tight C.mood g.mat)
    (h' : AdmissibleGate.Tight C.mood g.back) :
    g.act C hg (zoneO σ C X) = zoneO σ C Y :=
  Zone.ext ((DisplacementTheory.ok C).fixes _ h h')

end Twist

namespace AdmissibleGate

variable [OperatorBounds]

lemma run_congr {g g' : X ⇝ Y} (e : ∀ᶠ i in C.U, g.mat i = g'.mat i)
    (x : Hall C X) :
    run g x = run g' x := by
  rw [← act_hall, ← act_hall]
  exact Twist.act_congr e x

lemma run_perm_congr {e e' : ∀ i, X i ≃ Y i} (h : ∀ᶠ i in C.U, e i = e' i)
    (x : Hall C X) :
    run (perm e) x = run (perm e') x :=
  run_congr (h.mono fun _ hi => congrArg (Equiv.pmat ℂ) hi) x

lemma run_hallO (g : X ⇝ Y) (h : Tight C.mood g.mat)
    (h' : Tight C.mood g.back) :
    run g (hallO C X) = hallO C Y := by
  rw [← act_hall]; exact Twist.act_zoneO _ _ h h'

lemma run_perm_hallO (C : PriceSystem ι) {X Y : Safe C.mood}
    (e : ∀ i, X i ≃ Y i) :
    run (perm e) (hallO C X) = hallO C Y :=
  run_hallO _
    (Tight.of_on (.of_forall fun _ => ValuationType.On.perm _))
    (Tight.of_on (.of_forall fun _ => ValuationType.On.perm _))

end AdmissibleGate

namespace Mov

section

variable [ClosureTheory] [DisplacementTheory]

lemma act_congr {g g' : Mov X Y} (e : ∀ᶠ i in C.U, g.mat i = g'.mat i)
    (x : Zone σ C X) :
    g.act C x = g'.act C x :=
  Twist.act_congr e x

@[simp] lemma act_ident (x : Zone σ C X) : (ident X).act C x = x :=
  Twist.act_ident x

lemma act_seq (g : Mov X Y) (h : Mov Y Z) (x : Zone σ C X) :
    (g.seq h).act C x = h.act C (g.act C x) :=
  Twist.act_seq _ _ (g.active C) (h.active C) x

variable (g : Mov X Y)

lemma act_zoneO (h : AdmissibleGate.Tight C.mood g.mat)
    (h' : AdmissibleGate.Tight C.mood g.back) :
    g.act C (zoneO σ C X) = zoneO σ C Y :=
  Twist.act_zoneO _ (g.active C) h h'

@[simp] lemma act_inv_act (x : Zone σ C X) :
    g.inv.act C (g.act C x) = x :=
  Twist.act_inv_act _ (g.active C) x

@[simp] lemma act_act_inv (y : Zone σ C Y) :
    g.act C (g.inv.act C y) = y :=
  Twist.act_act_inv _ (g.active C) y

variable (x y : Zone σ C X)

@[simp] lemma act_shift (r : ℝ) :
    g.act C (shift x r) = shift (g.act C x) r :=
  Twist.act_shift _ (g.active C) x r

@[simp] lemma act_sup :
    g.act C (x ⊔ y) = g.act C x ⊔ g.act C y :=
  Twist.act_sup _ (g.active C) x y

@[simp] lemma act_inf :
    g.act C (x ⊓ y) = g.act C x ⊓ g.act C y :=
  Twist.act_inf _ (g.active C) x y

@[simp] lemma act_le_act :
    g.act C x ≤ g.act C y ↔ x ≤ y :=
  Twist.act_le_act _ (g.active C) x y

@[simp] lemma call_act :
    call (g.act C x) (g.act C y) = call x y :=
  Twist.call_act _ (g.active C) x y

@[simp] lemma gap_act :
    gap (g.act C x) (g.act C y) = gap x y :=
  Twist.gap_act _ (g.active C) x y

@[simp] lemma strip_act (R : ℝ) :
    Strip (g.act C x) (g.act C y) R ↔ Strip x y R :=
  Twist.strip_act _ (g.active C) x y R

lemma vol_sub_act :
    vol (g.act C x) - vol (g.act C y) = vol x - vol y :=
  Twist.vol_sub_act _ (g.active C) x y

lemma vol_act :
    vol (g.act C x) = vol x + vol (g.act C (zoneO σ C X)) :=
  Twist.vol_act _ (g.active C) x

@[simp] lemma dist_act :
    dist (g.act C x) (g.act C y) = dist x y :=
  Twist.dist_act _ (g.active C) x y

lemma isometry_act : Isometry (g.act (σ := σ) C) :=
  Twist.isometry_act _ (g.active C)

@[fun_prop] lemma continuous_act : Continuous (g.act (σ := σ) C) :=
  Twist.continuous_act _ (g.active C)

lemma act_chord (t) :
    g.act C (chord x y t) = chord (g.act C x) (g.act C y) t :=
  Twist.act_chord _ (g.active C) x y t

end

variable [OperatorBounds]

lemma act_perm (e : ∀ i, X i ≃ Y i) (x : Hall C X) :
    (perm e).act C x = run (AdmissibleGate.perm e) x :=
  AdmissibleGate.act_hall C _ x

lemma run_toHatch (g : Mov X X) (h : g.Flat) (x : Hall C X) :
    run (g.toAdmissibleGate h) x = g.act C x :=
  (AdmissibleGate.act_hall C _ x).symm

lemma act_factor (g : Mov X Y) (h : X ⇝ Y)
    {c : ι → ℂ} (hc : ∀ i, c i ≠ 0)
    (e : ∀ᶠ i in C.U, g.mat i = c i • h.mat i)
    {s : ℝ} (k : Tendsto (fun i => C.t i * Real.log (C.v (c i))) C.U (𝓝 s))
    (x : Hall C X) :
    g.act C x = shift (run h x) s := by
  rw [← AdmissibleGate.act_hall]; exact Twist.act_factor hc e k x

end Mov

end OAI.NumberTheory.Transcendence.PeriodBounds
