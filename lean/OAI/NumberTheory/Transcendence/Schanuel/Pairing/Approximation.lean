module

public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Extension
public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Layout
public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Width
public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Evaluation
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellGenerator
public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Disk
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellGeometry
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellProduct
public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Transfer
public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.DiskCriterion

/-!
# Pairing by arithmetic approximation

Arithmetic expressions. Approximation in stable cells.
Detection assuming a reading property for pairs of expressions.
-/

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

/-!
## Arithmetic atoms

Leaves of term expressions. Layout and program are prescribed.
The layout input is realized in the cell with no phase dependence;
the program acts, realized at actual phases in the cloud. The
eventuality conditions are for realizing a term at sufficiently
good indices; we work with total families for convenience.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing

open Filter Presentation ShiftedLattice Circuit Calibration

variable {p : Plan} [Sound] [HasCellAction]

abbrev Plays (f : SelectedScales p) (X : Rack) (ℓ : LayoutFamily X) (i : f.I) (s : p.P)
    (x : Cell (f.env i s) (X.post p (f.n i))) :=
  x.Play (fun b => .pulse (ℓ (f.n i) b))

structure Atom (f : SelectedScales p) (w : Waist p) (X : Rack) where
  lay : LayoutFamily X
  snug : BoundedLayout p X lay
  input (i : f.I) (s : p.P) : Cell (f.env i s) (X.post p (f.n i))
  plays : ∀ᶠ i in f.V, ∀ s, Plays f X lay i s (input i s)
  bound : ∃ B, ∀ᶠ i in f.V, ∀ s, dist (input i s) (basePt _) ≤ B
  gate : Program X
  act : Act f X X
  binds : Binds f w X gate act

variable {f : SelectedScales p} {w : Waist p} {X Y : Rack}

namespace Atom

def val (a : Atom f w X) (i : f.I) (s : p.P) (θ : Phases) : Cell (f.env i s) (X.post p (f.n i)) :=
  run (a.act i s θ) (a.input i s)

def wire (ℓ : LayoutFamily X) (h : BoundedLayout p X ℓ) (x : ∀ i s, Cell (f.env i s) (X.post p (f.n i)))
    (plays : ∀ᶠ i in f.V, ∀ s, Plays f X ℓ i s (x i s))
    (bound : ∃ B, ∀ᶠ i in f.V, ∀ s, dist (x i s) (basePt _) ≤ B) :
    Atom f w X :=
  ⟨ℓ, h, x, plays, bound, _, _, Binds.id⟩

def base (f : SelectedScales p) (w : Waist p) (X : Rack) : Atom f w X :=
  wire (fun _ _ => .atom 0 _)
    (.atom (fun _ _ => 0) (by simpa using Plan.Budget.zero))
    (fun _ _ => basePt _)
    (.of_forall fun i s => by
      unfold Plays; simp_rw [←Gen.wire_pulse]
      exact Cell.play_cellO (f.env i s) (X.post p (f.n i)))
    ⟨0, .of_forall fun _ _ => (dist_self _).le⟩

lemma val_base (i s θ) : (base f w X).val i s θ = basePt _ :=
  run_id (basePt _ : Cell (f.env i s) (X.post p (f.n i)))

lemma val_wire (ℓ : LayoutFamily X) (h : BoundedLayout p X ℓ) (x : ∀ i s, Cell (f.env i s) (X.post p (f.n i)))
    (plays) (bound) (i s θ) :
    (wire (w := w) ℓ h x plays bound).val i s θ = x i s :=
  run_id (x i s)

abbrev door (e : Perm X Y) (i : f.I) :
    X.post p (f.n i) ⇝ Y.post p (f.n i) :=
  MatrixIso.perm (e (f.n i))

def perm (e : Perm X Y) (a : Atom f w X) : Atom f w Y where
  lay := fun n b => (a.lay n b).comap (e n b).symm
  snug := a.snug.comap e.symm
  input i s := run (door e i) (a.input i s)
  plays := a.plays.mono fun i hi s =>
    Cell.Play.perm_pulse (hi s) (e (f.n i))
      (fun b => (a.lay _ _).local_comap_symm (e _ b).symm)
      (r := Pace.fits_of_eq (door e i).bulk_eq) (hs := (door e i).surj)
      (by simpa only [MatrixIso.act] using (Cell.run_val (door e i) (a.input i s)).symm)
  bound := a.bound.imp fun _ h => h.mono fun i hi s => by
    rw [←MatrixIso.run_perm_base _ (A := X.post p (f.n i)) (e (f.n i))]
    exact (dist_run (door e i) _ _).trans_le (hi s)
  gate := _
  act := _
  binds := a.binds.reindex e

lemma val_perm (e : Perm X Y) (a : Atom f w X) (i s θ) :
    (a.perm e).val i s θ = run (e.act f i s θ) (a.val i s θ) := by
  change run (invG (door e i) ⨟ a.act i s θ ⨟ door e i)
      (run (door e i) (a.input i s)) = _
  rw [run_seq, run_seq, run_inv]
  rfl

def push {g : Program X} {d : Act f X X} (h : Binds f w X g d) (a : Atom f w X) :
    Atom f w X :=
  ⟨_, a.snug, _, a.plays, a.bound, _, _, a.binds.seq h⟩

lemma val_push {g : Program X} {d : Act f X X} (h : Binds f w X g d)
    (a : Atom f w X) (i s θ) :
    (a.push h).val i s θ = run (d i s θ) (a.val i s θ) :=
  run_seq (a.act i s θ) (d i s θ) (a.input i s)

end Atom

/-- Arithmetic expression ending in a clip at base. -/
structure Expr (f : SelectedScales p) (w : Waist p) (X : Rack) where
  term : Term (Atom f w X)
  width : ℝ
  sealed : term.Sealed (.base f w X) width

namespace Expr

def use (a : Atom f w X) (M : ℝ) (h : 0 ≤ M) : Expr f w X :=
  ⟨(Term.leaf a 0).guard _ M, M, Term.sealed_guard h⟩

def sample (u : Expr f w X) (i : f.I) (s : p.P) (θ : Phases) :
    Cell (f.env i s) (X.post p (f.n i)) :=
  u.term.read (fun a => a.val i s θ)

lemma strip_sample (u : Expr f w X) (i s θ) :
    Strip (u.sample i s θ) (basePt _) u.width := by
  simpa only [sample, Atom.val_base] using u.sealed.strip (fun a => a.val i s θ)

lemma sample_use (a : Atom f w X) (M : ℝ) (h : 0 ≤ M) (i s θ) :
    (use a M h).sample i s θ = clip (a.val i s θ) (basePt _) M := by
  change clip (shift (a.val i s θ) 0) ((Atom.base f w X).val i s θ) M = _
  rw [Atom.val_base, shift_zero]

def base (f : SelectedScales p) (w : Waist p) (X : Rack) : Expr f w X :=
  use (.base f w X) 0 le_rfl

lemma sample_base (i s θ) : (base f w X).sample i s θ = basePt _ := by
  rw [base, sample_use, Atom.val_base]
  exact (Strip.refl _ le_rfl).clip_eq

def blend (u v : Expr f w X) (t : unitInterval) (δ : ℝ) (hd : 0 < δ) :
    Expr f w X :=
  ⟨_, _, u.sealed.blend v.sealed hd t⟩

lemma sample_blend (u v : Expr f w X) (t : unitInterval) (δ : ℝ) (hd : 0 < δ) (i s θ) :
    dist ((u.blend v t δ hd).sample i s θ) (CAT.chord (u.sample i s θ) (v.sample i s θ) t) ≤ δ :=
  Term.dist_read_blend u.sealed v.sealed hd t (fun a => a.val i s θ)

-- Avoid expensive unfolding of cells inside a term.
attribute [local irreducible] Term.interp

private lemma viaAct (d : Act f X Y) (g : Atom f w X → Atom f w Y)
    (hg : ∀ a i s θ, (g a).val i s θ = run (d i s θ) (a.val i s θ))
    (hs : ∀ᶠ i in f.V, ∀ s θ, Strip
      (run (d i s θ) (basePt _) : Cell (f.env i s) (Y.post p (f.n i))) (basePt _) 1)
    (u : Expr f w X) :
    ∃ v : Expr f w Y, ∀ᶠ i in f.V, ∀ s θ, v.sample i s θ = run (d i s θ) (u.sample i s θ) := by
  refine ⟨⟨(u.term.map g).guard _ (u.width + 1), _,
    Term.sealed_guard (add_nonneg u.sealed.1 zero_le_one)⟩,
    hs.mono fun i hi s θ => ?_⟩
  refine Term.read_guard_map_run u.sealed (d i s θ)
    (fun a => a.val i s θ) (fun a => a.val i s θ) ?_ g (fun a => (hg a i s θ).symm)
  simpa only [Atom.val_base] using hi s θ

lemma exists_perm (e : Perm X Y) (u : Expr f w X) :
    ∃ v : Expr f w Y, ∀ᶠ i in f.V, ∀ s θ, v.sample i s θ =
      run (e.act f i s θ) (u.sample i s θ) := by
  refine viaAct _ _ (Atom.val_perm e) (.of_forall fun i s θ => ?_) u
  rw [Perm.act, MatrixIso.run_perm_base]
  exact .refl _ zero_le_one

lemma exists_driven (d : Act f X X) (hd : Drives f w X d) (hf : f.Focus)
    (u : Expr f w X) :
    ∃ v : Expr f w X, ∀ᶠ i in f.V, ∀ s θ, v.sample i s θ =
      run (d i s θ) (u.sample i s θ) := by
  have h := hd.norm hf
  obtain ⟨g, bind⟩ := hd
  refine viaAct _ _ (Atom.val_push bind) (h.mono fun i hi s θ => ?_) u
  apply MatrixIso.strip_base
  · exact fun _ he => (hi s θ).mono fun b hb => hb.1.trans <|
      Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right
        (le_add_of_nonneg_right he.le) (p.t_pos (f.n i) b).le
  · exact fun _ he => (hi s θ).mono fun b hb => hb.2.trans <|
      Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right
        (le_add_of_nonneg_right he.le) (p.t_pos (f.n i) b).le

end Expr

variable [HasInterchange]

def Atom.pack (a : Atom f w X) (b : Atom f w Y) : Atom f w (X.prod Y) where
  lay := fun n j => (a.lay n j).prod (b.lay n j)
  snug := a.snug.prod b.snug
  input i s := a.input i s ⊠ b.input i s
  plays := (a.plays.and b.plays).mono fun i hi s => by
    rw [Cell.pack_eq_tensor (a.input i s) (b.input i s)]
    exact Cell.Play.prod_pulse (hi.1 s) (hi.2 s)
  bound := by
    obtain ⟨A, hA⟩ := a.bound
    obtain ⟨B, hB⟩ := b.bound
    refine ⟨A + B, (hA.and hB).mono fun i hi s => ?_⟩
    rw [Anchor.base_pair (X.post p (f.n i)) (Y.post p (f.n i))]
    exact (dist_pack_le ..).trans (add_le_add (hi.1 s) (hi.2 s))
  gate := _
  act := _
  binds := a.binds.par b.binds

lemma Atom.val_pack (a : Atom f w X) (b : Atom f w Y) (i s θ) :
    (a.pack b).val i s θ = a.val i s θ ⊠ b.val i s θ :=
  run_par (a.act i s θ) (b.act i s θ) (a.input i s) (b.input i s)

def Expr.pack (u : Expr f w X) (v : Expr f w Y) : Expr f w (X.prod Y) :=
  ⟨(u.term.bi Atom.pack v.term).guard _ (u.width + v.width), _,
    Term.sealed_guard (add_nonneg u.sealed.1 v.sealed.1)⟩

attribute [local irreducible] Term.interp

lemma Expr.sample_pack (u : Expr f w X) (v : Expr f w Y) (i s θ) :
    (u.pack v).sample i s θ = u.sample i s θ ⊠ v.sample i s θ := by
  refine Term.read_guard_bi_pack u.sealed v.sealed
    (fun a => a.val i s θ) (fun a => a.val i s θ) (fun a => a.val i s θ) ?_
    Atom.pack (fun a b => (a.val_pack b i s θ).symm)
  rw [Atom.val_base, Atom.val_base, Atom.val_base]
  exact (Anchor.base_pair ..).symm

end OAI.NumberTheory.Transcendence.Schanuel.Pairing

/-!
## ExprApprox families

A `Seat` embeds a thermal system into stabilized cells by a monoidal
W-isometry. The condition `ExprApprox` requires approximation of the
limit states by arithmetic expressions in the cells to any precision.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing

open Presentation Circuit CAT ShiftedLattice Calibration Filter

variable [Sound] [HasCellAction] [Stabilize.{1, 1}] [Disk.HasSystem]
variable {ι : Type}

structure Seat (W : Env ι) [Disk.AtHeat W] (E : ThermalSystem W.thermalScale) where
  sit {A} : E A → Stable (Cell W) A
  isometry {A} : Isometry (sit (A := A))
  wMap {A} : WMap (sit (A := A))
  pack {A B} (x : E A) (y : E B) : sit (x ⊠ y) = sit x ⊠ sit y
  gate {A B} (g : A ⇝ B) (x : E A) : sit (run g x) = run g (sit x)
  cold (A) : sit (E.cold A) = basePt _

namespace Seat

variable {W : Env ι} [Disk.AtHeat W] {E : ThermalSystem W.thermalScale}
variable (e : Seat W E) {A B : ThermalReg W.thermalScale}

abbrev On (δ : ℝ) (x : StateLimit E A) (y : Stable (Cell W) A) :=
  Near (StateLimit.pure E) e.sit δ x y

lemma on_cold (A) : e.On 0 (StateLimit.cold E A) (basePt _) := by
  rw [← e.cold]
  exact Near.zero _ _ (E.cold A)

variable {e} {x : StateLimit E A} {y : Stable (Cell W) A} {δ ε : ℝ}

lemma On.pack (h : e.On δ x y) {x' : StateLimit E B} {y' : Stable (Cell W) B}
    (h' : e.On ε x' y') :
    e.On (δ + ε) (x ⊠ x') (y ⊠ y') := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  refine ⟨a ⊠ b, ?_⟩
  rw [StateLimit.pure_pack, e.pack]
  apply (add_le_add (dist_pack_le ..) (dist_pack_le ..)).trans
  exact (add_add_add_comm ..).trans_le (add_le_add ha hb)

lemma On.run (h : e.On δ x y) (g : A ⇝ B) :
    e.On δ (run g x) (run g y) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨Circuit.Wiring.run g a, ?_⟩
  rw [StateLimit.pure_run, e.gate, dist_run, dist_run]
  exact ha

lemma On.compare (h : e.On δ x y) {x' y'} (h' : e.On ε x' y') :
    dist (dist x x') (dist y y') ≤ δ + ε :=
  Near.compare h h' (StateLimit.isometry_pure E) e.isometry

lemma On.left_le (h : e.On δ x y) {x' y'} (h' : e.On ε x' y') :
    dist x x' ≤ δ + ε + dist y y' :=
  Near.left_le h h' (StateLimit.isometry_pure E) e.isometry

lemma On.right_le (h : e.On δ x y) {x' y'} (h' : e.On ε x' y') :
    dist y y' ≤ δ + ε + dist x x' :=
  Near.right_le h h' (StateLimit.isometry_pure E) e.isometry

lemma On.chord (h : e.On δ x y) {x' y'} (h' : e.On δ x' y') (t) :
    e.On δ (chord x x' t) (chord y y' t) :=
  Near.chord h h' (StateLimit.isometry_pure E) e.isometry t

end Seat

variable {p : Plan} {f : SelectedScales p} {w : Waist p} {E : StateFamily f}
variable {X Y : Rack}

abbrev Seats (f : SelectedScales p) (E : StateFamily f) :=
  ∀ i s, Seat (f.env i s) (E i s)

def Shadow (e : Seats f E) (u : Expr f w X) (δ : ℝ) (x : Family f E X) : Prop :=
  ∀ᶠ i in f.V, ∀ s θ, (e i s).On δ (x i s θ) (Stable.pure (u.sample i s θ))

structure ExprApprox (e : Seats f E) (w : Waist p) (X : Rack) (x : Family f E X) : Prop where
  sized : p.Sized X
  approx (δ : ℝ) (hd : 0 < δ) : ∃ u : Expr f w X, Shadow e u δ x

variable {e : Seats f E} {x : Family f E X}

attribute [local irreducible] Term.interp

namespace Shadow

variable {u : Expr f w X} {δ ε : ℝ}

lemma weaken (h : Shadow e u δ x) (hle : δ ≤ ε) :
    Shadow e u ε x :=
  h.mono fun _ hi s θ => (hi s θ).weaken hle

lemma left (h : Shadow e u δ x) {x'} (k : Close ε x' x) :
    Shadow e u (ε + δ) x' :=
  (h.and k).mono fun _ hi s θ => (hi.1 s θ).left (hi.2 s θ)

lemma bounded (h : Shadow e u δ x) : Close (δ + u.width) x (.cold f E X) :=
  h.mono fun i hi s θ => by
    apply ((hi s θ).left_le ((e i s).on_cold _)).trans
    rw [add_zero, ←Stable.pure_basePt, Stable.dist_pure]
    exact add_le_add le_rfl (u.strip_sample i s θ).dist_le

lemma run (h : Shadow e u δ x) (d : Act f X Y) {v : Expr f w Y}
    (hv : ∀ᶠ i in f.V, ∀ s θ, v.sample i s θ = run (d i s θ) (u.sample i s θ)) :
    Shadow e v δ (x.run d) :=
  (h.and hv).mono fun i hi s θ => by
    rw [hi.2, Stable.pure_run]
    exact (hi.1 s θ).run (d i s θ)

lemma pack [HasInterchange] (h : Shadow e u δ x) {v : Expr f w Y} {y : Family f E Y}
    (k : Shadow e v ε y) :
    Shadow e (u.pack v) (δ + ε) (x.pack y) :=
  (h.and k).mono fun i hi s θ => by
    rw [Expr.sample_pack, Stable.pure_pack]
    exact (hi.1 s θ).pack (hi.2 s θ)

lemma chord (h : Shadow e u δ x) {v : Expr f w X} {y : Family f E X}
    (k : Shadow e v δ y) (t) (hε : 0 < ε) :
    Shadow e (u.blend v t ε hε) (δ + ε) (x.chord y t) :=
  (h.and k).mono fun i hi s θ => by
    refine ((hi.1 s θ).chord (hi.2 s θ) t).right ?_
    rw [←Stable.pure_chord, Stable.dist_pure, dist_comm]
    exact u.sample_blend v t ε hε i s θ

end Shadow

/-- First stage of pairing. -/
def exprPairs [HasInterchange] (e : Seats f E) (w : Waist p) (hf : f.Focus) :
    PairClass f w E where
  admissiblePair := ExprApprox e w
  sized := ExprApprox.sized
  bounded h := (h.approx 1 zero_lt_one).elim fun _ k => ⟨_, k.bounded⟩
  cold hx := ⟨hx, fun δ hd => ⟨.base f w _, .of_forall fun i s θ => by
    rw [Expr.sample_base, Stable.pure_basePt]
    exact ((e i s).on_cold _).weaken hd.le⟩⟩
  pack hx hy := ⟨hx.sized.prod hy.sized, fun _ hd =>
    let ⟨_, hu⟩ := hx.approx _ (half_pos hd)
    let ⟨_, hv⟩ := hy.approx _ (half_pos hd)
    ⟨_, (hu.pack hv).weaken (add_halves _).le⟩⟩
  perm g _ hx := ⟨g.sized hx.sized, fun _ hd =>
    let ⟨u, hu⟩ := hx.approx _ hd
    let ⟨_, hv⟩ := u.exists_perm g
    ⟨_, hu.run _ hv⟩⟩
  run h hx := ⟨hx.sized, fun _ hd =>
    let ⟨u, hu⟩ := hx.approx _ hd
    let ⟨_, hv⟩ := u.exists_driven _ h hf
    ⟨_, hu.run _ hv⟩⟩
  chord hx hy t := ⟨hx.sized, fun _ hd =>
    let ⟨_, hu⟩ := hx.approx _ (half_pos hd)
    let ⟨_, hv⟩ := hy.approx _ (half_pos hd)
    ⟨_, (hu.chord hv t (half_pos hd)).weaken (add_halves _).le⟩⟩

section
variable [HasInterchange] {hf : f.Focus}

lemma PairClass.Thick.shadow {δ} (hd : 0 < δ)
    (h : (exprPairs e w hf).Thick (δ/2) x) :
    ∃ u : Expr f w X, Shadow e u δ x := by
  obtain ⟨y, hy, near⟩ := h
  obtain ⟨u, k⟩ := (show ExprApprox e w X y from hy).approx _ (half_pos hd)
  exact ⟨u, (k.left near).weaken (add_halves _).le⟩

lemma PairClass.Pairs.shadow {y : Family f E X}
    (hx : (exprPairs e w hf).Pairs X x) (hy : (exprPairs e w hf).Pairs X y)
    {δ} (hd : 0 < δ) :
    ∃ Z : Rack, p.Sized (X.prod Z) ∧ ∃ u v : Expr f w (X.prod Z),
      Shadow e u δ (x.pack (.cold f E Z)) ∧ Shadow e v δ (y.pack (.cold f E Z)) := by
  obtain ⟨Z, hx, hy⟩ := hx.both hy (half_pos hd)
  obtain ⟨u, hu⟩ := hx.shadow hd
  obtain ⟨v, hv⟩ := hy.shadow hd
  exact ⟨Z, hx.sized, u, v, hu, hv⟩
end

/-- Single-layout source of `exprPairs` families, with a uniform tail condition. -/
lemma ExprApprox.of_layout
    (sz : p.Sized X)
    (y : ∀ i s, (E i s) (X.post p (f.n i)))
    (c : ∀ i s, Cell (f.env i s) (X.post p (f.n i)))
    (eq : ∀ᶠ i in f.V, ∀ s, (e i s).sit (y i s) = Stable.pure (c i s))
    {ℓ : LayoutFamily X} (snug : BoundedLayout p X ℓ)
    (plays : ∀ᶠ i in f.V, ∀ s, Plays f X ℓ i s (c i s))
    (tail : ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ i in f.V, ∀ s, dist (c i s) (clip (c i s) (basePt _) M) ≤ δ) :
    ExprApprox e w X (fun i s _ => StateLimit.pure _ (y i s)) := by
  refine ⟨sz, fun δ hd => ?_⟩
  obtain ⟨M, hm, t⟩ := tail δ hd
  have b : ∃ B, ∀ᶠ i in f.V, ∀ s, dist (c i s) (basePt _) ≤ B :=
    ⟨_, t.mono fun _ hi s =>
      (dist_triangle _ _ _).trans (add_le_add (hi s) (clip_strip _ _ hm).dist_le)⟩
  refine ⟨.use (.wire ℓ snug c plays b) M hm,
    (eq.and t).mono fun i hi s θ => ⟨y i s, ?_⟩⟩
  rw [hi.1, Expr.sample_use, Atom.val_wire, dist_self, zero_add, Stable.dist_pure]
  exact hi.2 s

end OAI.NumberTheory.Transcendence.Schanuel.Pairing

/-!
## From arithmetic disk readers to detection

Goal for the window construction: a numerical reading on each
pair of expressions, comparing across packets and approximating
central distances on any pair of disks fitted to these expressions.
This reduction uses disks in the stabilized cell space, bounded
in strips by the width of the expression. It asks to fit at actual
cloud phases through the family/shadow convention.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing

open Metric Presentation Circuit CAT ShiftedLattice Calibration Filter

variable [Sound] [HasCellAction] [Stabilize.{1, 1}] [Disk.HasSystem]
variable {p : Plan} {f : SelectedScales p} {w : Waist p} {E : StateFamily f}
variable {X Y : Rack}

/-- A disk fitted to the expression, stable within radius `exp(-v)`. -/
structure Fit (u : Expr f w X) (ε v : ℝ) (i : f.I) (s : p.P)
    (G : ℂ → Stable (Cell (f.env i s)) (X.post p (f.n i))) : Prop where
  hol : WHolo G (closedBall 0 1)
  strip z : Strip (G z) (basePt _) u.width
  sample (θ : Phases) :
    dist (G (Phase.shrink (w.S (f.n i)) θ.tip)) (Stable.pure (u.sample i s θ)) ≤ ε
  calm z : ‖z‖ ≤ Real.exp (-v) → dist (G z) (G 0) ≤ ε

/-- Packet comparison to o(1). -/
def Sync (f : SelectedScales p) (r : f.I → p.P → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f.V, ∀ s t, dist (r i s) (r i t) ≤ ε

/-- Reading the centers, to tolerance with an absolute constant. -/
def Reads (u v : Expr f w X) (r : f.I → p.P → ℝ) :=
  ∀ (ε c : ℝ), 0 < ε → ε ≤ 1 → 1 ≤ c →
    ∀ᶠ i in f.V, ∀ s G H, Fit u ε (c * p.K (f.n i)) i s G → Fit v ε (c * p.K (f.n i)) i s H →
      dist (dist (G 0) (H 0)) (r i s) ≤ 2000 * ε

def Readers (f : SelectedScales p) (w : Waist p) :=
  ∀ (X : Rack), p.Sized X → ∀ u v : Expr f w X, ∃ r, Sync f r ∧ Reads u v r

variable {δ : ℝ}

attribute [local irreducible] Term.interp

/-- From an afterglow disk approximated at phases, obtain a fit. -/
lemma Seat.exists_fit {i : f.I} {s : p.P} (e : Seat (f.env i s) (E i s))
    {u : Expr f w X} (hd : 0 ≤ δ) {v : ℝ} (hv : 0 ≤ v)
    {D : ℂ → StateLimit (E i s) (X.post p (f.n i))}
    (hol : WHolo D (closedBall 0 1))
    (near : ∀ θ : Phases, e.On δ (D (Phase.shrink (w.S (f.n i)) θ.tip))
      (Stable.pure (u.sample i s θ)))
    (calm : ∀ z, ‖z‖ ≤ Real.exp (-v) → dist (D z) (D 0) ≤ δ) :
    ∃ G, Fit u (7*δ) v i s G ∧ e.On (3*δ) (D 0) (G 0) := by
  have h (z : Circle) : ∃ y, Strip y (basePt _) u.width ∧ e.On δ (D z) y := by
    have hn := near (fun _ => (false, z))
    rw [Phases.tip_const, Phase.shrink_false] at hn
    exact ⟨_, (Stable.strip_pure ..).mpr (u.strip_sample ..), hn⟩
  obtain ⟨G, g, b, r⟩ := relay (StateLimit.isometry_pure (E i s)) (StateLimit.wMap_pure _)
    e.isometry e.wMap hd u.sealed.1 hol h
  replace r : ∀ z ∈ closedBall 0 1, e.On (3*δ) (D z) (G z) := r
  have r0 := r 0 (mem_closedBall_self zero_le_one)
  refine ⟨G, ⟨g, b, fun θ => ?_, fun z hz => ?_⟩, r0⟩
  · have hn := Phase.norm_shrink_le_one (w.S_pos (f.n i)).le θ.tip
    apply ((r _ (mem_closedBall_zero_iff.mpr hn)).right_le (near θ)).trans
    rw [dist_self]
    linarith only [hd]
  · have h1 := hz.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv))
    exact ((r _ (mem_closedBall_zero_iff.mpr h1)).right_le r0).trans
      ((add_le_add le_rfl (calm z hz)).trans_eq (by ring))

open ClosedPairs

variable {e : Seats f E} {H : ClosedPairs f w E}
variable {d d' : DiskFamily f E X} {u v : Expr f w (X.prod Y)}

private lemma findsFit (hd : 0 < δ) (nd : H.NiceDisk d)
    (h : Shadow e u δ ((stills w d).pack (.cold f E Y))) :
    ∀ᶠ c in atTop, ∀ᶠ i in f.V, ∀ s, ∃ G,
      Fit u (7*δ) (c * p.K (f.n i)) i s G ∧
      (e i s).On (3*δ) (d i s 0 ⊠ StateLimit.cold (E i s) (Y.post p (f.n i))) (G 0) := by
  obtain ⟨C, hC, still⟩ := nd.stable δ hd
  filter_upwards [eventually_ge_atTop C] with c hc
  filter_upwards [still, h] with i hi ki
  intro s
  have pos := p.K_pos (f.n i)
  refine (e i s).exists_fit hd.le (mul_nonneg (hC.le.trans hc) pos.le)
    ((nd.hol i s).map₂ (.const _ _) PreservesInterpolation.wMap_pack) (ki s) ?_
  intro z hz
  rw [dist_pack_right]
  refine hi s z (hz.trans (Real.exp_le_exp.mpr ?_))
  rw [neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_right hc pos.le)

private lemma tracks {r : f.I → p.P → ℝ} (reader : Reads u v r) (hd : 0 < δ) (h1 : 7*δ ≤ 1)
    (nd : H.NiceDisk d) (nd' : H.NiceDisk d')
    (h : Shadow e u δ ((stills w d).pack (.cold f E Y)))
    (h' : Shadow e v δ ((stills w d').pack (.cold f E Y))) :
    ∀ᶠ i in f.V, ∀ s,
      dist (dist (d i s 0) (d' i s 0)) (r i s) ≤ 14006 * δ := by
  obtain ⟨c, hc, k, l⟩ := ((eventually_ge_atTop 1).and
    ((findsFit hd nd h).and (findsFit hd nd' h'))).exists
  filter_upwards [k, l, reader _ _ (by positivity) h1 hc] with i ki li read s
  obtain ⟨G, g, near⟩ := ki s
  obtain ⟨F, n, near'⟩ := li s
  have cmp := near.compare near'
  rw [dist_pack_right] at cmp
  exact (dist_triangle _ _ _).trans ((add_le_add cmp (read s G F g n)).trans_eq (by ring))

theorem Readers.detect [HasInterchange] (reader : Readers f w)
    {hf : f.Focus} (b : (exprPairs e w hf).PairsDyadic) :
    ((exprPairs e w hf).closePairs b).Detect := by
  intro X d d' nd nd' ε hε
  let δ := min (ε/28013) (1/7)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have small : 7 * δ ≤ 1 := (le_div_iff₀' (by norm_num)).mp (min_le_right ..)
  obtain ⟨Y, size, u, v, h, h'⟩ :=
    PairClass.Pairs.shadow (e:=e) (w:=w) (hf:=hf) nd.admissiblePair nd'.admissiblePair hd
  obtain ⟨_, sync, read⟩ := reader _ size u v
  filter_upwards [tracks read hd small nd nd' h h', sync δ hd] with i est agree s t
  rw [←Real.dist_eq]
  exact (dist_triangle4 ..).trans <| (add_le_add (add_le_add (est s) (agree s t))
    ((dist_comm ..).trans_le (est t))).trans <| (show _ = 28013 * δ by ring).trans_le
      ((le_div_iff₀' (by norm_num)).mp (min_le_left ..))

end OAI.NumberTheory.Transcendence.Schanuel.Pairing
