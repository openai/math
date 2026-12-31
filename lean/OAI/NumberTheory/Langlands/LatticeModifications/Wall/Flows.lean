module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.EnergyCrop
public import OAI.LinearAlgebra.Langlands.PointedCone.ConeOpen

/-!
# Flows on crops

Continuity of charges when the arguments vary continuously in
finite-dimensional slices.
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG

variable {X : Type*} [TopologicalSpace X]
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Continuous in a finite span. -/
def Pattern (f : X → V) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (s : ι → X → ℝ) (v : ι → V),
    (∀ i, Continuous (s i)) ∧ ∀ x, f x = ∑ i, s i x • v i

namespace Pattern

open LinearAlgebra.Langlands

variable {f g : X → V}

lemma const (v : V) : Pattern (fun _ : X => v) :=
  ⟨Unit, inferInstance, fun _ _ => 1, fun _ => v, fun _ => continuous_const, by simp⟩

lemma add (p : Pattern f) (q : Pattern g) : Pattern (fun x => f x + g x) := by
  obtain ⟨ι, _, s, v, cs, h⟩ := p
  obtain ⟨κ, _, t, w, ct, k⟩ := q
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim s t, Sum.elim v w, ?_, fun x => ?_⟩
  · rintro (i|i)
    · exact cs _
    · exact ct _
  · simp [h, k, Fintype.sum_sum_type]

lemma smul (p : Pattern f) {r : X → ℝ} (cr : Continuous r) :
    Pattern (fun x => r x • f x) := by
  obtain ⟨ι, _, s, v, cs, h⟩ := p
  exact ⟨ι, ‹_›, fun i x => r x * s i x, v, fun i => cr.mul (cs i),
    by simp [h, Finset.smul_sum, smul_smul]⟩

lemma map (p : Pattern f) (u : V →ₗ[ℝ] W) : Pattern (fun x => u (f x)) := by
  obtain ⟨ι, _, s, v, cs, h⟩ := p
  exact ⟨ι, ‹_›, s, fun i => u (v i), cs, by simp [h, map_sum]⟩

lemma neg (p : Pattern f) : Pattern (fun x => -f x) := p.map (-LinearMap.id)

lemma sub (p : Pattern f) (q : Pattern g) : Pattern (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using p.add q.neg

lemma comp (p : Pattern f) {Y : Type*} [TopologicalSpace Y] {g : Y → X} (cg : Continuous g) :
    Pattern (fun y => f (g y)) := by
  obtain ⟨ι, _, s, v, cs, h⟩ := p
  exact ⟨ι, ‹_›, fun i y => s i (g y), v, fun i => (cs i).comp cg, fun _ => h _⟩

lemma continuous {f : X → ℝ} (p : Pattern f) : Continuous f := by
  obtain ⟨ι, _, s, v, cs, h⟩ := p
  rw [funext h]
  fun_prop

lemma pi {ι : Type} [Finite ι] {x : X → ι → ℝ} (h : Continuous x) : Pattern x := by
  classical
  let := Fintype.ofFinite ι
  refine ⟨ι, ‹_›, fun i y => x y i, fun i => Pi.single i 1, fun i =>
    (continuous_apply i).comp h, fun y => ?_⟩
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

lemma isOpen_algInterior (p : Pattern f) (C : PointedCone ℝ V) :
    IsOpen {x | f x ∈ C.algInterior} := by
  obtain ⟨ι, _, s, v, cs, h⟩ := p
  let l : (ι → ℝ) →ₗ[ℝ] V :=
    ∑ i, (LinearMap.proj i).smulRight (v i)
  let a (x : X) (i : ι) := s i x
  have ca : Continuous a := continuous_pi cs
  have e : f = l ∘ a := by
    ext x; simp [l, a, h]
  rw [e]
  exact (PointedCone.open_algInterior l).preimage ca

lemma eventually (p : Pattern f) {C : PointedCone ℝ V} {x}
    (hx : f x ∈ C.algInterior) : ∀ᶠ y in 𝓝 x, f y ∈ C.algInterior :=
  (p.isOpen_algInterior C).mem_nhds hx

end Pattern

namespace Farm.Crop.Honest

variable {R : Roster} {S : Shape R} {O : Layer S} {M : Farm O}
variable {C : M.Crop} (h : C.Honest)
include h

private def head (ls : List (EPicR M.special.gd)) (i : C.ι) : EPicR M.special.gd →ₗ[ℝ] ℝ where
  toFun L := C.mass (L::ls) i
  map_add' _ _ := h.cup_add ..
  map_smul' _ _ := h.cup_smul ..

private lemma continuous_mass_aux (i) (fs : List (X → EPicR M.special.gd))
    (ps : ∀ f ∈ fs, Pattern f) (ls) :
    Continuous (fun x => C.mass (fs.map (· x) ++ ls) i) := by
  induction fs generalizing ls with
  | nil => simp; exact continuous_const
  | cons f fs ih =>
    obtain ⟨ι, _, s, v, cs, e⟩ := ps f (by simp)
    have step (x : X) :
        C.mass ((f :: fs).map (· x) ++ ls) i =
        ∑ j, s j x * C.mass (fs.map (· x) ++ v j :: ls) i := by
      change h.head (fs.map (· x) ++ ls) i (f x) = _
      rw [e, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
      exact congrArg (s j x * ·) (h.cup_perm List.perm_middle.symm i)
    rw [funext step]
    exact continuous_finsetSum _ fun j _ =>
      (cs j).mul (ih (fun g hg => ps g (List.mem_cons_of_mem _ hg)) _)


lemma continuous_mass (fs : List (X → EPicR M.special.gd))
    (ps : ∀ f ∈ fs, Pattern f) (i) :
    Continuous (fun x => C.mass (fs.map (· x)) i) := by
  simpa using h.continuous_mass_aux i fs ps []

lemma continuous_load {f : X → EPicR M.special.gd} (p : Pattern f) (i) :
    Continuous (fun x => C.load (f x) i) := by
  simpa [load] using h.continuous_mass (List.replicate C.dim f)
    (by simp [List.mem_replicate, p]) i

lemma continuous_gross {f : X → EPicR M.special.gd} (p : Pattern f) :
    Continuous (fun x => C.gross (f x)) :=
  continuous_finsetSum _ fun i _ => h.continuous_load p i

private lemma pow_aux (i) (L) (r : ℝ) (n : ℕ) (ls) :
    C.mass (List.replicate n (r • L) ++ ls) i =
      r^n * C.mass (List.replicate n L ++ ls) i := by
  induction n generalizing ls with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ, List.cons_append,
      List.cons_append, h.cup_smul, h.cup_perm List.perm_middle.symm,
      ih, h.cup_perm List.perm_middle, pow_succ', mul_assoc]

lemma load_smul (r : ℝ) (L) (i) :
    C.load (r • L) i = r^C.dim * C.load L i := by
  simpa [load] using h.pow_aux i L r C.dim []

lemma gross_smul (r : ℝ) (L) :
    C.gross (r • L) = r^C.dim * C.gross L := by
  simp [gross, h.load_smul, Finset.mul_sum]

lemma continuous_delta
    (t : ℝ) {L : X → EPicR M.special.gd} {d e : X → VDivR M.param}
    (l : Pattern L) (p : Pattern d) (q : Pattern e) :
    Continuous (fun x => C.delta t (L x) (d x) (e x)) := by
  unfold delta
  refine Continuous.div_const (continuous_finsetSum _ fun k _ =>
    continuous_finsetSum _ fun i _ => (continuous_const.mul
      ((q.sub p).map (C.row i).eval).continuous).mul ?_) _
  let f x := L x - M.cl (d x)
  let g x := L x - M.cl (e x)
  let fs := List.replicate (C.dim-k) f ++ List.replicate k g
  have ps : ∀ a ∈ fs, Pattern a := by
    intro a ha
    simp only [fs, List.mem_append, List.mem_replicate] at ha
    rcases ha with ⟨_, rfl⟩|⟨_, rfl⟩
    · exact l.sub (p.map _)
    · exact l.sub (q.map _)
  simpa [fs, f, g] using h.continuous_mass fs ps i

end Farm.Crop.Honest
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
