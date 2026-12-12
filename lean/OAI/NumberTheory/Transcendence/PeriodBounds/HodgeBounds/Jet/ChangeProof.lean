module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.ExtraCoordinates
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.ComponentStep
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.ScalarChange
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Algebra
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.DoubleProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameProof

/-!
# Step naturality

The raw Taylor gate is natural in arbitrary intertwiners
(`Lift.gate_intertwine`). A register intertwiner also lifts to
the intermediate space by taking the direct sum across the frame slots.
This also gives a block identity test for tensor factors.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
open MarkedSystems Matrix Equiv
open scoped Kronecker Matrix.Norms.L2Operator PowerSeries

theorem RingChange.of_prerequisites : RingChange where
  cuts := fun _ _ _ _ _ _ _ => cut_map ..
  steps := by intros; exact step_map ..

section
variable {R U V W : Type} [CommRing R] {d : ℕ}

lemma modes_mul [Fintype V] (A : Matrix U V R) (B : Matrix V W R) :
    modes d (A * B) = modes d A * modes d B :=
  by rw [modes, modes, modes, ← mul_kronecker_mul, one_mul]

@[simp] lemma modes_zero : modes d (0 : Matrix U V R) = 0 := by simp [modes]

variable [DecidableEq U]

@[simp] lemma modes_one : modes d (1 : Matrix U U R) = 1 := by simp [modes]

lemma modes_pmat (g : Perm U) :
    modes d (g.pmat R) = (g.prodCongr (.refl _)).pmat R := by
  rw [modes, pmat_prodCongr, pmat_refl]

variable [Fintype U]

lemma turn_one (a b : Perm U) :
    turn a b d 1 = modes d ((b * a⁻¹).pmat R) := by
  rw [turn, reindex_pmat, mul_one, pmat_mul_perm, modes_mul, modes_pmat, modes_pmat]
  rfl

lemma turn_of {a b : Perm U} {M N : Matrix (U × Fin d) (U × Fin d) R}
    (h : N * modes d (a.pmat R) = modes d (b.pmat R) * M) :
    N = turn a b d M := by
  rw [modes_pmat, modes_pmat] at h
  rw [turn, reindex_pmat, ← h, Matrix.mul_assoc, pmat_mul_symm, mul_one]

lemma norm_turn (a b : Perm U) (d : ℕ) (M : Matrix (U × Fin d) (U × Fin d) ℂ) :
    ‖turn a b d M - modes d ((b * a⁻¹).pmat ℂ)‖ = ‖M - 1‖ := by
  rw [← turn_one]
  change ‖turn a b d (M - 1)‖ = _
  unfold turn
  exact l2_opNorm_reindex _ _ _

end

namespace Naturality

variable {A G R U : Type} [CommRing A] [Group G] [Fintype G] [CommRing R]
    [Fintype U] [DecidableEq U]
    {C : PuncturedLineData A} {T : Torsor C.B G} {f : Kit C T} {σ : qbar →+* R}
    {x y : T →+* R} {n : Bool} {d m : ℕ} {ρ : G →* Perm U}

lemma deck (hx : Live C T f σ x) (hy : Live C T f σ y) (g h) :
    step C T f σ ρ (T.push g x) (T.push h y) n d m * modes d ((ρ g).pmat R) =
      modes d ((ρ h).pmat R) * step C T f σ ρ x y n d m := by
  have ec (k : G) (z : T →+* R) :
      T.push k z (coord C T) = z (coord C T) := congrArg z ((T.act k⁻¹).commutes _)
  simp only [step, ec]
  apply Lift.gate_intertwine _ _ _ _ _ 1
  · rw [pmat_map, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
    exact (hx.cut_deck g _).col_mul _
  · rw [pmat_map, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
    exact (hy.cut_deck h _).row_eq _

lemma via {V : Type} [Fintype V] [DecidableEq V]
    (θ : G →* Perm V) (P : Matrix V U R)
    (h : ∀ g, (θ g).pmat R * P = P * (ρ g).pmat R) :
    step C T f σ θ x y n d m * modes d P =
      modes d P * step C T f σ ρ x y n d m := by
  have h' (g) :
      (θ g).pmat R⟦X⟧ * P.map PowerSeries.C =
        P.map PowerSeries.C * (ρ g).pmat R⟦X⟧ := by
    simpa only [Matrix.map_mul, pmat_map] using
      congrArg (·.map PowerSeries.C) (h g)
  let H := (1 : Matrix f.I f.I R) ⊗ₖ P
  have hh : H.map PowerSeries.C = (1 : Matrix f.I f.I _) ⊗ₖ P.map PowerSeries.C := by
    ext ⟨i,u⟩ ⟨j,v⟩; by_cases e : i = j <;> simp [H, one_apply, e]
  apply Lift.gate_intertwine _ _ _ _ _ H
  · rw [hh]; exact f.col_intertwine _ h'
  · rw [hh]; exact f.row_intertwine _ h'

lemma moves : Moves C T f σ x y n d m ρ where
  pull g h τ hτ hx hy := by
    rw [pmat_mul_perm, pmat_mul_perm, modes_mul, modes_mul, ← Matrix.mul_assoc,
      deck hx hy, Matrix.mul_assoc, Matrix.mul_assoc, via ρ]
    exact fun k => by rw [← pmat_mul_perm, ← pmat_mul_perm, hτ]
  push g h hx hy := turn_of (deck hx hy g h)
  intertwine := via
  factor I P split comm i k j := by
    have e := via (f := f) (σ := σ) (x := x) (y := y) (n := n) (d := d) (m := m) ρ _ (comm k j)
    replace e := congrArg (fun Z => modes d (P i) * Z * modes d (I j)) e
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← modes_mul, Matrix.mul_assoc,
      split j j, ite_eq_left rfl, Matrix.mul_one] at e
    dsimp only
    rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc (modes d (P i)), ← modes_mul,
      ← Matrix.mul_assoc (P i), split]
    split <;> simp
  trivial hx hy h l := by
    unfold step
    rw [show ⇑ρ = fun _ => 1 from funext h]
    dsimp only
    let ι : G →* Perm U := 1
    have mul := hx.sound.mul ι
    have slot_pow :
        (slot R f.I U f.mark).map PowerSeries.C = slot R⟦X⟧ f.I U f.mark := by
      ext i j : 1
      by_cases e : (f.mark, i) = j <;> simp [slot, one_apply, e]
    rw [(hx.cut_ok _).col_trivial, (hy.cut_ok _).row_trivial, ← slot_pow,
      ← Matrix.transpose_map]
    rw [Lift.gate_const l]
    change modes d _ = 1
    rw [← modes_one]; congr 1
    rw [show ⇑ι = fun _ => 1 from rfl, hx.sound.row_trivial, hx.sound.col_trivial] at mul
    exact mul

theorem laws : Change where
  moves := moves
  norm_turn := norm_turn

end Naturality
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Equiv Matrix
open scoped Alphabet Kronecker

/-! ## Removing extra cold wires

Compare the widening in Exponential.Transport.LoopDress,
and LuteTel (telescope via endomorphisms);
here two sizes and rectangular matrices.
-/

open Jet

section
variable {U V R : Type} [Fintype U] [Fintype V] [CommRing R]

def Jet.graph [DecidableEq V] (R : Type) [CommRing R] (f : U → V) :
    Matrix V U R :=
  (1 : Matrix V V R).submatrix id f

lemma Jet.graph_perm [DecidableEq V] [DecidableEq U] (f : U → V) {p : Perm U} {q : Perm V}
    (h : ∀ x, q (f x) = f (p x)) :
    q.pmat R * graph R f = graph R f * p.pmat R := by
  rw [pmat_mul, mul_pmat]
  ext
  simp [submatrix_apply, Jet.graph, Matrix.one_apply, symm_apply_eq, h]

variable [DecidableEq U] [DecidableEq V]

open CompositeHeights OAI.Analysis.BlockShear

-- Rectangular version of CompositeHeights.double_intertwine + stack_diag_tensor,
-- via the same OAI.Analysis.BlockShear.triple_intertwine.
private lemma doubleRect {W : Type} [Fintype W] [DecidableEq W]
    {A B : Matrix (U × W) (U × W) R} {A' B' : Matrix (V × W) (V × W) R}
    (P : Matrix U V R)
    (h : A * (P ⊗ₖ (1 : Matrix W W R)) = (P ⊗ₖ (1 : Matrix W W R)) * A')
    (g : B * (P ⊗ₖ (1 : Matrix W W R)) = (P ⊗ₖ (1 : Matrix W W R)) * B') :
    let Q := P ⊗ₖ (1 : Matrix (Bool × W) (Bool × W) R)
    (double A B).val * Q = Q * (double A' B').val := by
  intro Q
  have e : Q = ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ (P ⊗ₖ (1 : Matrix W W R))).reindex
      (shuffle true U W) (shuffle true V W) := by
    ext ⟨i, b, y⟩ ⟨j, b', y'⟩
    cases b <;> cases b' <;> simp [Q, shuffle, Matrix.one_apply]
  rw [double_val_triple, double_val_triple, e]
  simp only [reindex_apply, submatrix_mul_equiv]
  rw [OAI.Analysis.BlockShear.triple_intertwine h g]

end

section
variable {M N I : Type*} [Monoid M] [Monoid N] (o : FullOrder I) {len : I → ℕ}

/-- Multiplicative relations through Tune. Compare tune_intertwine in LuteTel. -/
lemma Jet.tune_rel (a : ∀ i, EvaluationDiagram M (len i)) (b : ∀ i, EvaluationDiagram N (len i)) (rev)
    (S : M → N → Prop) (one : S 1 1)
    (mul : ∀ x y z w, S x y → S z w → S (x*z) (y*w))
    (up : ∀ i j, S ((a i).up j) ((b i).up j))
    (dn : ∀ i j, S ((a i).down j) ((b i).down j))
    (hit : ∀ i, S ((a i).hit rev) ((b i).hit rev)) :
    S (tune o a rev) (tune o b rev) := by
  unfold tune
  generalize march o rev = l
  induction l with
  | nil => simpa using one
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mul _ _ _ _ ?_ ih
    apply (a i).play_induct rev (fun j t => S t ((b i).part rev j))
    · rw [EvaluationDiagram.part_last]; exact hit i
    · intro j t h
      rw [EvaluationDiagram.part_castSucc]
      exact mul _ _ _ _ (mul _ _ _ _ (dn i j) h) (up i j)
end

private lemma entry {U V W C R : Type}
    [Fintype U] [Fintype V] [Fintype W] [CommRing R]
    [DecidableEq U] [DecidableEq V] [DecidableEq W] [DecidableEq C]
    {A : Matrix (U × W) (U × W) R} {B : Matrix (V × W) (V × W) R}
    (pad : C × V ≃ U) (i j : C) (x y : V) (p q : W)
    (h : let Q := graph R (fun v => pad (j,v)) ⊗ₖ (1 : Matrix W W R)
         A * Q = Q * B) :
    A (pad (i,x), p) (pad (j,y), q) = if i = j then B (x,p) (y,q) else 0 := by
  by_cases e : i = j <;>
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, graph, Matrix.one_apply,
      Prod.mk.injEq, ite_and, e] using congrArg (fun M => M (pad (i,x), p) (y,q)) h

namespace WindingLayout

variable [Digit] {V : Chapel} {I : Type} {b : TestBlocks V} {a : Hour V I}
    (L : WindingLayout b a) {g : RouteSelection V} {R : Type} [CommRing R]

private abbrev boost (c : L.C) (x : L.Y) := L.rack.main.symm (x,c)

private lemma boost_tags (c : L.C) (x : L.Y) :
    L.rack.full (L.boost c x) = ((L.leaner.rack.full x).1, c) := by
  rw [ArithmeticLayout.full_apply, boost, AddEquiv.apply_symm_apply]
  rfl

private lemma boost_perm (c : L.C) (j : b.B) (p : Perm (L.Tag j)) (x : L.Y) :
    L.rack.permAt j p (L.boost c x) =
      L.boost c (L.leaner.rack.permAt j p x) := by
  apply L.rack.full.injective
  rw [ArithmeticLayout.permAt_eq, ArithmeticLayout.full_perm, boost_tags, boost_tags,
    ArithmeticLayout.permAt_eq, ArithmeticLayout.full_perm]
  rfl

variable {ι : Type} (l : ι → ℕ) (t : ι)

private lemma pad_rep (u : rowReg l L.C t) (j : b.B) (γ : L.G j) (x) :
    L.rep l t j γ (L.pad l t (u,x)) =
      L.pad l t (u,L.leaner.rep l t j γ x) := by
  refine Prod.ext ?_ rfl
  funext k
  exact L.boost_perm (u k) j _ (x.1 k)

namespace Score

variable {L}

private lemma pad_hit (s : L.Score g R) (u : rowReg l L.C t) (j : b.B) (i : b.rank j)
    (rev : Bool) (x) :
    L.repeatBoth l t (s.hit j i rev) (L.pad l t (u,x)) =
      L.pad l t (u,L.leaner.repeatBoth l t (s.leaner.hit j i rev) x) := by
  refine Prod.ext rfl ?_
  funext k
  change (s.hit j i rev (L.boost (u k) (x.1 k), x.2 k)).2 =
    (s.leaner.hit j i rev (x.1 k, x.2 k)).2
  simp only [hit, ArithmeticLayout.hit, ArithmeticLayout.shearAt, ArithmeticLayout.shear_false, boost_tags]
  rfl

private lemma pad_loop (h : Change) (s : L.Score g R) (u : rowReg l L.C t)
    (k : L.Kits) (n : Bool) (c d : ℕ) (rev : Bool) :
    let Q := modes d (graph R fun x => L.pad l t (u,x))
    s.loop k n c l t d rev * Q =
      Q * s.leaner.loop k n c l t d rev := by
  intro Q
  have e (j : b.B) i x y :
      s.step k n c l t d j i x y * Q =
        Q * s.leaner.step k n c l t d j i x y := by
    apply h.moves.intertwine (L.rep l t j)
    exact fun _ => graph_perm _ (L.pad_rep l t u j _)
  apply tune_rel _ _ _ _ (fun A B => A * Q = Q * B)
  · rw [Matrix.one_mul, Matrix.mul_one]
  · intro _ _ _ _ a b
    rw [Matrix.mul_assoc, b, ← Matrix.mul_assoc, a, Matrix.mul_assoc]
  · intros; apply e
  · intros; apply e
  · rintro ⟨j,i⟩
    simp only [song, pulse, pmat_prodCongr, pmat_refl, Q, modes]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul,
      graph_perm _ (pad_hit l t s u j i rev)]

end Score
end WindingLayout

theorem Jet.Cold.of_prerequisites (h : Change) : Cold := by
  intro _ V I b a L g R _ s k n c ι l t d u v x y p q
  refine entry _ _ _ _ _ _ _ ?_
  apply doubleRect
  · exact s.pad_loop l t h v k n c d _
  · exact s.pad_loop l t h v k n c d _

theorem Jet.Change.of_prerequisites : Change := Naturality.laws

namespace WindingLayout

variable [Digit] {V : Chapel} {I : Type} {b : TestBlocks V} {a : Hour V I}
    (L : WindingLayout b a) {ι : Type} (l : ι → ℕ) (t : ι)

private lemma pinpoint_rep (j) (γ : L.G j) (z) :
    let r := L.pinpoint l t j z
    L.pinpoint l t j (L.rep l t j γ z) = (r.1, L.active l t j γ r.2) := by
  let p := L.finger j (L.red j γ)
  change L.pinpoint l t j ((fun i => L.rack.permAt j p (z.1 i)), z.2) = _
  dsimp only [pinpoint, coe_fn_mk]
  simp only [ArithmeticLayout.permAt_eq, ArithmeticLayout.full_perm, Pi.mulSingle_eq_same]
  refine Prod.ext (funext fun i => Prod.ext rfl (Prod.ext rfl (funext fun k => ?_))) rfl
  simp [k.2]

end WindingLayout

theorem Jet.ActiveStep.of_prerequisites (h : Change) : ActiveStep := by
  intro _ V I b a L g R _ s k n c ι l t d j i p q M pad u v x y e f
  classical
  refine entry _ _ _ _ _ _ _ ?_
  apply h.moves.intertwine
  intro γ
  refine graph_perm _ (fun z => (L.pinpoint l t j).injective ?_)
  rw [L.pinpoint_rep]
  simp [pad]

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

/-! ## Restriction -/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open MarkedSystems Equiv Matrix

variable {A G R X : Type} [CommRing A] [Algebra ℚ A] [Group G] [Fintype G] [CommRing R]
    {C : PuncturedLineData A} {T : Torsor C.B G} {b : A →+* qbar} {z : Island C T b}
    {s : Square z.F} {f : Kit C T} [DecidableEq X]

private lemma matches_beat (h : z.Flies s f)
    {σ : qbar →+* R} {x : z.F →+* R} (ha : x.comp z.root = σ)
    (ρ : G →* Perm X) (i : f.I) (j : s.kit.I) :
    beat ρ (price σ (x.comp z.inc) ∘ f.F i) =
      beat (ρ.comp z.H.subtype) (price σ x ∘ s.kit.F j) ∧
    beat ρ (price σ (x.comp z.inc) ∘ f.F' i) =
      beat (ρ.comp z.H.subtype) (price σ x ∘ s.kit.F' j) := by
  subst σ
  constructor <;> symm
  all_goals
    refine Fintype.sum_of_injective _ Subtype.val_injective _ _ ?_ ?_
    · intro g hg
      have ⟨e, e'⟩ := h.support x i (show g ∉ z.H from fun h => hg ⟨⟨g,h⟩, rfl⟩)
      simp only [Function.comp_apply, e, e', zero_smul]
    · intro g
      have ⟨e, e'⟩ := h.restrict x i g
      simp [e, e', -RingHom.coe_comp]

theorem restriction : Restriction := by
  intro A G R _ _ _ _ _ C T b z s f g h σ x y hx hy X _ _ ρ n d m
  have hb {w : z.F →+* R} (hw : w.comp z.root = σ) (δ : R) :
      (slide (C.map b) z.F w δ).comp z.root = PowerSeries.C.comp σ := by
    rw [← hw]
    exact RingHom.ext (slide_origin _ _ w δ)
  have : Unique f.I := ⟨⟨f.mark⟩, fun i => h.single.elim ..⟩
  have : Unique s.kit.I := inferInstanceAs (Unique Unit)
  let e : s.kit.I × X ≃ f.I × X := (Equiv.ofUnique _ _).prodCongr (.refl _)
  have aux : ∀ M N : Matrix (X × Fin d) (X × Fin d) R,
      M * modes d 1 = modes d 1 * N → M = N := by simp
  apply aux
  unfold step
  rw [RingHom.comp_apply, RingHom.comp_apply, g.coord]
  refine Lift.gate_intertwine _ _ _ _ _ (e.pmat R) ?_ ?_
  · rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, pmat_map, pmat_mul]
    ext ⟨i,u⟩ v : 1
    rw [Parts.col_apply, submatrix_apply, Parts.col_apply, cut, cut, ← g.slide_inc,
      (matches_beat h (hb hx _) ρ i (e.symm (i,u)).1).2]
    rfl
  · rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, pmat_map, mul_pmat]
    ext u ⟨j,v⟩ : 1
    rw [Parts.row_apply, submatrix_apply, Parts.row_apply, cut, cut, ← g.slide_inc,
      (matches_beat h (hb hy _) ρ (e (j,v)).1 j).1]
    rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
