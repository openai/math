module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Repair.Ladder
import OAI.NumberTheory.Langlands.CpxCost
import OAI.NumberTheory.Langlands.PriceCost
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.DG.Component
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.DG.Scope

/-!
# Price of the comparison

The left extension has a Lan map to the raw diagram on the half-line. Its
vertex costs on the whole segment are small: at the left box they vanish;
at further vertices, apply the cube estimate and propagate inductively.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Repair

open _root_.CategoryTheory DG Probe
open CategoryTheory.Limits

set_option backward.isDefEq.lazyProjDelta false

variable {A : DGCat.{0}} [Stable A] (P : Price A.triCat)

-- Cost escape through any one cell.
private lemma escape {D : DGCat.{0}} {X Y : Enh (tw D) A} (f : X ⟶ Y)
    (T : (tw D).Obj) (i : T.idx) {δ B : ℝ}
    (z : IsZero (X.ob T)) (tiny : P.mass (Y.ob T) ≤ δ) (hb : 0 ≤ B)
    (cheap : ∀ j, j ≠ i → P.cost (atV f (tw.single D (T.term j))) ≤ B) :
    P.cost (atV f (tw.single D (T.term i))) ≤ δ + Fintype.card T.idx * B := by
  classical
  obtain ⟨K, g, t⟩ := ((tw D) ⇉ A).triCat.cone f
  change Enh (tw D) A at K
  have eq (v) : P.cost (atV f v) = P.mass (K.h.obj v) :=
    P.cost_eq ((vert A v).exact t)
  have tot : P.mass (K.h.obj T) ≤ δ := by
    have e : A.triCat.ext (X.ob T) (Y.ob T) (K.h.obj T) :=
      ((vert A T).exact t).ext
    exact (P.mass_iso (e.iso₂ z).some.symm).trans_le tiny
  rw [eq]
  apply (P.mass_tw_cell K.exact T i).trans
  apply add_le_add tot
  calc
    _ ≤ ∑ _j ∈ Finset.univ.erase i, B :=
      Finset.sum_le_sum fun j hj => by rw [← eq]; exact cheap j (Finset.mem_erase.mp hj).1
    _ ≤ ∑ _j : T.idx, B := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset ..) fun _ _ _ => hb
    _ = _ := by simp

variable {d : Unit → ℕ} {L R : Unit → ℤ}

variable {G : Diag (shape ℤ d) A} {F : Raw d A}
variable {P} {δ φ : ℝ}

private abbrev Mask (d : Unit → ℕ) := Fin (d () + 1) → Bool

private abbrev lev (d : Unit → ℕ) (x : Unit → ℤ) : Mask d → Unit → ℤ :=
  Koszul.level d x () 1

private lemma ok (d : Unit → ℕ) {x} (hx : L ≤ x) (i) : L ≤ lev d x i :=
  hx.trans (Koszul.le_level _ _ _ zero_le_one _)

private def Rule (d : Unit → ℕ) (L R : Unit → ℤ) (δ : ℝ) (w : ∀ x, L ≤ x → ℝ) : Prop :=
  ∀ x (hx : x ∈ Set.Ico L R) i (B : ℝ), 0 ≤ B →
    (∀ j, j ≠ i → w (lev d x j) (ok d hx.1 _) ≤ B) →
    w (lev d x i) (ok d hx.1 _) ≤ δ + Fintype.card (Mask d) * B

private lemma rule (lift : (cells d L A).Full) (g : Trace L G F)
    (q : Quiet L R P F φ δ) :
    Rule d L R δ (fun x hx => P.cost (cornerMap g x hx)) := by
  intro x hx i B hb cheap
  let X := (frame d L A).obj ((raw d A).obj G)
  let Y := (frame d L A).obj F
  obtain ⟨f, hf⟩ := (cells d L A).map_surjective (X := X) (Y := Y) g
  let T : (cpx (SubLine d (Set.Ici L))).Obj :=
    cpx.scope _ (ks d x () (show (0:ℤ) ≤ 1 from zero_le_one)) (ok d hx.1)
  have eq (j : Mask d) :
      P.cost (cornerMap g (lev d x j) (ok d hx.1 _)) =
      P.cost (atV f (tw.single _ (T.term j))) := by
    subst g
    exact congrArg P.cost (atV_pull (tw.ι _).bar f (T.cell j))
  exact (eq i).trans_le (escape P f T i (kills G x () zero_le_one) (q.cube x hx) hb
    (fun j ne => (eq j).symm.trans_le (cheap j ne)))

private abbrev full (d : Unit → ℕ) : Mask d := fun _ => true

private lemma lev_full (d : Unit → ℕ) (x) :
    lev d x (full d) () = x () + d () + 1 := by
  simp [lev, Koszul.level, axis_here, Koszul.weight, full, add_assoc]

private lemma lev_lt {i : Mask d} (hi : i ≠ full d) (x) :
    lev d x i () < lev d x (full d) () := by
  simp only [lev, Koszul.level, Pi.add_apply, axis_here, add_lt_add_iff_left]
  apply Finset.sum_lt_sum
  · intro j _
    cases e : i j <;> simp [Koszul.weight, full, e]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
    have : i j = false := by simpa [full] using hj
    exact ⟨j, Finset.mem_univ _, by simp [Koszul.weight, full, this]⟩

private def coeff (d : Unit → ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => 1 + Fintype.card (Mask d) * coeff d n

private lemma pos (d : Unit → ℕ) (n) : 0 < coeff d n := by
  induction n <;> rw [coeff] <;> positivity

private lemma propagate (hd : 0 ≤ δ) {w} (rule : Rule d L R δ w)
    (base : ∀ x (hx : x ∈ box d L), w x (base_le hx) = 0)
    (n : ℕ) (x) (hx : L ≤ x) (hr : x () ≤ R () + d ())
    (hn : x () < L () + n) :
    w x hx ≤ coeff d n * δ := by
  induction n generalizing x with
  | zero => exfalso; have : L () ≤ x () := hx (); omega
  | succ n ih =>
    by_cases left : x () ≤ L () + d ()
    · rw [base x (fun | () => ⟨hx (), left⟩)]
      exact mul_nonneg (pos _ _).le hd
    let y := fun _ : Unit => x () - d () - 1
    have hy : y ∈ Set.Ico L R := by
      have hy1 : L () ≤ y () := by dsimp [y]; omega
      have hy2 : y () < R () := by dsimp [y]; omega
      refine ⟨fun | () => hy1, lt_of_le_not_ge (fun | () => hy2.le) ?_⟩
      exact fun h => hy2.not_ge (h ())
    have eq : lev d y (full d) = x := by
      funext ⟨⟩; rw [lev_full]; change (x () - d () - 1) + d () + 1 = x (); omega
    have t := rule y hy (full d) _ (mul_nonneg (pos d n).le hd) fun j hj => by
      have lt := lev_lt hj y
      rw [eq] at lt
      exact ih _ _ (lt.le.trans hr) (by omega)
    simpa only [eq, coeff, add_mul, one_mul, mul_assoc] using t

/-- Uniform heat allowance. -/
public def heat (d : Unit → ℕ) (L R : Unit → ℤ) : ℝ :=
  coeff d ((R () + d () - L ()).toNat + 1)

public lemma heat_pos (d : Unit → ℕ) (L R : Unit → ℤ) : 0 < heat d L R :=
  pos ..

public lemma trace_cost (lift : (cells d L A).Full) (hd : 0 ≤ δ)
    (q : Quiet L R P F φ δ) (g : Trace L G F) (h : LeftIso g)
    (x) (hx : L ≤ x) (hr : x () ≤ R () + d ()) :
    P.cost (cornerMap g x hx) ≤ heat d L R * δ :=
  propagate hd (rule lift g q) (fun _ hx => P.cost_eq_zero_iff.mpr (h _ hx)) _ x hx hr (by omega)

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Repair
