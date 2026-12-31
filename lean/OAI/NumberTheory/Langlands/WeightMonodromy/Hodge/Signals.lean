module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Endgames
public import OAI.NumberTheory.Langlands.PageMatrix.Block

/-!
# The center defect signal

We apply archive Jensen in a trip trial, then evaluate reply matrices
at the center. Tiny errors drop out. Short coefficients become units.
The resulting graph reading is the signal of a triangular diagram.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
open Filter Topology PageMatrix

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]
  {r : Rules p A} {B : Blocks p} {t : Run} {J : ℕ} {ρ : Reel} {Z : Type}

namespace Board
variable (D : Board A B t J ρ) {K L M : Type}

lemma col_apply (m : ρ.Series (Matrix K L A)) (i j) :
    D.col m i j = D.eval (fun n h => m n h j i) := rfl

lemma col_add (a b : ρ.Series (Matrix K L A)) :
    D.col (fun n m => a n m + b n m) = D.col a + D.col b := by
  ext
  exact map_add D.eval _ _

lemma col_mul [Fintype L] (a : ρ.Series (Matrix K L A)) (b : ρ.Series (Matrix L M A)) :
    D.col (fun n m => a n m * b n m) = D.col b * D.col a := by
  ext i j
  simp only [Matrix.mul_apply, col_apply, ← map_mul, ← map_sum]
  congr 1
  ext
  simp [Finset.sum_apply, mul_comm]

lemma col_smul [DecidableEq L] [Fintype L] (c : ρ.Series A)
    (a : ρ.Series (Matrix K L A)) :
    D.col (fun n m => c n m • a n m) = diagConst (D.eval c) * D.col a := by
  ext
  rw [diagConst, Matrix.diagonal_mul, col_apply, col_apply, ← map_mul]
  rfl

lemma col_none :
    D.col (fun _ _ => Matrix.single (none : B.U) () 1) = prj B.noneU := by
  ext i j
  cases i
  cases j
  · exact map_one D.eval
  · exact map_zero D.eval

lemma col_one [DecidableEq K] :
    D.col (fun _ _ => (1 : Matrix K K A)) = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    rw [col_apply]
    simp only [Matrix.one_apply_eq]
    exact map_one D.eval
  · rw [col_apply]
    simp only [Matrix.one_apply, ite_eq_right h, ite_eq_right (Ne.symm h)]
    exact map_zero D.eval

lemma CenterOK.col_eq {D : Board A B t J ρ} (ok : D.CenterOK r)
    {ε : ℕ → ℝ} (hε : Tendsto ε t.u.f (𝓝 0))
    (a b : ρ.Series (Matrix K L A))
    (h : ∀ᶠ n in t.u.f, ∀ m, r.Near (t.s n) (ε n) .center (a n m) (b n m)) :
    D.col a = D.col b := by
  ext
  rw [col_apply, col_apply, ← sub_eq_zero, ← map_sub]
  exact ok.tiny hε _ (h.mono fun _ hn m => hn m _ _)

lemma Sound.col_eq {D : Board A B t J ρ} (ok : D.Sound) (a b : ρ.Series (Matrix K L A))
    (h : ∀ᶠ n in t.u.f, ∀ m, a n m = b n m) :
    D.col a = D.col b := by
  ext
  rw [col_apply, col_apply]
  exact ok.eval_congr (h.mono fun _ hn => funext fun m => by rw [hn])

lemma commute_jack (d) (c : ρ.Series A) : Commute (D.eval c) (D.jack d) :=
  (Commute.all _ _).map D.eval

/-- The triangular center diagram. -/
structure Diagram (Z : Type) [Fintype Z] where
  q₀ : Matrix B.Y B.U D.R
  slope : Matrix Z B.Y D.R
  α : D.R
  α_unit : IsUnit α
  α_commute : Commute α (D.jack t.yBits)
  corner : q₀ * inc B.someU = diagConst α
  defect : Matrix Z Unit D.R
  split : ∃ f : Matrix Unit Z D.R, f * defect = 1
  comm (i d) : Commute (defect i ()) (D.jack d)

variable {D} [Fintype Z]

namespace Diagram
variable (g : D.Diagram Z)

def q := diagConst (D.jack t.yBits) * g.q₀

def f (d : t.Bits) := g.defect * diagConst (D.jack d)

def zed (d) := g.slope * g.q + g.f d * prj B.noneU

def graph (d : t.Bits) (z : Z ↪ B.Ax J) : B.Sq J D.R :=
  D.pad + block (B.iy J) (B.iu J) g.q + block z (B.iu J) (g.zed d)

end Diagram

end Board

namespace Archive
open Board

/-- Using pointwise choice, build a diagram on the center board.
Any extra property of defect columns can be passed alongside.
We need a promise that the evaluated defect is split. -/
lemma diagram_of_center {D : Board A B t J ρ} (ok : D.CenterOK r) (sound : D.Sound)
    [Fintype Z] (d : t.Bits) (w : ℕ → Reply A B Z)
    {ε : ℕ → ℝ} (hε : Tendsto ε t.u.f (𝓝 0))
    (P : ℕ → Matrix Unit Z A → Prop)
    (center : ∀ᶠ n in t.u.f, r.Center B (t.s n) (ε n) (d.count n) (P n) (w n))
    (split : ∀ e, (∀ᶠ n in t.u.f, ∀ m : ρ.M n, P n (e n m)) →
      ∃ f : Matrix Unit Z D.R, f * D.col e = 1) :
    ∃ (g : D.Diagram Z) (e : ρ.Series (Matrix Unit Z A)),
      (∀ᶠ n in t.u.f, ∀ m, P n (e n m)) ∧ g.defect = D.col e ∧
      D.col (fun n m => (w n).y (ρ.label n m)) = g.q ∧
      D.col (fun n m => (w n).z (ρ.label n m)) = g.zed d := by
  choose! Q₀ R α e he using fun n (hn : _) (m : ρ.M n) =>
    (show r.Center B (t.s n) (ε n) (d.count n) (P n) (w n) from hn) (ρ.label n m)
  have prop : ∀ᶠ n in t.u.f, ∀ m, P n (e n m) :=
    center.mono fun n hn m => (he n hn m).2.1
  let g : D.Diagram Z := {
    q₀ := D.col Q₀
    slope := D.col R
    α := D.eval α
    α_unit := ok.short hε _ (center.mono fun n hn m => (he n hn m).1)
    α_commute := D.commute_jack ..
    corner := by
      rw [mul_inc]
      change D.col (fun n m => (Q₀ n m).submatrix some id) = _
      refine (sound.col_eq _ (fun n m => α n m • 1)
        (center.mono fun n hn m => (he n hn m).2.2.1)).trans ?_
      rw [D.col_smul, D.col_one, Matrix.mul_one]
    defect := D.col e
    split := split _ prop
    comm := fun _ _ => D.commute_jack ..
  }
  let c (d : t.Bits) : ρ.Series A := fun n _ => (p : A) ^ ((t.s n).b - d.count n)
  let Q n m := c t.yBits n m • Q₀ n m
  let S n m := c d n m • Matrix.single (none : B.U) () (1 : A)
  have eq : D.col Q = g.q := D.col_smul _ _
  refine ⟨g, e, prop, rfl, ?_, ?_⟩
  · exact (ok.col_eq hε _ Q (center.mono fun n hn m => (he n hn m).2.2.2.1)).trans eq
  · refine (ok.col_eq hε _ (fun n m => Q n m * R n m + S n m * e n m)
        (center.mono fun n hn m => ?_)).trans ?_
    · rw [Matrix.smul_mul (c d n m) _ (e n m)]
      exact (he n hn m).2.2.2.2
    · have es : D.col S = diagConst (D.jack d) * prj B.noneU := by
        rw [← D.col_none]
        exact D.col_smul _ _
      rw [D.col_add, D.col_mul, D.col_mul, eq, es, ← Matrix.mul_assoc]
      rfl

/-- Split defect if some linear combination is short. -/
lemma split {D : Board A B t J ρ} (ok : D.CenterOK r)
    [Fintype Z] (e : ρ.Series (Matrix Unit Z A))
    {ε} (hε : Tendsto ε t.u.f (𝓝 0))
    (hu : ∀ᶠ n in t.u.f, ∀ m, ∃ v : Matrix Z Unit A,
      r.short (t.s n) (ε n) ((e n m * v) () ())) :
    ∃ f : Matrix Unit Z D.R, f * D.col e = 1 := by
  obtain ⟨v, hv⟩ := t.u.eventually_exists.mp (hu.mono fun _ hn => Classical.skolem.mp hn)
  obtain ⟨u, eq⟩ := ok.short hε (fun n m => (e n m * v n m) () ()) hv
  refine ⟨diagConst (↑u⁻¹ : D.R) * D.col v, ?_⟩
  rw [Matrix.mul_assoc, ← D.col_mul]
  ext ⟨⟩ ⟨⟩
  rw [Matrix.one_apply_eq, diagConst, Matrix.diagonal_mul, D.col_apply, ← eq,
    Units.inv_mul]

variable {i : Fin B.r} {s : Archive r B t i J} {η : ℝ}

lemma Trial.diagram [Fintype Z] {z : Z ↪ B.Ax J} {Θ : ℕ → Matrix B.X Z A}
    {x : s.D.S} (hx : s.Trial z Θ η x) (d : t.Bits)
    {ε} (hε : Tendsto ε t.u.f (𝓝 0))
    (P : ℕ → Matrix Unit Z A → Prop)
    (test : Tests r t i Θ ε (fun n => r.Center B (t.s n) (ε n) (d.count n) (P n)))
    (short : ∀ n e, P n e → ∃ v : Matrix Z Unit A, r.short (t.s n) (ε n) ((e * v) () ())) :
    ∃ (l : s.reel.L) (g : s.E.Diagram Z),
      target B t - η ≤ pairing (s.grade x) ((s.E.read l).pos (g.graph d z)) ∧
      ∃ e, (∀ᶠ n in t.u.f, ∀ m, P n (e n m)) ∧ g.defect = s.E.col e := by
  obtain ⟨l, w, hw, pair⟩ := hx.grade_cap hε test
  obtain ⟨g, e, he, de, ey, ez⟩ := diagram_of_center s.centerOK s.es d w hε P hw
    (fun e he => split s.centerOK e hε (he.mono fun _ hn m => short _ _ (hn m)))
  rw [Board.cap, ey, ez] at pair
  exact ⟨l, g, pair, e, he, de⟩

lemma signalW (s : Archive r B t i J) (d : t.Bits)
    {ε} (hε : Tendsto ε t.u.f (𝓝 0))
    (test : Tests r t i (fun _ => 1) ε (fun n => r.CenterW B (t.s n) (ε n) (d.count n))) :
    ∃ (l : s.reel.L) (g : s.E.Diagram B.X),
      target B t - 0 ≤ pairing (s.grade s.x) ((s.E.read l).pos (g.graph d (B.ix J))) := by
  obtain ⟨l, g, pair, -⟩ := s.trial.diagram d hε _ test (fun _ _ h => h)
  exact ⟨l, g, pair⟩

lemma Trial.signalE {Θ : ℕ → Matrix B.X (Fin J) A} {x : s.D.S}
    (hx : s.Trial (B.iz J) Θ η x) (d : t.Bits) (a : Fin J)
    {ε} (hε : Tendsto ε t.u.f (𝓝 0))
    (test : Tests r t i Θ ε (fun n => r.CenterE B (t.s n) (ε n) a (d.count n))) :
    ∃ (l : s.reel.L) (g : s.E.Diagram (Fin J)),
      target B t - η ≤ pairing (s.grade x) ((s.E.read l).pos (g.graph d (B.iz J))) ∧
      IsUnit (g.defect a ()) ∧ ∀ b, b ≠ a → g.defect b () = 0 := by
  obtain ⟨l, g, pair, e, he, de⟩ := hx.diagram d hε _ test (by
    rintro n _ ⟨u, hu, rfl⟩
    exact ⟨Matrix.single a () 1, by simpa⟩)
  refine ⟨l, g, pair, ?_⟩
  rw [de]
  constructor
  · apply s.centerOK.short hε
    filter_upwards [he] with n hn m
    obtain ⟨_, hu, eq⟩ := hn m
    simpa [eq] using hu
  · intro b hba
    rw [col_apply, ← map_zero s.E.eval]
    apply s.es.eval_congr
    filter_upwards [he] with n hn
    funext m
    obtain ⟨_, _, eq⟩ := hn m
    simp [eq, hba.symm]

end Archive

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
