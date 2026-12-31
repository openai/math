module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Salary.Spout
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Diorama
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Paycheck
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Loft
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Balanced.Tricolor
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Rating
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.TestCone

/-!
# Plane charges present valid Reactor signs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Salary

open Entangle Reactor Hull Spindle Var ED ED.Code Down _root_.MeasureTheory
open scoped Ac

variable {M : ModeAlg} {w : Tree} {Λ : Type}
open Matrix

def keys (x : w.pos → ℤ) : Keys w.channel := Matrix.of fun i j =>
  if i=j.2 then x j.1 else 0

lemma keys_full {x : w.pos → ℤ} (h : ∀ i, x i = 1 ∨ x i = -1) : Full (keys x) := by
  intro p hp
  obtain ⟨k⟩ := (inferInstance : Nonempty w.pos)
  funext i
  have := congrFun hp (k, i)
  rcases h k with hx | hx <;> simpa [vecMul, dotProduct, keys, hx] using this

lemma word_symm {τ : BaseToll Λ} (h : ∀ l, (τ l).IsSymm)
    (j : w.pos → Λ) : (wordToll τ w j).IsSymm := by
  ext ⟨i, p⟩ ⟨k, q⟩
  by_cases e : i=k
  · subst k; simpa [wordToll] using (h (j i)).apply p q
  · simp [wordToll, e, Ne.symm e]

lemma toll_keys {x : w.pos → ℤ} (h : ∀ i, x i = 1 ∨ x i = -1)
    (τ : BaseToll Λ) (r : LeafBox Λ w) :
    entries (toll (keys x) (wordToll τ w r.1)) = r.T τ := by
  classical
  have a (k i q) : (keys x * wordToll τ w r.1) k (i, q) =
      x i * τ (r.1 i) k q := by
    simp [keys, wordToll, mul_apply, Fintype.sum_prod_type]
  have b (p q) : toll (keys x) (wordToll τ w r.1) p q = ∑ i, τ (r.1 i) p q := by
    rw [toll, mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [a, transpose_apply]
    rcases h i with e|e <;> simp [keys, e]
  funext i; fin_cases i <;> simp [entries, b, LeafBox.T, LeafBox.ofToll]

def reach (x : w.pos → ℤ) (W : W₂) := W.pull (mp (keys x))

private abbrev base (M : ModeAlg) (w : Tree) : Grip M w := ⟨1, [1]⟩

variable [Division] {G : Ac.{0}} [Abel G] [Measured G]
    {S : Atelier G (Ticket M w)} {A : Diagram w.channel G}
    {F : Cloth S A} [F.Still]
    {Ω : Type} [MeasurableSpace Ω] {r : Reel F Ω}

lemma value_nonneg (hr : r.Valid) (x : w.pos → ℤ) (ω) :
    0 ≤ r.read 1 x ω :=
  (hr.qualified _).pos (base _ _) 1 0 _

lemma value_integrable (hr : r.Valid) (x : w.pos → ℤ) :
    Integrable (r.read 1 x) r.m.measure :=
  (hr.shot (base _ _) 1 0 (wall x)).int

private lemma ray (hr : r.Valid) (x : w.pos → ℤ) (u : Fin 2 → ℝ) (W : W₂) (hW : RealEntries W) :
    Rated r.m.measure (fun E ↦ r.m.cell E (reach x W))
      (F.val ((base M w).shot (u 0) (u 1)) (reach x W))
      (fun ω ↦ read3 (numbers W) (probe 0 u) * r.read 1 x ω) := by
  have e : (fun ω ↦ r.score ω ((base M w).shot (u 0) (u 1)) (reach x W)) =
      (fun ω ↦ read3 (numbers W) (probe 0 u) * r.read 1 x ω) := by
    funext ω
    rw [reach, (hr.qualified ω).toBalanced.plane _ _ _ x _ hW _ (by simp [keys])]
    congr 1
    simp [read3_apply, numbers, probe_apply, vecMulVec_apply]
    ring
  rw [← e]
  exact hr.shot ..

variable {C : Ac.{0}} [Abel C] [Measured C] [Tensor C] [LengthComplete C]
    {Z : C} {s : Studio M Z}

/-- Each plane test is a ticket and receives correct Loom prices at all plane widths. -/
lemma on_plane (hr : r.Valid) (x : w.pos → ℤ) (t : S.Stock (F.m 0))
    (hs : s.Valid) {Y : Test₂} (hY : Y ∈ tests (Fin 2)) :
    ∃ k : Ticket M w,
      (∀ c U, s.reg w c U →
        k.degree s c U = (s.d w c 1).deg U (Ledger.repeatTest w Y)) ∧
      (∀ W, RealEntries W →
        Rated r.m.measure (fun E ↦ r.m.cell E (reach x W))
          (F.val k (reach x W))
          (fun ω ↦ read3 (numbers W) Y * r.read 1 x ω)) := by
  obtain ⟨u, e⟩ := psd_decompose (hY 0)
  rw [Fin.sum_univ_two] at e
  let v (n) := (base M w).shot (u n 0) (u n 1)
  let k : Ticket M w := ⟨1, (v 0).probes ++ (v 1).probes⟩
  refine ⟨k, ?_, ?_⟩
  · intro c U h
    change (s.d w c 1).deg U k.test = _
    rw [← (s.d w c 1).deg_sym (by rwa [hs.common]) (Ledger.repeatTest _ _)]
    apply hs.only w c 1 h
    have tr : sym (Ledger.repeatTest w Y) 0 =
        (sym Y 0).submatrix Prod.snd Prod.snd := by
      ext; rfl
    rw [tr, e]
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [k, v, rods, Ticket.test]
    fin_cases a <;> fin_cases b <;> simp [probe_apply, vecMulVec_apply, castRay_apply]
  · intro W hW
    have val : F.val k (reach x W) =
        F.val (v 0) (reach x W) + F.val (v 1) (reach x W) := by
      funext U
      exact Currency.Legal.append
        (t.currency (F.m (reach x W)) U) 1 (v 0).probes (v 1).probes
    rw [val]
    have charge : read3 (numbers W) Y =
        read3 (numbers W) (probe 0 (u 0)) + read3 (numbers W) (probe 0 (u 1)) := by
      rw [show read3 (numbers W) Y = read3 (numbers W) (sym Y) by
        simp [read3_apply, sym_apply]; ring]
      simp [read3_apply, e, probe_apply]
      ring
    simp only [charge, add_mul]
    exact (ray hr x (u 0) W hW).add (ray hr x (u 1) W hW)

variable [MeasurableSpace Λ] {l : Ledger Λ Z} {f : AF G C}
    {y : Lens f (A 0) (w.eval Z)}

omit [Division] in
lemma silver {X : G} {y : Lens f X (w.eval Z)}
    (a : Shell y (s.reg w)) (hl : l.Valid s) :
    Silver y (l.meter w) where
  exact := a.exact
  faith := a.toTightAF.faithful
  stock := a.dense
  one _ := (a.iff_range .one _).mp (hl.regular ..)
  splits c U := hl.splits ((a.iff_range c _).mpr ⟨U, rfl⟩)
  prod := hl.prod w

omit [Division] in
lemma measurable_rowg : Measurable (LeafBox.g (Λ:=Λ) (w := w)) :=
  Record.meas_g

omit [Division] in
lemma measurable_earn (Y : Test₂) :
    Measurable (fun s : LeafBox Λ w ↦ read3 s.g Y) := by
  have h := measurable_rowg (Λ:=Λ) (w := w)
  unfold read3; dsimp
  fun_prop

lemma allowance (hs : s.Valid) (hl : l.Valid s)
    {τ a₀} (cal : l.Calibrated a₀ τ)
    {b : Charts (w.eval Z)}
    (hb : ∀ c, l.Salaried s w c (b c))
    (a : S.Illustration (F.m 0) s y)
    (hr : r.Valid) {row} (record : Recorded y (l.meter w) r.m row)
    (x : w.pos → ℤ) (c) :
    Allowance y r.m (reach x) (LeafBox.g ∘ row) (r.read 1 x) c (b c) := by
  have t := a.shell.toTightAF
  have reg c U : s.reg w c ((y.col c).cut U) :=
    (a.shell.iff_range c _).mpr ⟨U, rfl⟩

  obtain ⟨bank, fund⟩ := funded_of y _ t (silver a.shell hl) (by
    intro c U
    obtain ⟨ν, h, _⟩ := (hb c).wage (reg c U)
    exact ⟨ν, h⟩)
  refine ⟨t, fun U ↦ by rw [(hb c).common, a.shell.iff_range], ?_⟩
  intro Y hY
  obtain ⟨k, ek, rated⟩ := on_plane hr x a.toStock hs hY
  let u (s : LeafBox Λ w) := read3 s.g Y
  have cover : bank.Covers u := fund.covers a.shell.dense (by
    have j i (z : ℝ) : Integrable (fun s ↦ s.g i * z) (l.measure w) :=
      ((cal.second w i).integrable (by norm_num)).mul_const z
    exact ((j _ _).add (j _ _)).add (j _ _))
  refine ⟨bank.toll cover, k, fun U ↦ ?_, fun W h ↦ ?_⟩
  · obtain ⟨ν, h, e⟩ := (hb c).wage (reg c U)
    rw [Chart.d, e, twist_d, a.charge, ek c _ (reg _ _), fund.unique h, bank.toll_tax]
  · have d : (fun ω ↦ dividend ((LeafBox.g ∘ row) ω) (r.read 1 x ω) W Y) =
        (fun ω ↦ read3 (numbers W) Y * r.read 1 x ω) + u ∘ row := by
      funext ω
      simp [dividend, read3_apply, u]
      ring
    rw [d]
    exact rated_all (record.registers t fund) record.meas cover (measurable_earn Y) (rated W h)

end OAI.NumberTheory.Langlands.FundamentalCurve.Salary
