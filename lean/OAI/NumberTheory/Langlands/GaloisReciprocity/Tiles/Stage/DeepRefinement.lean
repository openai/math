module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Anchor
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pixel.PixelOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
import OAI.NumberTheory.Langlands.FlagOps

/-!
# Refining very deep readings using the static reductions
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Stage

open Real

/-- Consequence for synthesis on a stage. -/
structure FullKit {M : Mission} (L : Stage M) (C : ℕ) (T : ℝ) : Prop where
  positive (n N J : ℕ) [NeZero n] [NeZero N] (range : FullRange C T n N J) :
    ∃ A : Alphabet, ∀ θ : Fin J → ℝ, (∀ j, N * |θ j| ≤ n * exp T) →
      ∀ (b : Band), FitsBand T b → ∀ R ∈ Set.Icc 1 (exp T),
        L.Synth .high b C T R N J A
          (fun i => bare n N (L.dir .high b M.d i) θ)
  negative_any (n : ℕ) [NeZero n] (lo : C*T ≤ log n) (hi : log n ≤ exp T)
      (V : Alphabet) (size : log (Nat.card V) ≤ log n) (u : V → ℝ) (bound : ∀ z, |u z| ≤ 1) :
    ∃ A : Alphabet, ∀ (b : Band), FitsBand T b → ∀ R ∈ Set.Icc 1 (exp T),
      L.Synth .low b C T R n 1 A
        (fun i => hide V n (L.dir .low b M.d i) u)

lemma FullKit.negative {M : Mission} {L : Stage M} {C : ℕ} {T : ℝ} (self : L.FullKit C T)
    (n : ℕ) [NeZero n] (lo : C*T ≤ log n) (hi : log n ≤ exp T) :
    ∃ A : Alphabet, ∀ (b : Band), FitsBand T b → ∀ R ∈ Set.Icc 1 (exp T),
      L.Synth .low b C T R n 1 A
        (fun i => hide (letter n) n (L.dir .low b M.d i) (fraction n)) :=
  self.negative_any n lo hi (letter n) (by rw [letter_card]) (fraction n) (fraction_abs n)

variable {M : Mission} {L : Stage M} {s : Side} {b : Band}

/-- Transfer a stub via a static estimate on every pixel. -/
lemma Stub.of_static {A B A' B' : Alphabet}
    {x : L.pane s b → L.S.Flag A} {y : L.pane s b → L.S.Flag A'}
    {cost cost' R err err' δ : ℝ} (law : L.F.SlotLaw)
    (q : Port (A'.prod B') (A.prod B))
    (old : L.Stub s b cost' R err'
      ((L.slot s b).run (.left _ B') ((L.pix s b).paint L.F y)))
    (bound : ∀ i, dist (L.S.run (.left _ B) (x i))
      (L.S.run ((Port.left _ B').trans q) (y i)) ≤ δ)
    (hcost : cost' ≤ cost) (herr : δ + err' ≤ err) :
    L.Stub s b cost R err
      ((L.slot s b).run (.left _ B) ((L.pix s b).paint L.F x)) := by
  obtain ⟨z,rz,tz,dz⟩ := old
  refine ⟨(L.slot s b).run q z, Rack.run_inRange _ _ rz, ?_, ?_⟩
  · rw [(L.fee s b).toll_run]
    exact tz.trans (by exact_mod_cast hcost)
  · refine le_trans (dist_triangle _ ((L.slot s b).run q
      ((L.slot s b).run (.left _ B') ((L.pix s b).paint L.F y))) _) ?_
    rw [Rack.dist_run]
    refine le_trans (add_le_add ?_ dz) herr
    rw [← Rack.run_trans, ← Pixel.paint_run _ law, ← Pixel.paint_run _ law]
    exact Pixel.dist_paint_le _ law bound

/-- Cost budget is monotone in its integer constant. -/
lemma cost_transfer {K C : ℕ} {R : ℝ} (hb : b.Good) (hr : 1 ≤ R) (kc : K ≤ C) :
    b.cost s K R ≤ b.cost s C R := by
  have : 1 ≤ (1+R)/b.w := by rw [le_div_iff₀ hb.wp]; linarith [hb.ws]
  have := hb.vol_pos s
  unfold Band.cost
  gcongr

lemma err_transfer {K C : ℕ} {T R : ℝ} {D N : ℕ} (kc : K ≤ C)
    (t : 1 ≤ T) (hr : 1 ≤ R) (pos : 0 < log N) (le : log N ≤ 2 * log D) :
    C * √(T / log N) + K * (√(T / log D) + R⁻¹)
      ≤ (3*C:ℕ) * (√(T / log N) + R⁻¹) := by
  have d : 0 < log D := by linarith
  have comp : √(T / log D) ≤ 2 * √(T / log N) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    field_simp
    linarith
  calc
    _ ≤ C * √(T / log N) + C * (2 * √(T / log N) + R⁻¹) := by gcongr
    _ ≤ _ := by
      push_cast
      linarith [show 0 ≤ C * R⁻¹ by positivity]

lemma Valid.dir_low_fits {P T : ℝ} (h : L.Valid P) (t : 1 ≤ T) (hb : FitsBand T b)
    (i : L.pane .low b) (j : Fin M.r) :
    |L.dir .low b M.d i j| ≤ exp ((M.d + M.C : ℕ)*T) := by
  rw [dir,ray,tune,abs_mul,abs_of_pos (exp_pos _),Nat.cast_add,add_mul,exp_add]
  have hx := (h.resolves .low hb.toGood).rep_mem i
  have hz := (abs_le.mp hb.time).1.trans hx.1.1.le
  rw [neg_mul, neg_mul_eq_mul_neg]
  gcongr
  · exact neg_le.mpr hz
  · refine (h.bounds _ hx.2 j).trans ?_
    exact le_trans (le_mul_of_one_le_right (by positivity) t)
      (by linarith [add_one_le_exp (M.C*T)])

/-- With no change to the stage itself. -/
theorem refine_deep [Anchor] (M : Mission) (K : ℕ) :
    ∃ C : ℕ, K < C ∧ ∀ (L : Stage M) {P : ℝ}, L.Valid P →
      ∀ T ≥ 1, L.DeepKit K T → L.FullKit C T := by
  obtain ⟨C,w⟩ := Anchor.reduce_any K M.r (M.d + M.C)
  have kc := w.larger
  have k3 : K < 3*C := by omega
  refine ⟨3*C,k3,?_⟩
  intro L P valid T t kit
  have ct : C*T ≤ (3*C:ℕ)*T := by gcongr; omega
  have pos : 0 < (C:ℝ)*T := by
    have : 0 < C := by omega
    positivity
  constructor
  · intro n N J _ _ range
    have lr := ct.trans range.large
    obtain ⟨D,inst,d,dN,smaller,p⟩ := w.positive t n N J
      ⟨ct.trans range.ylarge,range.ymax,lr,range.nonempty,range.max⟩
    obtain ⟨O,B,o,prev⟩ := kit.positive n D J d
    obtain ⟨A,q,bound⟩ := p O B o
    refine ⟨A,?_⟩
    intro θ ht b hb R hr
    obtain ⟨offset,old⟩ := prev θ (fun j => smaller _ (ht j)) b hb R hr
    refine Stub.of_static valid.sound.toSlotLaw q old ?_
      (cost_transfer hb.toGood hr.1 k3.le)
      (err_transfer kc.le t hr.1 (pos.trans_le lr) dN)
    intro i
    unfold tag
    rw [← Climate.tag_trans, ← Climate.tag_trans]
    simp only [reduceCtorEq, ↓reduceIte]
    exact bound valid.climate (L.dir .high b M.d i) _ (fun j => by rw [sub_self,abs_zero]; positivity)
      θ ht (offset i)
  · intro n _ lo hi V size v bv
    have lr := ct.trans lo
    obtain ⟨D,u,d,dN,sm,bound⟩ := w.negative_any t n lr hi V size v bv
    obtain ⟨A,prev⟩ := kit.negative n D 1 d V u sm
    refine ⟨A,?_⟩
    intro b hb R hr
    refine Stub.of_static valid.sound.toSlotLaw (.refl _) (prev b hb R hr) ?_
      (cost_transfer hb.toGood hr.1 k3.le)
      (err_transfer kc.le t hr.1 (pos.trans_le lr) dN)
    intro i
    rw [Port.trans_refl, Rack.dist_run]
    simp only [tag, ↓reduceIte, Nat.cast_one, one_mul]
    exact bound valid.climate (L.dir .low b M.d i) _
      (fun j => by rw [sub_self,abs_zero]; positivity)
      (.inr (valid.dir_low_fits t hb i))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Stage
