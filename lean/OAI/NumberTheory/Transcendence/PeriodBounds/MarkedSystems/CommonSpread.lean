module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Presentation
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps

/-!
# Working on a common spread

Morphisms of presented systems at the generic point; elementary operations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Matrix Filter
open Groups MatrixApprox
open scoped Kronecker

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ ℂ}
  {n m k l : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  [DecidableEq k] [Fintype k] [DecidableEq l] [Fintype l]
  {D D' : Desk K}

section
omit [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

lemma Desk.val_matrix (i : D ≤ D') (M : Matrix m n D.A) :
    (M.map (arrow i).ψ).map D'.val = M.map D.val := by
  exact Matrix.ext fun a b => arrow_val i (M a b)

lemma Desk.embed_comp (D : Desk K) :
    (algebraMap K ℂ).comp D.val = D.eval D.zero := by
  rw [Hall.eval, D.loc_zero]
  exact RingHom.ext (fun _ => D.eq _)

lemma Desk.embed_matrix (M : Matrix m n D.A) :
    (M.map D.val).map (algebraMap K ℂ) = M.map (D.eval D.zero) := by
  rw [← D.embed_comp]; rfl

end

namespace Slot

variable {X : Slot p K n} {Y : Slot p K m} {Z : Slot p K k} {W : Slot p K l}

variable (X Y) in
def HasMap (M : Matrix m n K) (D : Desk K) : Prop :=
  ∃ (i : X.D ≤ D) (j : Y.D ≤ D) (f : (X.on i).Map (Y.on j)), f.dR.map D.val = M

variable {M : Matrix m n K}

lemma HasMap.mono (h : X.HasMap Y M D) (u : D ≤ D') : X.HasMap Y M D' := by
  obtain ⟨i,j,f,rfl⟩ := h
  refine ⟨i.trans u, j.trans u, ?_⟩
  rw [X.on_trans i u, Y.on_trans j u]
  exact ⟨f.pull (Desk.arrow u), by rw [Panel.Map.pull_dR, Desk.val_matrix]⟩

lemma HasMap.map (h : X.HasMap Y M D) : X.Map Y M := ⟨D,h⟩

theorem Map.eventually (h : X.Map Y M) : ∀ᶠ D in atTop, X.HasMap Y M D := by
  obtain ⟨D,s⟩ := h
  filter_upwards [eventually_ge_atTop D] with E u
  exact HasMap.mono s u

theorem map_of_eventually [Calendar] (h : ∀ᶠ D in atTop, X.HasMap Y M D) : X.Map Y M := by
  have : Nonempty (Desk K) := ⟨X.D⟩
  exact h.exists

variable (X) in
lemma Map.id : X.Map X 1 :=
  ⟨X.D, le_rfl, le_rfl, .id _, by simp⟩

lemma Map.neg (h : X.Map Y M) : X.Map Y (-M) := by
  obtain ⟨D,i,j,f,rfl⟩ := h
  exact ⟨D,i,j,-f,by rw [Panel.Map.neg_dR, map_minus]⟩

lemma Map.smul (h : X.Map Y M) (r : ℚ) : X.Map Y (r • M) := by
  obtain ⟨D,i,j,f,rfl⟩ := h
  exact ⟨D,i,j,r • f,by rw [Panel.Map.smul_dR, map_scale]⟩

section
variable [Calendar]

variable (X Y) in
lemma Map.zero : X.Map Y 0 := by
  obtain ⟨D,i,j⟩ := exists_ge_ge X.D Y.D
  exact ⟨D,i,j,0,by simp⟩

lemma Map.add {N} (h : X.Map Y M) (hg : X.Map Y N) : X.Map Y (M + N) := by
  apply map_of_eventually
  filter_upwards [h.eventually, hg.eventually] with D h g
  obtain ⟨i,j,f,rfl⟩ := h
  obtain ⟨_,_,g,rfl⟩ := g
  exact ⟨i,j,f + g,by rw [Panel.Map.add_dR, map_plus]⟩

lemma Map.comp {N} (hg : Y.Map Z N) (h : X.Map Y M) : X.Map Z (N * M) := by
  apply map_of_eventually
  filter_upwards [h.eventually, hg.eventually] with D h g
  obtain ⟨i,j,f,rfl⟩ := h
  obtain ⟨_,k,g,rfl⟩ := g
  exact ⟨i,k,g.comp f,by rw [Panel.Map.comp_dR, Matrix.map_mul]⟩

lemma Map.tensor {N} {S T} (h : X.Map Y M) (hg : Z.Map W N)
    (s : X.IsTensor Z S) (t : Y.IsTensor W T) : S.Map T (M ⊗ₖ N) := by
  apply map_of_eventually
  filter_upwards [h.eventually, hg.eventually, eventually_ge_atTop S.D, eventually_ge_atTop T.D]
    with D h g i j
  obtain ⟨x,y,f,rfl⟩ := h
  obtain ⟨z,w,g,rfl⟩ := g
  refine ⟨i,j,?_⟩
  rw [s.on x z i, t.on y w j]
  exact ⟨f.tensor g, by rw [Panel.Map.tensor_dR, map_kron]⟩

lemma Map.sum {N} {S T} (h : X.Map Y M) (hg : Z.Map W N)
    (s : X.IsSum Z S) (t : Y.IsSum W T) : S.Map T (fromBlocks M 0 0 N) := by
  apply map_of_eventually
  filter_upwards [h.eventually, hg.eventually, eventually_ge_atTop S.D, eventually_ge_atTop T.D]
    with D h g i j
  obtain ⟨x,y,f,rfl⟩ := h
  obtain ⟨z,w,g,rfl⟩ := g
  refine ⟨i,j,?_⟩
  rw [s.on x z i, t.on y w j]
  exact ⟨f.sum g, by rw [Panel.Map.sum_dR, map_sumBlock]⟩

variable [MarkedBaseChange] (X Y)

lemma exists_sum : ∃ S, X.IsSum Y S := by
  obtain ⟨D,i,j⟩ := exists_ge_ge X.D Y.D
  exact ⟨⟨D,_, .sum (X.on_ok i) (Y.on_ok j)⟩,i,j,rfl⟩

lemma exists_tensor : ∃ S, X.IsTensor Y S := by
  obtain ⟨D,i,j⟩ := exists_ge_ge X.D Y.D
  exact ⟨⟨D,_, .tensor (X.on_ok i) (Y.on_ok j)⟩,i,j,rfl⟩

end

variable (p) in
lemma exists_unit (D : Desk K) : ∃ U : Slot p K Unit, U.IsUnit :=
  ⟨⟨D,_, .tate 0⟩,rfl⟩

section
variable {S : Slot p K (n ⊕ m)}

lemma IsSum.inl (h : X.IsSum Y S) : X.Map S (matInl n m K) := by
  obtain ⟨i,j,e⟩ := h
  refine ⟨S.D,i,le_rfl,?_⟩
  rw [S.on_refl, e]
  exact ⟨.inl _ _, by rw [Panel.Map.inl_dR, map_matInl]⟩

lemma IsSum.inr (h : X.IsSum Y S) : Y.Map S (matInr n m K) := by
  obtain ⟨i,j,e⟩ := h
  refine ⟨S.D,j,le_rfl,?_⟩
  rw [S.on_refl, e]
  exact ⟨.inr _ _, by rw [Panel.Map.inr_dR, map_matInr]⟩

lemma IsSum.fst (h : X.IsSum Y S) : S.Map X (matFst n m K) := by
  obtain ⟨i,j,e⟩ := h
  refine ⟨S.D,le_rfl,i,?_⟩
  rw [S.on_refl, e]
  exact ⟨.fst _ _, by rw [Panel.Map.fst_dR, map_matFst]⟩

lemma IsSum.snd (h : X.IsSum Y S) : S.Map Y (matSnd n m K) := by
  obtain ⟨i,j,e⟩ := h
  refine ⟨S.D,le_rfl,j,?_⟩
  rw [S.on_refl, e]
  exact ⟨.snd _ _, by rw [Panel.Map.snd_dR, map_matSnd]⟩

end

lemma perm (i : X.D ≤ D) (j : Y.D ≤ D) {e : n ≃ m}
    (h : (X.on i).ReindexedSystem (Y.on j) e) :
    X.Map Y (basisMap K e) ∧ Y.Map X (basisMap K e.symm) :=
  ⟨⟨D,i,j,h.map,by rw [Panel.ReindexedSystem.map_dR, basisMap_map]⟩,
    ⟨D,j,i,h.symm.map,by rw [Panel.ReindexedSystem.map_dR, basisMap_map]⟩⟩

theorem IsUnit.left {U S} (h : IsUnit U) (s : U.IsTensor X S) :
    S.Map X (basisMap K (Equiv.punitProd _)) ∧ X.Map S (basisMap K (Equiv.punitProd _).symm) := by
  obtain ⟨i,j,e⟩ := s
  apply perm le_rfl j
  rw [S.on_refl, e, h.on i]
  exact .unit _

section
variable [Calendar]

theorem IsTensor.swap {S T} (s : X.IsTensor Y S) (t : Y.IsTensor X T) :
    S.Map T (basisMap K (Equiv.prodComm ..)) := by
  obtain ⟨D,i,j⟩ := exists_ge_ge S.D T.D
  have x := s.choose.trans i
  have y := t.choose.trans j
  refine (perm i j ?_).1
  rw [s.on x y, t.on y x]
  exact .swap ..

end

lemma IsTensor.left_le {S} (s : X.IsTensor Y S) : X.D ≤ S.D := s.choose
lemma IsTensor.right_le {S} (s : X.IsTensor Y S) : Y.D ≤ S.D := s.choose_spec.choose
lemma IsSum.left_le {S} (s : X.IsSum Y S) : X.D ≤ S.D := s.choose
lemma IsSum.right_le {S} (s : X.IsSum Y S) : Y.D ≤ S.D := s.choose_spec.choose

section
variable [Calendar]

theorem IsTensor.assoc {S T L R} (s : X.IsTensor Y S) (t : Y.IsTensor Z T)
    (a : S.IsTensor Z L) (b : X.IsTensor T R) :
    L.Map R (basisMap K (Equiv.prodAssoc ..)) ∧ R.Map L (basisMap K (Equiv.prodAssoc ..).symm) := by
  obtain ⟨D,i,j⟩ := exists_ge_ge L.D R.D
  have u := a.left_le.trans i; have v := b.right_le.trans j
  have x := b.left_le.trans j; have y := t.left_le.trans v; have z := a.right_le.trans i
  refine perm i j ?_
  rw [a.on u z, b.on x v, s.on x y, t.on y z]
  exact .assoc ..

theorem IsSum.distribute {S T U L R} (s : X.IsSum Y S)
    (t : X.IsTensor Z T) (u : Y.IsTensor Z U) (a : S.IsTensor Z L) (b : T.IsSum U R) :
    L.Map R (basisMap K (Equiv.sumProdDistrib ..)) ∧
      R.Map L (basisMap K (Equiv.sumProdDistrib ..).symm) := by
  obtain ⟨D,i,j⟩ := exists_ge_ge L.D R.D
  have r := a.left_le.trans i; have v := b.left_le.trans j; have w := b.right_le.trans j
  have x := s.left_le.trans r; have y := s.right_le.trans r; have z := a.right_le.trans i
  refine perm i j ?_
  rw [a.on r z, b.on v w, s.on x y, t.on x z, u.on y z]
  exact .distribute ..

theorem IsSum.distribute' {S T U L R} (s : Y.IsSum Z S)
    (t : X.IsTensor Y T) (u : X.IsTensor Z U) (a : X.IsTensor S L) (b : T.IsSum U R) :
    L.Map R (basisMap K (Equiv.prodSumDistrib ..)) ∧
      R.Map L (basisMap K (Equiv.prodSumDistrib ..).symm) := by
  obtain ⟨D,i,j⟩ := exists_ge_ge L.D R.D
  have r := a.right_le.trans i; have v := b.left_le.trans j; have w := b.right_le.trans j
  have x := a.left_le.trans i; have y := s.left_le.trans r; have z := s.right_le.trans r
  refine perm i j ?_
  rw [a.on x r, b.on v w, s.on y z, t.on x y, u.on x z]
  exact .distribute' ..

end

section

variable [Calendar] [Clarity]

lemma Map.lift {N : Matrix k m K} (h : Y.Map Z N) (inj : Function.Injective N.mulVec)
    (g : X.Map Z (N * M)) : X.Map Y M := by
  apply map_of_eventually
  filter_upwards [h.eventually, g.eventually] with D h' g'
  obtain ⟨i,j,f,rfl⟩ := h'
  obtain ⟨a,_,u,e⟩ := g'
  exact ⟨a,i,f.lift_dR D.val ((f.dR_inj _).mpr inj) u M e.symm⟩

lemma Map.desc {N : Matrix k m K} (h : X.Map Y M) (surj : Function.Surjective M.mulVec)
    (g : X.Map Z (N * M)) : Y.Map Z N := by
  apply map_of_eventually
  filter_upwards [h.eventually, g.eventually] with D h' g'
  obtain ⟨i,j,f,rfl⟩ := h'
  obtain ⟨_,s,u,e⟩ := g'
  exact ⟨j,s,f.desc_dR D.val ((f.dR_surj _).mpr surj) u N e.symm⟩

lemma Map.inv (h : X.Map Y M) {N : Matrix n m K} (a : N * M = 1) (b : M * N = 1) :
    Y.Map X N := by
  apply h.lift (minj_of_leftInverse a)
  rw [b]
  exact .id Y

end

/-! ## At the anchor -/

variable (X)

def period : GL n ℂ := X.P.P X.D.zero

def fiber : MHS n := X.P.fiber X.D.zero

lemma on_P_zero (i : X.D ≤ D) : (X.on i).P D.zero = X.period := by
  rw [Slot.on, Panel.pull_P, Desk.arrow_zero]; rfl

lemma on_fiber_zero (i : X.D ≤ D) : (X.on i).fiber D.zero = X.fiber := by
  rw [Slot.on, Panel.pull_toRail, HodgeSystem.pull_fiber, Desk.arrow_zero]; rfl

variable {X}

lemma spread_comm {i : X.D ≤ D} {j : Y.D ≤ D} (f : (X.on i).Map (Y.on j)) :
    Y.period.val * (f.dR.map D.val).map (algebraMap K ℂ) =
    f.β.map (algebraMap ℚ ℂ) * X.period.val := by
  rw [Desk.embed_matrix, ← X.on_P_zero i, ← Y.on_P_zero j]
  exact f.comm D.zero

/-- Betti component, uniquely given by comparison at the anchor. -/
def Map.β (_h : X.Map Y M) : Matrix m n ℚ :=
  Classical.epsilon fun b =>
    Y.period.val * M.map (algebraMap K ℂ) = b.map (algebraMap ℚ ℂ) * X.period.val

lemma Map.comm (h : X.Map Y M) :
    Y.period.val * M.map (algebraMap K ℂ) = h.β.map (algebraMap ℚ ℂ) * X.period.val := by
  refine Classical.epsilon_spec (p := fun b : Matrix m n ℚ =>
    Y.period.val * M.map (algebraMap K ℂ) = b.map (algebraMap ℚ ℂ) * X.period.val) ?_
  obtain ⟨D,i,j,f,rfl⟩ := h
  exact ⟨_, spread_comm f⟩

lemma Map.eq_β (h : X.Map Y M) (b : Matrix m n ℚ) :
    h.β = b ↔ Y.period.val * M.map (algebraMap K ℂ) =
      b.map (algebraMap ℚ ℂ) * X.period.val := by
  rw [h.comm]
  refine ⟨by rintro rfl; rfl, fun e => ?_⟩
  exact Matrix.map_injective (algebraMap ℚ ℂ).injective (mat_cancel_right (msurj_gl _) e)

lemma Map.injective_β (h : X.Map Y M) {N} (g : X.Map Y N) : h.β = g.β ↔ M = N := by
  rw [h.eq_β, ← g.comm]
  refine ⟨fun e => ?_, by rintro rfl; rfl⟩
  exact Matrix.map_injective (algebraMap K ℂ).injective (mat_cancel_left (minj_gl _) e)

lemma Map.spread_β (h : X.Map Y M) {i : X.D ≤ D} {j : Y.D ≤ D} (f : (X.on i).Map (Y.on j))
    (e : f.dR.map D.val = M) : h.β = f.β := by
  rw [h.eq_β, ← e]
  exact spread_comm f

lemma Map.morph (h : X.Map Y M) :
    X.fiber.IsHom Y.fiber (h.β.map (algebraMap ℚ ℂ)) := by
  obtain ⟨D,i,j,f,e⟩ := _root_.id h
  rw [h.spread_β f e, ← X.on_fiber_zero i, ← Y.on_fiber_zero j]
  exact f.morph _

lemma Map.inj_β [Clarity] (h : X.Map Y M) :
    Function.Injective h.β.mulVec ↔ Function.Injective M.mulVec := by
  obtain ⟨D,i,j,f,e⟩ := _root_.id h
  rw [h.spread_β f e, ← e]
  exact f.dR_inj _

lemma Map.surj_β [Clarity] (h : X.Map Y M) :
    Function.Surjective h.β.mulVec ↔ Function.Surjective M.mulVec := by
  obtain ⟨D,i,j,f,e⟩ := _root_.id h
  rw [h.spread_β f e, ← e]
  exact f.dR_surj _

lemma Map.exact_β [Calendar] [Clarity] (h : X.Map Y M) {N} (g : Y.Map Z N) :
    Function.Exact h.β.mulVec g.β.mulVec ↔ Function.Exact M.mulVec N.mulVec := by
  have : Nonempty (Desk K) := ⟨X.D⟩
  obtain ⟨D,⟨i,j,f,e⟩,_,k,u,e'⟩ := (h.eventually.and g.eventually).exists
  rw [h.spread_β f e, g.spread_β u e', ← e, ← e']
  exact (f.exact_dR D.val u).symm

variable (X)

lemma Map.id_β : (Map.id X).β = 1 := by
  rw [Map.eq_β, Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _), mul_one, one_mul]

variable {X}

lemma Map.comp_β [Calendar] (h : X.Map Y M) {N} (g : Y.Map Z N) :
    (g.comp h).β = g.β * h.β := by
  rw [Map.eq_β, Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, g.comm,
    Matrix.mul_assoc, h.comm, Matrix.mul_assoc]

lemma IsSum.period {S} (h : X.IsSum Y S) :
    S.period.val = fromBlocks X.period.val 0 0 Y.period.val := by
  obtain ⟨i,j,e⟩ := h
  rw [← X.on_P_zero i, ← Y.on_P_zero j]
  simp only [Slot.period, e, Panel.sum_P]
  rfl

lemma IsSum.fiber {S} (h : X.IsSum Y S) : S.fiber = X.fiber.sum Y.fiber := by
  obtain ⟨i,j,e⟩ := h
  rw [← X.on_fiber_zero i, ← Y.on_fiber_zero j, Slot.fiber, e, Panel.sum_toRail,
    HodgeSystem.sum_fiber]

lemma IsTensor.period {S} (h : X.IsTensor Y S) :
    S.period.val = X.period.val ⊗ₖ Y.period.val := by
  obtain ⟨i,j,e⟩ := h
  rw [← X.on_P_zero i, ← Y.on_P_zero j]
  simp only [Slot.period, e, Panel.tensor_P]
  rfl

lemma IsTensor.fiber {S} (h : X.IsTensor Y S) : S.fiber = X.fiber.tens Y.fiber := by
  obtain ⟨i,j,e⟩ := h
  rw [← X.on_fiber_zero i, ← Y.on_fiber_zero j, Slot.fiber, e, Panel.tensor_toRail,
    HodgeSystem.tensor_fiber]

lemma Map.sum_β [Calendar] {N} {S T} (h : X.Map Y M) (g : Z.Map W N)
    (s : X.IsSum Z S) (t : Y.IsSum W T) :
    (h.sum g s t).β = fromBlocks h.β 0 0 g.β := by
  rw [Map.eq_β, map_sumBlock, map_sumBlock, t.period, s.period]
  exact (msq_sum h.comm.symm g.comm.symm).symm

lemma Map.tensor_β [Calendar] {N} {S T} (h : X.Map Y M) (g : Z.Map W N)
    (s : X.IsTensor Z S) (t : Y.IsTensor W T) :
    (h.tensor g s t).β = h.β ⊗ₖ g.β := by
  rw [Map.eq_β, map_kron, map_kron, t.period, s.period]
  exact (msq_tens h.comm.symm g.comm.symm).symm

end Slot

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
