module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.StableSpaces
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.GenericReduction
import OAI.NumberTheory.Transcendence.Groups.Hodge.BoundsProj
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-!
# Weight and Hodge filtrations in families

`FlagFlow` node: both flags, in dR coordinates, flow in the sense
of Flows. This implies:

* Each filtration given, in dR coordinates, by regular bases after
  enlarging the model.
* Each weight step, in Betti coordinates, constant along a tuned
  stream (a.e.), and transferred by flight.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked
open Matrix Filter
open ModelQ Groups ConstructibleMaps

/-- Steps of the two filtrations. -/
inductive FlagIx where
  | weight (w : ℤ)
  | hodge (p : ℤ)

variable {n : Type} [DecidableEq n] [Fintype n]

def FlagIx.sub {K : IntermediateField ℚ ℂ} {I : Type*}
    (X : RSys K I n) (h : HT → I) : FlagIx → Space n
  | .weight w => X.W h w
  | .hodge p => X.F h p

variable {A : Type} [CommRing A]

def Template.bflag (T : Template A n) (q : FlagIx) (v : Visit A) : Space n :=
  q.sub (T.gsys v.s v.t) (MumfordTate.hodgeGauge v.s)

def Template.dflag (T : Template A n) (q : FlagIx) (v : Visit A) : Space n :=
  glSub (T.period v.c) (T.bflag q v)

class FlagFlow : Prop where
  flows {k : Type} [Field k] [CharZero k] {M : ModelQ k}
    {n : Type} [DecidableEq n] [Fintype n] [Rel n] [Discrete n]
    (s : k →+* ℂ) (T : Template M n) (q : FlagIx) :
    Flows s (T.dflag q)

variable {k : Type} [Field k] [CharZero k] {s : k →+* ℂ} {M : ModelQ k}

lemma Template.good [Core] [GenericSources] (T : Template A n) (v : Visit A) :
    (T.gsys v.s v.t).GoodWeights (MumfordTate.hodgeGauge v.s) :=
  letI := v.s.charZero
  (GenericSources.has _ ((Core.sound T).nori v.s v.t)).weights

namespace Template

variable [CrossKit] [GenericSources] [FlagFlow] (T : Template M n)

open AlgebraicGeometry in
theorem step_W (w : ℤ) :
    ∀ᶠ N in atTop, ∀ e : M ≤ N, ∃ B : (Sp N).pt ℂ → Space n,
      Tame.Step B ∧ ∀ v : Visit N, T.bflag (.weight w) (v.res e) = B v.pt := by
  obtain ⟨s⟩ := M.complex
  let := plain n
  filter_upwards [flag_step ((T.good (.generic M s)).isSub_W w)
    (FlagFlow.flows s T (.weight w))] with N h e
  obtain ⟨B,st,h⟩ := h e
  exact ⟨B,st,fun v => (h v).1⟩

theorem stabilizes_W (w : ℤ) (R : Tune s) :
    ∃ V : Space n, DefinedOver ℚ (V : Set (n → ℂ)) ∧
      (∀ᶠ i in edge, T.bflag (.weight w) (R.visit M i) = V) ∧
      V = glSub (T.flight R.plain) (T.bflag (.weight w) (.generic M s)) := by
  have : Nonempty (ModelQ k) := ⟨M⟩
  obtain ⟨N,e,h⟩ := ((eventually_ge_atTop M).and (T.step_W w)).exists
  obtain ⟨B,st,h⟩ := h e
  obtain ⟨V,g⟩ := st.stabilize uf (fun i => (R.visit N i).pt)
  have ev : ∀ᶠ i in edge, T.bflag (.weight w) (R.visit M i) = V := by
    filter_upwards [g,R.compat e] with i g z
    rw [← z,h,g]
  have d : DefinedOver ℚ (V : Set (n → ℂ)) := by
    obtain ⟨i,rfl⟩ := ev.exists
    exact (GSys.isSub_iff.mp ((T.good (R.visit M i)).isSub_W w)).1
  let := plain n
  exact ⟨V,d,ev,((tracks_betti (FlagFlow.flows s T (.weight w)) R).eq_iff
    (.constant _ _ (stable_space d))).mpr ev |>.symm⟩

end Template

/-! ## Regular bases -/

private lemma GL_of_pivot {m : Type} [DecidableEq m] [Fintype m]
    {D : Matrix n m A} {i : m ↪ n} (h : D.submatrix i id = 1) :
    ∃ G : GL n A, G.val.submatrix id i = D := by
  let a := (1 : Matrix n n A).submatrix id i
  let b := (1 : Matrix n n A).submatrix i id
  have r (C : Matrix n m A) : b * C = C.submatrix i id :=
    one_submatrix_mul i (Equiv.refl n) C
  have ba : b * a = 1 := (r a).trans (submatrix_one_embedding i)
  have z : b * (D-a) = 0 := by rw [Matrix.mul_sub,ba,r,h,sub_self]
  have hp : IsNilpotent ((D-a)*b) := by
    use 2
    rw [pow_two, Matrix.mul_assoc, ← Matrix.mul_assoc b, z,
      Matrix.zero_mul, Matrix.mul_zero]
  obtain ⟨G,g⟩ := hp.isUnit_one_add
  refine ⟨G, Eq.trans (mul_submatrix_one (Equiv.refl n) i _).symm ?_⟩
  change G.val * a = D
  rw [g, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, ba, Matrix.mul_one,
    add_sub_cancel]

theorem Flows.frame [Tame.Tameness] [Rel n] [Discrete n]
    {f : Visit M → Space n} (h : Flows s f) :
    ∀ᶠ N in atTop, ∀ e : M ≤ N, ∃ (G : GL n N) (S : Set n),
      ∀ v : Visit N, f (v.res e) = Submodule.span ℂ ((G.val.map v.c).col '' S) := by
  let := s.toAlgebra
  obtain ⟨C,i,r,-,c,p⟩ := h.defined.exists_mat_pivot (Fintype.card_fin _).symm
  obtain ⟨D,rfl⟩ := isRationalPoint_matrix_iff_range.mp r
  have pd : D.submatrix i id = 1 := by
    apply Matrix.map_injective s.injective
    exact p.trans (by simp)
  obtain ⟨G,g⟩ := GL_of_pivot pd
  subst D
  have : Nonempty (ModelQ k) := ⟨M⟩
  obtain ⟨P,e,H,rfl⟩ := ((eventually_ge_atTop M).and (eventually_gl G)).exists
  obtain ⟨J,j,g⟩ := ((h.restrict e).map₂ (Flows.matrix s (H.val.submatrix id i))
    (fun V X => V = columns X)).spread c.symm
  filter_upwards [eventually_ge_atTop J] with N b _
  refine ⟨GeneralLinearGroup.map (into (j.trans b)) H, Set.range i, fun v => ?_⟩
  refine (g (v.res b)).trans ?_
  rw [columns, range_mulVecLin, ← Set.range_comp]
  rfl

/-! ## Bounds -/

def Radius (b : FlagIx → Space n) (d : ℕ) : Prop :=
  b (.weight (-(d : ℤ))) = ⊥ ∧ b (.weight d) = ⊤ ∧
  b (.hodge (-(d : ℤ))) = ⊤ ∧ b (.hodge d) = ⊥

abbrev Window (d : ℕ) := Set.Icc (-(d : ℤ)) d

def trimIx (d : ℕ) (w : ℤ) : Window d :=
  ⟨max (-d) (min w d), by rw [Set.mem_Icc]; omega⟩

namespace Radius

variable {d : ℕ} {K : IntermediateField ℚ ℂ} {I : Type*}
variable {X : RSys K I n} {h : HT → I}

lemma W (r : Radius (FlagIx.sub X h) d) (w : ℤ) :
    X.W h w = X.W h (trimIx d w) := by
  change _ = X.W h (max _ (min w _))
  rcases le_total (d : ℤ) w with hi|hi
  · rw [min_eq_right hi, max_eq_right (by omega)]
    exact le_antisymm (le_top.trans_eq r.2.1.symm) (X.mono_W h hi)
  rw [min_eq_left hi]
  rcases le_total (-(d : ℤ)) w with lo|lo
  · rw [max_eq_right lo]
  rw [max_eq_left lo]
  exact le_antisymm (X.mono_W h lo) (r.1.trans_le bot_le)

lemma F (r : Radius (FlagIx.sub X h) d) (p : ℤ) :
    X.F h p = X.F h (trimIx d p) := by
  change _ = X.F h (max _ (min p _))
  rcases le_total (d : ℤ) p with hi|hi
  · rw [min_eq_right hi, max_eq_right (by omega)]
    exact le_antisymm (X.anti_F h hi) (r.2.2.2.trans_le bot_le)
  rw [min_eq_left hi]
  rcases le_total (-(d : ℤ)) p with lo|lo
  · rw [max_eq_right lo]
  rw [max_eq_left lo]
  exact le_antisymm (le_top.trans_eq r.2.2.1.symm) (X.anti_F h lo)

private lemma inside {T : HT → GL n ℂ} {i} (hi : hodgeSpace T i ≠ ⊥)
    (u : Set (ℤ × ℤ)) (g : hodgeRegion T u = ⊤) : i ∈ u := by
  by_contra hn
  have z := hodgeRegion_inter T {i} u
  rw [Set.singleton_inter_of_notMem hn,hodgeRegion_empty,hodgeRegion_singleton,g,inf_top_eq] at z
  exact hi z.symm

lemma indices (r : Radius (FlagIx.sub X h) d) (i) (hi : X.hodgePiece h i ≠ ⊥) :
    |i.1| ≤ ((2*d : ℕ) : ℤ) ∧ |i.2| ≤ ((2*d : ℕ) : ℤ) := by
  have wl : ¬i.1 + i.2 ≤ -(d : ℤ) := fun le => hi (le_bot_iff.mp
    ((X.hodgePiece_le_W h i).trans ((X.mono_W h le).trans_eq r.1)))
  have pu : ¬(d : ℤ) ≤ i.1 := fun le => hi (le_bot_iff.mp
    ((X.hodgePiece_le_F h i).trans ((X.anti_F h le).trans_eq r.2.2.2)))
  have wu : i.1 + i.2 ≤ (d : ℤ) := inside hi {j | j.1 + j.2 ≤ d} r.2.1
  have pl : -(d : ℤ) ≤ i.1 := inside hi {j | -(d : ℤ) ≤ j.1} r.2.2.1
  rw [abs_le,abs_le]
  omega

lemma bounds {Y : MumfordTate.Sys K n} (r : Radius (FlagIx.sub Y MumfordTate.RI.hod) d) :
    FlagBounds Y (2*d) where
  indices := r.indices
  W_bot h := le_bot_iff.mp ((Y.mono_W _ (by omega)).trans_eq r.1)
  W_top h := top_le_iff.mp (r.2.1.symm.trans_le (Y.mono_W _ (by omega)))
  F_bot h := le_bot_iff.mp ((Y.anti_F _ (by omega)).trans_eq r.2.2.2)
  F_top h := top_le_iff.mp (r.2.2.1.symm.trans_le (Y.anti_F _ (by omega)))

lemma exists_of_exhausts (e : X.Exhausts h) : ∃ d, Radius (FlagIx.sub X h) d := by
  let T t := X.T (h t)
  let d := (hodgeSupport T).sup (fun i => i.1.natAbs + i.2.natAbs) + 1
  have b (i : ℤ × ℤ) (hi : X.hodgePiece h i ≠ ⊥) : i.1.natAbs + i.2.natAbs < d :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i => i.1.natAbs + i.2.natAbs)
      ((mem_hodgeSupport T i).mpr hi))
  refine ⟨d, le_bot_iff.mp ?_, top_le_iff.mp ?_, top_le_iff.mp ?_, le_bot_iff.mp ?_⟩
  · refine iSup₂_le fun i hw => le_bot_iff.mpr ?_
    by_contra hi
    have := b i hi
    omega
  · refine e.symm.trans_le (iSup_le fun i => ?_)
    by_cases hi : X.hodgePiece h i = ⊥
    · exact hi.trans_le bot_le
    exact (X.hodgePiece_le_W h i).trans (X.mono_W h (by have := b i hi; omega))
  · refine e.symm.trans_le (iSup_le fun i => ?_)
    by_cases hi : X.hodgePiece h i = ⊥
    · exact hi.trans_le bot_le
    exact (X.hodgePiece_le_F h i).trans (X.anti_F h (by have := b i hi; omega))
  · refine iSup₂_le fun i hw => le_bot_iff.mpr ?_
    by_contra hi
    have := b i hi
    omega

end Radius

namespace Template

def Bounded (T : Template A n) (v : Visit A) (d : ℕ) : Prop :=
  Radius (FlagIx.sub (T.gsys v.s v.t) (MumfordTate.hodgeGauge v.s)) d

lemma bounded_iff (T : Template A n) (v : Visit A) (d : ℕ) :
    T.Bounded v d ↔ Radius (fun q => T.dflag q v) d := by
  unfold Bounded Radius dflag bflag
  simp

lemma eventually_bounded [CrossKit] [GenericSources] [FlagFlow] (T : Template M n) :
    ∃ d, ∀ᶠ N in atTop, ∀ e : M ≤ N, ∀ v : Visit N, T.Bounded (v.res e) d := by
  obtain ⟨s⟩ := M.complex
  let := plain n
  obtain ⟨d,h⟩ := Radius.exists_of_exhausts (T.good (.generic M s)).mhs.exhausts
  have f : Flows s (fun v => T.Bounded v d) := by
    simp only [bounded_iff, Radius]
    have : Stable (⊤ : Space n) := stable_space definedOver_sub_top
    have : Stable (⊥ : Space n) := stable_space definedOver_sub_bot
    exact ((((FlagFlow.flows s T (.weight _)).map
      (fun a (b c d : Space n) => a = ⊥ ∧ b = ⊤ ∧ c = ⊤ ∧ d = ⊥)).ap
      (FlagFlow.flows s T _)).ap (FlagFlow.flows s T _)).ap (FlagFlow.flows s T _)
  obtain ⟨P,e,g⟩ := f.spread h
  use d
  filter_upwards [eventually_ge_atTop P] with N i _ v
  exact g (v.res i)

lemma Bounded.dweight {T : Template A n} {v : Visit A} {d}
    (r : T.Bounded v d) (w) :
    T.dflag (.weight w) v = T.dflag (.weight (trimIx d w)) v :=
  congrArg (glSub _) (Radius.W r w)

lemma Bounded.dhodge {T : Template A n} {v : Visit A} {d}
    (r : T.Bounded v d) (p) :
    T.dflag (.hodge p) v = T.dflag (.hodge (trimIx d p)) v :=
  congrArg (glSub _) (Radius.F r p)

theorem frames_flags [CrossKit] [GenericSources] [FlagFlow] (T : Template M n) :
    ∀ᶠ N in atTop, ∀ e : M ≤ N, ∀ q : FlagIx, ∃ (G : GL n N) (S : Set n),
      ∀ v : Visit N, T.dflag q (v.res e) = Submodule.span ℂ ((G.val.map v.c).col '' S) := by
  obtain ⟨s⟩ := M.complex
  obtain ⟨d,h⟩ := T.eventually_bounded
  let := plain n
  filter_upwards [h, eventually_all.mpr (fun w : Window d =>
    (FlagFlow.flows s T (.weight w)).frame), eventually_all.mpr (fun p : Window d =>
    (FlagFlow.flows s T (.hodge p)).frame)] with N r W F e q
  cases q with
  | weight w =>
      simp_rw [fun v => (r e v).dweight w]
      exact W _ e
  | hodge p =>
      simp_rw [fun v => (r e v).dhodge p]
      exact F _ e

end Template
end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
