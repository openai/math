module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Filtrations
public import OAI.NumberTheory.Transcendence.Groups.RSys.Biprod
public import OAI.NumberTheory.Transcendence.Groups.RSys.GradeDefs
import OAI.NumberTheory.Transcendence.Groups.RSys.Sub
import OAI.NumberTheory.Transcendence.Groups.Hodge.BoundsProj

/-!
# Relations between systems

We use subspaces of a direct sum to represent both subquotient
presentations and embeddings of a grade. This combines

* good behavior under frame changes,
* good spreading for subsystems,
* the possibility of writing basis columns (LinkTable).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked
open Matrix Function Groups

variable {n m r : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

namespace Relates

def left (S : Space (n ⊕ m)) : Space n :=
  S.map (matFst n m ℂ).mulVecLin

def overL (S : Space (n ⊕ m)) (V : Space n) : Space (n ⊕ m) :=
  S ⊓ V.comap (matFst n m ℂ).mulVecLin

def overR (S : Space (n ⊕ m)) (V : Space m) : Space (n ⊕ m) :=
  S ⊓ V.comap (matSnd n m ℂ).mulVecLin

/-- Image under the relation. -/
def image (S : Space (n ⊕ m)) (V : Space m) : Space n :=
  left (overR S V)

/-- Right projection injective, left projection surjective. -/
def Presents (S : Space (n ⊕ m)) : Prop :=
  overR S ⊥ = ⊥ ∧ left S = ⊤

/-- Left projection bijective onto V, right projection with kernel
corresponding to W ∩ V. -/
def Grade (S : Space (n ⊕ m)) (V W : Space n) : Prop :=
  overL S ⊥ = ⊥ ∧ left S = V ∧ overR S ⊥ = overL S W

/-! ## Equivariance -/

section
variable (a : GL n ℂ) (b : GL m ℂ) (S : Space (n ⊕ m))

lemma left_gl :
    glSub a (left S) = left (glSub (glSum (a,b)) S) :=
  msq_glSub_map (by exact msq_matFst _ _) _

lemma overL_gl (V) :
    glSub (glSum (a,b)) (overL S V) =
      overL (glSub (glSum (a,b)) S) (glSub a V) := by
  rw [overL, map_inf, overL]
  congr 1
  exact msq_glSub_comap (by exact msq_matFst _ _) _

lemma overR_gl (V) :
    glSub (glSum (a,b)) (overR S V) =
      overR (glSub (glSum (a,b)) S) (glSub b V) := by
  rw [overR, map_inf, overR]
  congr 1
  exact msq_glSub_comap (by exact msq_matSnd _ _) _

lemma image_gl (V) :
    glSub a (image S V) =
      image (glSub (glSum (a,b)) S) (glSub b V) := by
  rw [image, left_gl a b, overR_gl, image]

lemma presents_gl : Presents (glSub (glSum (a,b)) S) ↔ Presents S := by
  unfold Presents
  have e := overR_gl a b S ⊥
  rw [map_bot] at e
  simp [← left_gl, ← e]

lemma grade_gl (V W) :
    Grade (glSub (glSum (a,b)) S) (glSub a V) (glSub a W) ↔ Grade S V W := by
  unfold Grade
  have e := overR_gl a b S ⊥
  have f := overL_gl a b S ⊥
  rw [map_bot] at e f
  simp [← left_gl, ← e, ← f, ← overL_gl]

end

/-! ## Algebraic tests -/

section
open ConstructibleMaps
variable [Rel n] [Rel m] [Discrete n] [Discrete m]

instance : Stable (left (n := n) (m := m)) := by
  constructor
  intro l S h
  change Sync l (fun i => (matFst n m ℂ).mulVec '' (S i))
  simp only [show (matFst n m ℂ).mulVec = _ from funext matFst_mulVec]
  ac_sync

instance : Stable (overL (n := n) (m := m)) := by
  constructor
  intro l S h V g
  change Sync l (fun i => {x | x ∈ S i ∧ matFst n m ℂ *ᵥ x ∈ V i})
  simp only [matFst_mulVec]
  ac_sync

instance : Stable (overR (n := n) (m := m)) := by
  constructor
  intro l S h V g
  change Sync l (fun i => {x | x ∈ S i ∧ matSnd n m ℂ *ᵥ x ∈ V i})
  simp only [matSnd_mulVec]
  ac_sync

local instance : Stable (⊥ : Space n) := stable_space definedOver_sub_bot
local instance : Stable (⊤ : Space n) := stable_space definedOver_sub_top

instance : Stable (image (n := n) (m := m)) := by unfold image; ac_sync
instance : Stable (Presents (n := n) (m := m)) := by unfold Presents; ac_sync
instance : Stable (Grade (n := n) (m := m)) := by unfold Grade; ac_sync

end

/-! ## Relations in column coordinates -/

section
variable [Fintype r] (C : Matrix (n ⊕ m) r ℂ)

omit [DecidableEq m] in
lemma left_columns :
    left (columns C) = columns C.toRows₁ := by
  rw [left,columns,columns,← mat_range_mul,matFst_mul]

omit [DecidableEq m] in
lemma overL_columns (V) :
    overL (columns C) V = (V.comap C.toRows₁.mulVecLin).map C.mulVecLin := by
  rw [overL,columns,← Submodule.map_comap_eq,← Submodule.comap_comp,
    ← mulVecLin_mul,matFst_mul]

omit [DecidableEq n] in
lemma overR_columns (V) :
    overR (columns C) V = (V.comap C.toRows₂.mulVecLin).map C.mulVecLin := by
  rw [overR,columns,← Submodule.map_comap_eq,← Submodule.comap_comp,
    ← mulVecLin_mul,matSnd_mul]

lemma image_columns (V) :
    image (columns C) V = (V.comap C.toRows₂.mulVecLin).map C.toRows₁.mulVecLin := by
  rw [image,left,overR_columns,← Submodule.map_comp,← mulVecLin_mul,matFst_mul]

lemma presents_columns (h : FullRank C) :
    Presents (columns C) ↔ Injective C.toRows₂.mulVec ∧ Surjective C.toRows₁.mulVec := by
  rw [Presents,left_columns,overR_columns,Submodule.comap_bot,
    ← Submodule.map_bot C.mulVecLin,
    (Submodule.map_injective_of_injective (f := C.mulVecLin) h).eq_iff, mat_ker_eq_bot,
    columns, mat_range_eq_top]

lemma grade_columns (h : FullRank C) (V W) :
    Grade (columns C) V W ↔ Injective C.toRows₁.mulVec ∧
      columns C.toRows₁ = V ∧ C.toRows₂.mulVecLin.ker = W.comap C.toRows₁.mulVecLin := by
  have i := Submodule.map_injective_of_injective (f := C.mulVecLin) h
  rw [Grade,left_columns,overL_columns,overL_columns,overR_columns,
    Submodule.comap_bot,Submodule.comap_bot, ← Submodule.map_bot C.mulVecLin,
    i.eq_iff,i.eq_iff, mat_ker_eq_bot]

end

/-! ## Application to systems -/

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {X : RSys K I n} {Y : RSys K I m} {h : HT → I}
variable {S : Space (n ⊕ m)}

theorem exists_presents (h : X.Subquotient Y) :
    ∃ S, (X.sum Y).IsSub S ∧ Presents S := by
  obtain ⟨_,_,g,f,b,i,a,s⟩ := h
  have j : FullRank (fromRows f g) :=
    minj_of_mul (A := matSnd n m ℂ) (by rwa [matSnd_mul_rows])
  exact ⟨_,(a.fromRows b).range,(presents_columns _ j).mpr ⟨i,s⟩⟩

theorem exists_grade [DecidableEq r] [Fintype r] {Z : RSys K I r}
    {w} (hZ : X.WeightQuot h w Z)
    {A} (hA : Z.IsHom Y A) (hi : Injective A.mulVec) :
    ∃ S, (X.sum Y).IsSub S ∧ Grade S (X.W h w) (X.W h (w-1)) := by
  obtain ⟨_,_,f,g,a,i,e,b,-,k⟩ := hZ
  have j : FullRank (fromRows f (A*g)) :=
    minj_of_mul (A := matFst n m ℂ) (by rwa [matFst_mul_rows])
  refine ⟨_,(a.fromRows (hA.comp b)).range,(grade_columns _ j ..).mpr ⟨i,e,?_⟩⟩
  exact (mat_ker_mul_of_injective hi).trans k

theorem Presents.image_flag (p : Presents S) (hS : (X.sum Y).IsSub S)
    (y : Y.Exhausts h) (q : FlagIx) :
    image S (q.sub Y h) = q.sub X h := by
  obtain ⟨_,Z,C,b,j,e⟩ := hS.exists_mono
  change columns C = S at e
  subst S
  rw [image_columns]
  obtain ⟨i,s⟩ := (presents_columns _ j).mp p
  have z := y.of_mono b.toRows₂ i
  cases q with
  | weight w =>
      rw [FlagIx.sub,FlagIx.sub, b.toRows₂.comap_W_of_mono z i, b.toRows₁.map_W_of_epi z s]
  | hodge w =>
      rw [FlagIx.sub,FlagIx.sub, b.toRows₂.comap_F_of_mono z i, b.toRows₁.map_F_of_epi z s]

end Relates

/-! ## Spreading relations -/

open AlgebraicGeometry ConstructibleMaps ModelQ
open Relates

variable {k : Type} [Field k] [CharZero k] {s : k →+* ℂ}
variable {M N : ModelQ k} [Rel n] [Discrete n] [Rel m] [Discrete m]

def LiftsFlag (s : k →+* ℂ) (T : Template M n) (P : Visit M → Space n → Prop) : Prop :=
  ∃ (N : ModelQ k) (e : M ≤ N) (B : (Sp N).pt ℂ → Space n), Tame.Step B ∧
    (∀ v : Visit N,
      (T.gsys v.s (v.t.comp (into e))).IsSub (B v.pt) ∧ P (v.res e) (B v.pt)) ∧
    Flows s (fun v : Visit N => glSub (T.period (v.res e).c) (B v.pt))

namespace Template

variable {T : Template M n} {U : Template M m} [CrossKit]

lemma lifts_flag {P : Visit M → Space n → Prop}
    {V} (h : (T.gsys s M.inc).IsSub V) (hp : P (.generic M s) V)
    {Q : Visit M → Space n → Prop}
    (q : Flows s Q) (g : ∀ v W, Q v (glSub (T.period v.c) W) ↔ P v W) :
    LiftsFlag s T P := by
  obtain ⟨N,e,B,st,gen,b,f⟩ := spread_flag h
  have z : Flows s (fun v : Visit N => P (v.res e) (B v.pt)) := by
    simp only [← g]
    exact (q.restrict e).ap f
  obtain ⟨J,j,p⟩ := z.spread (by subst V; exact hp)
  refine ⟨J,e.trans j,_,st.comp (Geo.SA.pt (Sp.map (into j))), ?_, ?_⟩
  · intro v
    rw [← Visit.res_pt]
    exact ⟨b (v.res j), p v⟩
  · simp only [← Visit.res_pt]
    exact f.restrict j

theorem presents_lifts (h : (T.gsys s M.inc).Subquotient (U.gsys s M.inc)) :
    LiftsFlag s (T.sum U) (fun _ => Presents) := by
  obtain ⟨S,b,p⟩ := exists_presents h
  exact lifts_flag (by simpa using b) p (.constant Presents) (by
    intro v W
    rw [period, presents_gl])

theorem grade_lifts [FlagFlow] [DecidableEq r] [Fintype r] {Z : GSys s r}
    {w} (h : (T.gsys s M.inc).WeightQuot (MumfordTate.hodgeGauge s) w Z)
    {A} (hA : Z.IsHom (U.gsys s M.inc) A) (hi : Injective A.mulVec) :
    LiftsFlag s (T.sum U)
      (fun v S => Grade S (T.bflag (.weight w) v) (T.bflag (.weight (w-1)) v)) := by
  obtain ⟨S,b,p⟩ := exists_grade h hA hi
  exact lifts_flag (by simpa using b) p
    ((FlagFlow.flows s T (.weight w)).map₂ (FlagFlow.flows s T (.weight (w-1)))
      (fun V W S => Grade S V W))
    (by intro v W; rw [period,dflag,dflag,grade_gl])

/-- If a filtration in dR coordinates flows on a presentation,
then also on the presented template. -/
theorem flow_of_subquotient [GenericSources]
    (h : (T.gsys s M.inc).Subquotient (U.gsys s M.inc))
    {q} (f : Flows s (U.dflag q)) :
    Flows s (T.dflag q) := by
  obtain ⟨N,e,B,-,b,g⟩ := presents_lifts h
  apply (Flows.res_iff e).mp
  have z := g.map₂ (f.restrict e) Relates.image
  refine (congrArg (Flows s) (funext fun v => ?_)).mp z
  obtain ⟨hv,p⟩ := b v
  rw [gsys] at hv
  rw [period,dflag,dflag, ← image_gl]
  unfold bflag
  exact congrArg _ (p.image_flag hv (U.good (v.res e)).mhs.exhausts q)

end Template
end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
