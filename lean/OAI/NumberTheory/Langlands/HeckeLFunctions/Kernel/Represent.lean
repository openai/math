module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Transverse
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.PlaceDiag

/-!
# Square and unary coefficient classes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open _root_.MeasureTheory CompactlySupported TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K]
  {P Q : Permission (TimeGroup K)}
open _root_.CategoryTheory

open Permission

variable {B : OpenSubgroup K}
  (E : HilbRep (TimeGroup B)) [FiniteDimensional ℂ E]

def Rolls (B : OpenSubgroup K) (P : Permission (TimeGroup K)) : Prop :=
  ∀ r, P.Respect P (roll B r)

abbrev actD (hp : Rolls B P) (r : Fin P.n → B) : P ⟶ P :=
  ⟨roll B r, hp r⟩

lemma actD_one (hp : Rolls B P) : actD hp 1 = 𝟙 P :=
  hom_ext (roll_one B)

lemma actD_mul (hp : Rolls B P) (r s) : actD hp (r*s) = actD hp s ≫ actD hp r :=
  hom_ext (roll_mul B r s)

variable (B) in
lemma curve_rolls : Rolls B (single (TimeGroup K)) :=
  roll_respects B _ (fun _ _ _ _ _ => Set.mem_univ _)

structure RangeD (h : C_c(ℝ, ℂ)) where
  time : Set ℝ
  open_time : IsOpen time
  support : tsupport ⇑h ⊆ time

namespace RangeD

open Langlands

def all (h : C_c(ℝ, ℂ)) : RangeD h := ⟨Set.univ, isOpen_univ, Set.subset_univ _⟩
def apart {h : C_c(ℝ, ℂ)} (hna : 0 ∉ tsupport ⇑h) : RangeD h :=
  ⟨{0}ᶜ, isClosed_singleton.isOpen_compl, fun x hx e => hna ((show x = 0 from e) ▸ hx)⟩

variable {h : C_c(ℝ, ℂ)} (r : RangeD h)

variable (K) in
def perms := {z : TimeGroup K | z.1.toAdd ∈ r.time}

omit [Group K] in
lemma open_perms : IsOpen (r.perms K) :=
  r.open_time.preimage continuous_fst.toAdd

variable (K) in
abbrev square := pair (r.perms K) r.open_perms

variable (B) in
lemma rolls : Rolls B (r.square K) := by
  apply roll_respects
  intro p a b z hz
  change Multiplicative.toAdd (1⁻¹ * z.1 * 1) ∈ r.time
  simpa using (show z.1.toAdd ∈ r.time from hz)

variable (K) in
abbrev diagArrow (hna : 0 ∉ r.time) : single (TimeGroup K) ⟶ r.square K :=
  diagSub r.open_perms hna

lemma diagArrow_roll (hna : 0 ∉ r.time) (k : Fin 1 → B) :
    actD (curve_rolls B) k ≫ r.diagArrow K hna =
      r.diagArrow K hna ≫ actD (r.rolls B) (relegs B (fun _ => 0) k) :=
  hom_ext (roll_relabel B (fun _ : Fin 2 => (0 : Fin 1)) k)

variable [GalCompact K]

lemma sliced_support (l) :
    tsupport ⇑(sliced (profile E h) l) ⊆ r.perms K :=
  fun z hz => r.support (time_mem_of_profile E h z (tsupport_sliced _ _ hz))

variable [Stabilizers K]

def graph : TwistBy (EndC E) ((r.square K).DvsC (PlacePt K)) :=
  Harmonic.graphProfile _ _ (sliced (profile E h)) (r.sliced_support E)

lemma graph_apply (l) :
    r.graph E l = squareD r.open_perms ⟨sliced (profile E h) l,r.sliced_support E l⟩ := rfl

end RangeD

variable [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {H : Harmonic K} [Nontrivial H]
    [(land K).DivPull]

structure Represents (hp : Rolls B P) (i j : Fin P.n)
    (v : TwistBy (EndC E) (P.DvsC (PlacePt K))) (x : H.RE (EndC E) P.n) : Prop where
  kernel : H.KernelE (deg K) v x
  stable (r : Fin P.n → B) : TwistBy.map (atEnds E i j r) (pullD (actD hp r)) v = v
  class_fixed : x ∈ H.invarPiece (roll B) (atEnds E i j) 2

omit [(land K).DivPull] in
variable {E} in
lemma represents (g : Geometry H) {hp : Rolls B P} {i j : Fin P.n}
    {v : TwistBy (EndC E) (P.DvsC (PlacePt K))} {x : H.RE (EndC E) P.n}
    (ker : H.KernelE (deg K) v x)
    (stable : ∀ r, TwistBy.map (atEnds E i j r) (pullD (actD hp r)) v = v) :
    Represents E hp i j v x :=
  ⟨ker,stable,ker.invariant g.mixed (actD hp) _ _ (fun _ => g.natural _) stable⟩

variable {w : H.RE (EndC E) 2}

section

variable {h : C_c(ℝ, ℂ)} (r : RangeD h)

lemma RangeD.graph_stable (k : Fin 2 → B) :
    TwistBy.map (atEnds E 0 1 k) (pullD (actD (r.rolls B) k)) (r.graph E) = r.graph E := by
  apply LinearMap.ext
  intro l
  rw [TwistBy.map_apply, graph_apply, graph_apply]
  let p := PairIdx.two
  let l' := l.comp (atEnds E 0 1 k)
  let b : CcOnC (r.perms K) := ⟨sliced (profile E h) l', r.sliced_support E l'⟩
  obtain ⟨hm,eq⟩ := pullD_graph_lt (actD (r.rolls B) k) p b p.lt
  refine eq.trans (congrArg (squareD (K := K) r.open_perms) (Subtype.ext ?_))
  change swing (incl B (atZero (k 0))) (incl B (atZero (k 1))) (sliced (profile E h) l') =
    sliced (profile E h) l
  ext1 z
  rw [swing_apply, show scale (incl B (atZero (k 0))) = 1 from Real.exp_zero, one_smul,
    sliced_apply, sliced_apply]
  exact congrArg l (profile_invariant E h k z)

lemma RangeD.represents (g : Geometry H)
    (hw : H.KernelGraphE (sliced (profile E h)) w) :
    Represents E (r.rolls B) (0 : Fin 2) (1 : Fin 2) (r.graph E) w :=
  Kernel.represents g ((H.kernelE_graph_iff (deg K) r.open_perms _ (r.sliced_support E) _).2 hw)
    (r.graph_stable E)

end

variable {h : TimeTest} (r : RangeD h)
variable [LocalReg K]

abbrev diagD (h : TimeTest) := unaryProfile (diagProfile E h)

lemma diag_stable (k : Fin 1 → B) :
    TwistBy.map (atEnds E 0 0 k) (pullD (actD (curve_rolls B) k)) (diagD E h) = diagD E h := by
  apply LinearMap.ext
  intro l
  rw [TwistBy.map_apply]
  let f := sliced (diagProfile E h) (l.comp (atEnds E 0 0 k))
  refine (pullD_unary _ _ f).trans (congrArg curveD ?_)
  ext1 x
  change turnC (incl B (atZero (k 0))) f x = _
  rw [turnC_apply, show scale (incl B (atZero (k 0))) = 1 from Real.exp_zero, one_smul]
  exact congrArg l (diagProfile_invariant E h x (atZero (k 0)))

lemma diag_represents (g : Geometry H) (c : Calibration H)
    (hw : H.KernelGraphE (sliced (profile E h)) w) :
    Represents E (curve_rolls B) (0 : Fin 1) (0 : Fin 1)
      (diagD E h) (H.pullRE dd (.id ℂ _) w) :=
  represents g (reg_ddE c (profile_cyl E h) hw) (diag_stable E)

lemma RangeD.transverse (hna : 0 ∉ r.time) :
    TwistBy.map (.id ℂ _) (pullD (r.diagArrow K hna)) (r.graph E) = diagD E h := by
  apply LinearMap.ext
  intro l
  let b : CcOnC (r.perms K) := ⟨sliced (profile E h) l,r.sliced_support E l⟩
  have hz : b.val 1 = 0 := by
    by_contra he
    exact hna (b.prop (subset_tsupport _ he))
  obtain ⟨u,hu,eu⟩ := pullD_diag r.open_perms (show 1 ∉ r.perms K from hna) b
  rw [TwistBy.map_apply]
  have e : u = sliced (diagProfile E h) l := by
    ext1 x
    rw [eu, diagProfile, sliced_localDiag, localDiag_apply]
    exact (bar_vanish _ hz).symm
  rw [e] at hu
  exact hu

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
