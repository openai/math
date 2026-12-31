module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.Jet
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor.Motor.Propagation

/-!
# Infinitesimal rotations: reachable jets

The ambient Hilbert space V for the angular operators; every Lie
coordinate on a detected cut has a response in V. This means: it
is the differential of a scalar jet whose node evaluations are dust,
and in Gram space these evaluations are fixed continuous-linear
functions (in V) of the corresponding price vectors. For a differential
coming from a representation, use the price formula at a child and
linearity from the projection argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor.Motor

open Set Filter Topology
open scoped RealInnerProductSpace Analysis.Langlands.Frobenius MatInner
variable {G : Type} [Group G] [TopologicalSpace G]
variable {S : UDual G → Prop} {d : UDual G → ℝ}
variable [CompactSpace G]
variable (M : Motor S d)
variable {i j : Node S} {X : UDual G}

open Kernel
variable {c : Cut G}

def hull := (Submodule.span ℝ (range M.v)).topologicalClosure

abbrev V := ↥M.hull

def seed (i : Node S) : M.V :=
  ⟨M.v i, Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self _))⟩

instance : CompleteSpace M.V :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

instance : Nontrivial M.V :=
  ⟨M.seed [], 0, fun e => M.nonzero (congrArg Subtype.val e)⟩


lemma hull_closed : IsClosed (M.hull : Set (M.Z.Gram ℝ)) :=
  Submodule.isClosed_topologicalClosure _

lemma induction_seed (P : M.V → Prop) (c : IsClosed {x | P x}) (base : ∀ i, P (M.seed i))
    (add : ∀ x y, P x → P y → P (x+y)) (smul : ∀ (a : ℝ) x, P x → P (a • x))
    (x) : P x := by
  let U : Submodule ℝ M.V :=
    { carrier := {v | P v}
      add_mem' := add _ _
      smul_mem' := smul
      zero_mem' := by
        change P 0
        simpa using smul 0 _ (base []) }
  have le : M.hull ≤ U.map M.hull.subtype :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (by
      rintro _ ⟨i,rfl⟩; exact ⟨M.seed i,base i,rfl⟩))
      (M.hull_closed.isClosedEmbedding_subtypeVal.isClosedMap _ c)
  obtain ⟨y,hy,e⟩ := le x.prop
  exact (show y = x from Subtype.ext e) ▸ hy

lemma op_ext {A B : M.V →L[ℝ] M.V} (h : ∀ i, A (M.seed i) = B (M.seed i)) : A = B :=
  ContinuousLinearMap.ext (M.induction_seed (fun x => A x = B x)
    (isClosed_eq A.continuous B.continuous) h (fun _ _ h g => by rw [map_add,map_add,h,g])
    (fun _ _ h => by rw [map_smul,map_smul,h]))

def atNode (c : Cut G) (i : Node S) x := c.q (gauge i x)

omit [CompactSpace G] in
@[fun_prop] lemma atNode_cont (c : Cut G) (i : Node S) : Continuous (atNode c i) :=
  c.q.continuous.comp (gauge_cont i)

/-- A Lie coordinate represented by an operator on V. -/
def Response (c : Cut G) (x : LieAlg c.H) (J : M.V →L[ℝ] M.V) :=
  ∃ f, Jet f (innerSL ℝ x) ∧ ∀ i, M.Z.Dust (f ∘ atNode c i) ∧
    M.Z.vec (f ∘ atNode c i) = (J (M.seed i)).val

section
variable {M} {x y : LieAlg c.H} {J K : M.V →L[ℝ] M.V}

lemma Response.add (h : M.Response c x J) (k : M.Response c y K) :
    M.Response c (x+y) (J+K) := by
  obtain ⟨f,hf,a⟩ := h
  obtain ⟨g,hg,b⟩ := k
  refine ⟨fun h => f h + g h, by rw [map_add]; exact hf.add hg, fun i =>
    ⟨(a i).1.add (b i).1, (map_add ..).trans (congrArg₂ (·+·) (a i).2 (b i).2)⟩⟩

lemma Response.smul (h : M.Response c x J) (a : ℝ) : M.Response c (a • x) (a • J) := by
  obtain ⟨f,hf,l⟩ := h
  refine ⟨fun h => a • f h, ?_, fun i =>
    ⟨(l i).1.map (a • ContinuousLinearMap.id ℝ ℝ),
      (map_smul M.Z.vec a _).trans (congrArg (a • ·) (l i).2)⟩⟩
  simpa using hf.smul a

end

lemma response_zero (c : Cut G) : M.Response c 0 0 :=
  ⟨fun _ => 0, by rw [map_zero]; exact jet_zero, fun _ => ⟨Zoom.dust_zero,map_zero _⟩⟩

private lemma child_vec (k : Key S) (i : Node S) :
    M.Z.map k.L (M.Z.vec (shift i k.X (1+d k.X))) =
      (M.η k)⁻¹ • M.v (some k :: i) := by
  let s := shift i k.X (1+d k.X)
  have l : M.Z.Light s := (M.shift_dust k.active ..).light
  have e : M.v (some k :: i) = M.η k • M.Z.vec (fun x => k.L (s x)) :=
    (Zoom.vec_eq (δ_cont _) (continuous_const.mul (l.map k.L).cont)
      (M.step i (some k))).trans (M.Z.vec_mul ..)
  rw [e,inv_smul_smul₀ (M.pos k).ne']
  exact Zoom.map_vec k.L l

private lemma in_hull (k : Key S) (i : Node S) :
    M.Z.map k.L (M.Z.vec (shift i k.X 0)) ∈ M.hull := by
  have e := M.child_vec k i
  rw [M.shift_vector k.active,map_sub,map_smul,Zoom.map_tens] at e
  rw [sub_eq_iff_eq_add.mp e]
  have l (a : ℝ) : M.Z.tens a (M.v i) = a • M.v i := by
    rw [v,Zoom.tens_vec _ (M.dust i).light,← Zoom.vec_mul]
    exact congrArg M.Z.vec (funext fun _ => mul_comm ..)
  rw [l]
  exact M.hull.add_mem (M.hull.smul_mem _ (M.seed _).prop)
    (M.hull.smul_mem _ (M.hull.smul_mem _ (M.seed _).prop))

private lemma response_diff (hv : S X) (o : OnCut c X) (l : X.Mat →L[ℝ] ℝ)
    (x) (hx : l.comp o.lin = innerSL ℝ x) :
    ∃ J, M.Response c x J := by
  obtain ⟨T,t⟩ := M.plain_linear hv
  let F := (M.Z.map l).comp T
  have m (v : M.V) : F v.val ∈ M.hull := by
    refine M.induction_seed (fun v => F v.val ∈ M.hull)
      (M.hull_closed.preimage (F.continuous.comp continuous_subtype_val))
      ?_ ?_ ?_ v
    · intro i
      change M.Z.map l (T (M.v i)) ∈ _
      rw [← t]
      exact M.in_hull ⟨X,hv,l⟩ i
    · exact fun _ _ h k => by rw [Submodule.coe_add,map_add]; exact M.hull.add_mem h k
    · exact fun _ _ h => by rw [SetLike.val_smul,map_smul]; exact M.hull.smul_mem _ h
  let J : M.V →L[ℝ] M.V := F.restrict (fun v hv' => m ⟨v,hv'⟩)
  let f h := l (o.ρ h - 1)
  refine ⟨J,f,by rw [← hx]; exact o.jet.map l,fun i => ?_⟩
  have eq : f ∘ atNode c i = fun x => l (shift i X 0 x) :=
    funext fun x => by simp [f,atNode,shift_zero,o.eq]
  rw [eq]
  refine ⟨(M.shift_dust hv i 0).map l, ?_⟩
  change _ = M.Z.map l (T (M.v i))
  rw [← t,Zoom.map_vec _ (M.shift_dust hv i 0).light]

theorem response (hc : c.Detected S) (x : LieAlg c.H) : ∃ J, M.Response c x J := by
  let U : Submodule ℝ (LieAlg c.H) :=
    { carrier := {y | ∃ J, M.Response c y J}
      zero_mem' := ⟨_,M.response_zero c⟩
      add_mem' := by rintro _ _ ⟨_,a⟩ ⟨_,b⟩; exact ⟨_,a.add b⟩
      smul_mem' := by rintro t _ ⟨_,a⟩; exact ⟨_,a.smul t⟩ }
  change x ∈ U
  rw [hc.span U (fun X hv o => M.response_diff hv o)]
  exact Submodule.mem_top

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor.Motor
