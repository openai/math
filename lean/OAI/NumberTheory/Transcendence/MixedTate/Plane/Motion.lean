module

public import OAI.NumberTheory.Transcendence.MixedTate.Plane.Spec
public import Mathlib.GroupTheory.FreeGroup.Basic
public import OAI.NumberTheory.Transcendence.Groups.Group.Coordinates
import OAI.NumberTheory.Transcendence.Groups.Affine.Rational
import OAI.NumberTheory.Transcendence.Groups.RSys.Gen

/-!
# Perfect motions over the solvable field

Auxiliary transfer lemma. Act on periods by words in Hodge tori
and their conjugates. A polynomial in the moving periods vanishes
if its value at rest vanishes. For coefficients in the solvable field,
this applies on a deep enough derived group.
-/

@[expose] public noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate.Plane

open Groups

abbrev Moves := FreeGroup (GalC × HT)

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : HSys n) (Y : HSys m)

def act : Moves →* GL n ℂ :=
  FreeGroup.lift (fun p => twist p.1 (X.T p.2))

@[simp] lemma act_of (p) : act X (FreeGroup.of p) = twist p.1 (X.T p.2) :=
  FreeGroup.lift_apply_of


lemma act_mem (w : Moves) : act X w ∈ X.mt id := by
  induction w using FreeGroup.induction_on with
  | one => rw [map_one]; exact one_mem _
  | of p =>
    rw [act_of]
    exact X.definedOver_mt id p.1 (Fixes.rat _) (X.T_mem_mt id p.2)
  | inv_of p ih => rw [map_inv]; exact inv_mem ih
  | mul x y h k => rw [map_mul]; exact mul_mem h k

lemma act_sum (w : Moves) : act (X.sum Y) w = glSum (act X w, act Y w) := by
  suffices h : act (X.sum Y) = glSum.comp ((act X).prod (act Y)) from DFunLike.congr_fun h w
  ext p : 1
  simp [twist_glSum]

def e (j : Bool × n × n) (w : Moves) :=
  glEntries (X.P * act X w) j

def functions : Subalgebra qbar (Moves → ℂ) :=
  Algebra.adjoin _ (Set.range (e X))

lemma e_mem (j) : e X j ∈ functions X :=
  Algebra.subset_adjoin (Set.mem_range_self _)

lemma le_left : functions X ≤ functions (X.sum Y) := by
  rw [functions, Algebra.adjoin_le_iff]
  rintro _ ⟨⟨b,i,j⟩,rfl⟩
  change _ ∈ functions _
  convert e_mem (X.sum Y) (b,.inl i,.inl j) using 1
  funext w
  unfold e
  rw [act_sum, RSys.sum_P, ← map_mul]
  cases b
  · rfl
  rw [glEntries_true,glEntries_true,← map_inv]; rfl

lemma le_right : functions Y ≤ functions (X.sum Y) := by
  rw [functions, Algebra.adjoin_le_iff]
  rintro _ ⟨⟨b,i,j⟩,rfl⟩
  change _ ∈ functions _
  convert e_mem (X.sum Y) (b,.inr i,.inr j) using 1
  funext w
  unfold e
  rw [act_sum, RSys.sum_P, ← map_mul]
  cases b
  · rfl
  rw [glEntries_true,glEntries_true,← map_inv]; rfl

lemma eq_zero (h : X.Generic) {f} (hf : f ∈ functions X) (hz : f 1 = 0) :
    f = 0 := by
  rw [functions, Algebra.adjoin_range_eq_range_aeval] at hf
  obtain ⟨P,rfl⟩ := hf
  have e' w : (MvPolynomial.aeval (e X)).toRingHom P w =
      MvPolynomial.aeval (glEntries (X.P * act X w)) P :=
    MvPolynomial.comp_aeval_apply (e X) (Pi.evalAlgHom qbar _ w) P
  rw [e', map_one, mul_one] at hz
  funext w
  have hm : X.P * act X w ∈ zClosureOver qbar {X.P} :=
    h.symm ▸ (X.P_mul_mem_torsor _).mpr (X.mt_le_group id (act_mem X w))
  rw [e']
  exact (zInducing_glEntries.mem_zClosureOver_iff_polynomial equivariantOver_glEntries).mp
    hm P (by simpa)

variable (p : RSys.Pred qbar HT)

def Reach (f : Moves → ℂ) : Prop :=
  ∃ (n : Type) (_ : DecidableEq n) (_ : Fintype n) (X : HSys n), p X ∧
    ∃ A ∈ functions X, ∃ B ∈ functions X,
    ∃ k, ∀ w ∈ derivedSeries Moves k, B w ≠ 0 ∧ f w = A w / B w

variable {p X} {f g : Moves → ℂ}

lemma reach_of_mem (hx : p X) (h : f ∈ functions X) : Reach p f :=
  ⟨_,_,_,_,hx,_,h,_,one_mem _,0,by simp⟩

lemma Reach.vanish (hf : Reach p f) (hp : p.IsGeneric) (hz : f 1 = 0) :
    ∃ k, ∀ w ∈ derivedSeries Moves k, f w = 0 := by
  obtain ⟨n,d,t,X,hx,A,ha,B,hb,k,h⟩ := hf
  obtain ⟨ne,eq⟩ := h 1 (one_mem _)
  have z := eq_zero X (hp.generic hx) ha (by rw [eq_div_iff ne, hz, zero_mul] at eq; exact eq.symm)
  exact ⟨k, fun w hw => by rw [(h w hw).2, z, Pi.zero_apply, zero_div]⟩

lemma Reach.add (hf : Reach p f) (hg : Reach p g) (hp : p.IsGeneric) :
    Reach p (fun w => f w + g w) := by
  obtain ⟨n,d,t,X,hx,A,ha,B,hb,k,h⟩ := hf
  obtain ⟨m,r,s,Y,hy,C,hc,D,hd,l,j⟩ := hg
  replace ha := le_left X Y ha
  replace hb := le_left X Y hb
  replace hc := le_right X Y hc
  replace hd := le_right X Y hd
  refine ⟨_,_,_,_,hp.sum hx hy,_,add_mem (mul_mem ha hd) (mul_mem hb hc),_,mul_mem hb hd,
    max k l, fun w hw => ?_⟩
  obtain ⟨u,e⟩ := h w (derivedSeries_antitone _ (le_max_left ..) hw)
  obtain ⟨v,b⟩ := j w (derivedSeries_antitone _ (le_max_right ..) hw)
  exact ⟨mul_ne_zero u v, by beta_reduce; rw [e,b,div_add_div _ _ u v]; rfl⟩

lemma Reach.mul (hf : Reach p f) (hg : Reach p g) (hp : p.IsGeneric) :
    Reach p (fun w => f w * g w) := by
  obtain ⟨n,d,t,X,hx,A,ha,B,hb,k,h⟩ := hf
  obtain ⟨m,r,s,Y,hy,C,hc,D,hd,l,j⟩ := hg
  replace ha := le_left X Y ha
  replace hb := le_left X Y hb
  replace hc := le_right X Y hc
  replace hd := le_right X Y hd
  refine ⟨_,_,_,_,hp.sum hx hy,_,mul_mem ha hc,_,mul_mem hb hd,
    max k l, fun w hw => ?_⟩
  obtain ⟨u,e⟩ := h w (derivedSeries_antitone _ (le_max_left ..) hw)
  obtain ⟨v,b⟩ := j w (derivedSeries_antitone _ (le_max_right ..) hw)
  exact ⟨mul_ne_zero u v, by beta_reduce; rw [e,b,div_mul_div_comm]; rfl⟩

lemma reach_sol (hp : p.IsGeneric) (hx : p X) {c : ℂ} (hc : c ∈ solField p) :
    Reach p (fun _ => c) := by
  let F : IntermediateField qbar ℂ := {
    carrier := {c | Reach p (fun _ => c)}
    algebraMap_mem' c := reach_of_mem hx ((functions X).algebraMap_mem c)
    zero_mem' := reach_of_mem hx (zero_mem _)
    one_mem' := reach_of_mem hx (one_mem _)
    add_mem' := fun h k => Reach.add h k hp
    mul_mem' := fun h k => Reach.mul h k hp
    inv_mem' := by
      rintro c h
      rcases eq_or_ne c 0 with rfl|ne
      · rwa [_root_.inv_zero]
      obtain ⟨a,b,f,Y,hy,A,ha,B,hb,k,j⟩ := h
      refine ⟨a,b,f,Y,hy,B,hb,A,ha,k,fun w hw => ?_⟩
      obtain ⟨_,eq : c = _⟩ := j w hw
      subst c
      exact ⟨(div_ne_zero_iff.mp ne).1, inv_div ..⟩
  }
  suffices solField p ≤ F from this hc
  apply RSys.Pred.periodField_le_iff.mpr
  rintro m d f Y ⟨hy,sol⟩
  apply matrixField_le_iff.mpr
  intro i j
  obtain ⟨k,h⟩ := @Group.IsSolvable.solvable _ _ sol
  refine ⟨_,_,_,_,hy,_,e_mem Y (false,i,j),_,one_mem _,k,fun w hw => ?_⟩
  let L := (act Y).codRestrict _ (act_mem Y)
  have e' : L w ∈ derivedSeries _ k := map_derivedSeries_le_derivedSeries L k ⟨_,hw,rfl⟩
  have eq : act Y w = 1 := congrArg Subtype.val (show L w = 1 by simpa [h] using e')
  simp [e,eq]

variable {ι : Type}

def family (Z : ι → HSys n) : Moves →* (ι → GL n ℂ) :=
  MonoidHom.pi fun i => act (Z i)

/-- If a simultaneous motion is approximated by deep commutator words,
it moves the periods within their locus over the solvable field. -/
theorem transfer {Z : ι → HSys n} (hp : p.IsGeneric) (hz : ∀ i, p (Z i))
    {F : IntermediateField qbar ℂ} (hF : F ≤ solField p) {g}
    (hg : ∀ k, g ∈ zClosure (SetLike.coe ((derivedSeries Moves k).map (family Z)))) :
    (fun i => (Z i).P) * g ∈ zClosureOver F {fun i => (Z i).P} := by
  cases isEmpty_or_nonempty ι
  · exact subset_zClosureOver (Set.mem_singleton_iff.mpr (Subsingleton.elim ..))
  let P : ι → GL n ℂ := fun i => (Z i).P
  let entry (x : ι → GL n ℂ) (j : ι × Bool × n × n) := glEntries (x j.1) j.2
  have zi : ZInducing entry := by
    exact (zInducing_piMap (ι := ι) (fun _ => zInducing_glEntries (n := n))).of_factors
      (show Regular entry by unfold entry; fun_prop)
      (show Regular (fun y i j => y (i,j)) by fun_prop) (fun _ => rfl)
  have eq : EquivariantOver F entry :=
    fun σ _ x => funext (fun j => congrFun (twist_glEntries σ (x j.1)) j.2)
  apply (zi.mem_zClosureOver_iff_polynomial eq).mpr
  intro f hf
  have hr : Reach p (fun w => MvPolynomial.aeval (entry (P * family Z w)) f) := by
    clear hf
    induction f using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.aeval_C]
      exact reach_sol hp (hz (Classical.ofNonempty)) (hF c.prop)
    | add a b ha hb =>
      simp only [map_add]
      exact ha.add hb hp
    | mul_X a j ha =>
      simp only [map_mul,MvPolynomial.aeval_X]
      exact ha.mul (reach_of_mem (hz j.1) (e_mem _ j.2)) hp
  obtain ⟨k,hk⟩ := hr.vanish hp (by simpa using hf P rfl)
  have zc := ((zi.regular.mv_aeval f).comp
    (regular_const (y := P) |>.mul regular_id')).zClosed_eq_zero
  refine zClosure_minimal ?_ zc (hg k)
  rintro _ ⟨w,hw,rfl⟩
  exact hk w hw

end OAI.NumberTheory.Transcendence.MixedTate.Plane
