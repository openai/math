module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Generators
import OAI.LinearAlgebra.LocalRingTransvections

/-!
# Compact families of implementations

* Local decomposition: for determinant-one families, use the
  earlier Light.LocalSL row reduction on continuous germs at a
  point. Pulling back to continuous functions gives the actual
  local list of transvections.
* Such continuous products can be implemented by composing grid
  implementations, locally uniformly. Moreover for each fixed
  radius a single grid permutation around the point suffices,
  thanks to the tolerance in the shear lemma. So near the identity
  we can even use the identity permutation.

Completes CubeClaim.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Cube
open Filter Matrix
open scoped Topology

section Germ

variable {X : Type} [TopologicalSpace X] {l : Filter X}

def represent (l : Filter X) : C(X, ℝ) →+* Germ l ℝ where
  toFun f := (f : X → ℝ)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

def toRange (l : Filter X) : C(X, ℝ) →+* (represent l).range :=
  (represent l).rangeRestrict

lemma germ_eq {f g : C(X, ℝ)} :
    toRange l f = toRange l g ↔ ∀ᶠ x in l, f x = g x :=
  Subtype.ext_iff.trans Germ.coe_eq

lemma range_full (l : Filter X) : Function.Surjective (toRange l) :=
  RingHom.rangeRestrict_surjective _

lemma local_range {o : X} [l.NeBot] (hl : l ≤ 𝓝 o) : IsLocalRing (represent l).range := by
  have unit (f : C(X, ℝ)) (hf : 0 < f o) : IsUnit (toRange l f) := by
    -- Take the reciprocal in a neighborhood.
    obtain ⟨c,hc,h⟩ := exists_between hf
    let g : C(X, ℝ) := ⟨fun x => (max (f x) c)⁻¹,
      (f.continuous.max continuous_const).inv₀
        (fun _ => (hc.trans_le (le_max_right ..)).ne')⟩
    refine isUnit_iff_exists_inv.mpr ⟨toRange l g, ?_⟩
    rw [← map_mul,← (toRange l).map_one,germ_eq]
    filter_upwards [hl (f.continuous.continuousAt.eventually (lt_mem_nhds h))] with x hx
    change c < f x at hx
    change f x * (max (f x) c)⁻¹ = 1
    rw [max_eq_left hx.le,mul_inv_cancel₀ (hc.trans hx).ne']
  constructor
  intro a b eq
  obtain ⟨f,rfl⟩ := range_full _ a
  have : b = toRange l (1-f) := by rw [map_sub,map_one,← eq]; abel
  subst b
  rcases lt_or_ge 0 (f o) with h | h
  · exact .inl (unit f h)
  · exact .inr (unit _ (show 0 < 1 - f o by linarith))

end Germ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section
variable {R S : Type} [CommRing R] [CommRing S]

-- cf. Light.WideTurn (keeps_SL)
lemma map_step (f : R →+* S) (t : TransvectionStruct ι R) :
    f.mapMatrix t.toMatrix = transvection t.i t.j (f t.c) := by
  simp only [TransvectionStruct.toMatrix,transvection,_root_.map_add,_root_.map_one]
  exact congrArg _ (Matrix.map_single _ _ _ f)

lemma local_words [IsLocalRing S] (f : R →+* S) (hf : Function.Surjective f)
    (g : Matrix ι ι S) (hg : g.det = 1) :
    ∃ w : List (TransvectionStruct ι R),
      f.mapMatrix (w.map TransvectionStruct.toMatrix).prod = g := by
  refine OAI.LinearAlgebra.det_one_induction_on_transvections
    (fun p => ∃ w : List (TransvectionStruct ι R),
      f.mapMatrix (w.map TransvectionStruct.toMatrix).prod = p) ?_ ?_ ?_ g hg
  · exact ⟨[],_root_.map_one _⟩
  · intro i j hij c
    obtain ⟨d,rfl⟩ := hf c
    exact ⟨[⟨i,j,hij,d⟩],by simp only [List.map_cons,List.map_nil,List.prod_singleton,map_step]⟩
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a ++ b,by rw [List.map_append,List.prod_append,_root_.map_mul]⟩

end

section
variable {X : Type} [TopologicalSpace X]

def value (x : X) := (ContinuousMap.evalAlgHom ℝ ℝ x).toRingHom

abbrev Script (ι X : Type) [TopologicalSpace X] := List (TransvectionStruct ι C(X, ℝ))

def play (w : Script ι X) (x : X) :=
  (w.map (fun t => transvection t.i t.j (t.c x))).prod

lemma value_play (w : Script ι X) (x : X) :
    (value x).mapMatrix (w.map TransvectionStruct.toMatrix).prod = play w x := by
  rw [_root_.map_list_prod,List.map_map,play]
  simp only [Function.comp_def,map_step]
  rfl

lemma pointwise {l : Filter X} {F G : Matrix ι ι C(X, ℝ)}
    (eq : (toRange l).mapMatrix F = (toRange l).mapMatrix G) :
    ∀ᶠ x in l, (value x).mapMatrix F = (value x).mapMatrix G := by
  have : ∀ᶠ x in l, ∀ i j, F i j x = G i j x :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      germ_eq.mp (congrArg (fun m => m i j) eq)
  exact this.mono fun _ hx => Matrix.ext hx

lemma local_script {l : Filter X} [l.NeBot] {o : X} (hl : l ≤ 𝓝 o)
    (g : X → Matrix ι ι ℝ) (hg : Continuous g)
    (hd : ∀ᶠ x in l, (g x).det = 1) :
    ∃ w : Script ι X, ∀ᶠ x in l, play w x = g x := by
  let G : Matrix ι ι C(X, ℝ) := of (fun i j => ⟨fun x => g x i j,hg.matrix_elem i j⟩)
  have eval (x : X) : (value x).mapMatrix G = g x := Matrix.ext fun _ _ => rfl
  have det : ((toRange l).mapMatrix G).det = 1 := by
    rw [← RingHom.map_det,← _root_.map_one (toRange l),germ_eq]
    filter_upwards [hd] with x hx
    change value x G.det = 1
    rw [RingHom.map_det,eval,hx]
  let := local_range hl
  obtain ⟨w,eq⟩ := local_words _ (range_full l) _ det
  exact ⟨w,(pointwise eq).mono fun x hx => by rw [← value_play,hx,eval]⟩

end

local notation "Mat" => Matrix ι ι ℝ

def signShape (g d : Mat) : Prop :=
  if g.det = 1 then d = 1 else ∃ i, d = 1 - single i i 2

lemma pick_sign {g : Mat} (hg : |g.det| = 1) :
    ∃ D : Matrix ι ι ℤ, IsUnit D.det ∧ (extend D).det = g.det ∧ signShape g (extend D) := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hg with h | h
  · have : extend (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ (map_zero _) (_root_.map_one _)
    exact ⟨1,by simp,by simp [this,h], by simp [signShape,this,h]⟩
  have ne : g.det ≠ 1 := by rw [h]; norm_num
  have : Nonempty ι := by
    by_contra! e
    exact ne det_isEmpty
  obtain ⟨i⟩ := this
  let D := diagonal (fun j => if j = i then (-1 : ℤ) else 1)
  have det : D.det = -1 := by simp [D]
  refine ⟨D,by simp [det], ?_,?_⟩
  · exact ((Int.castRingHom ℝ).map_det D).symm.trans (by simp [det,h])
  · rw [signShape, ite_eq_right ne]
    use i
    ext j k
    by_cases hj : i = j
    · subst j; norm_num [extend,D,diagonal_apply,one_apply,single]; split <;> norm_num
    · simp [extend,D,diagonal_apply,one_apply,single,hj,Ne.symm hj]

lemma decomposition {g : Mat} (hg : |g.det| = 1) :
    ∃ (D : Matrix ι ι ℤ) (w : Script ι Mat), IsUnit D.det ∧ signShape g (extend D) ∧
      ∀ᶠ x in 𝓝 g, |x.det| = 1 → extend D * play w x = x := by
  obtain ⟨D,hD,det,form⟩ := pick_sign hg
  have ud : IsUnit (extend D).det := det.symm ▸ unit hg
  have : NeBot (𝓝[{x : Mat | x.det = g.det}] g) := nhdsWithin_neBot_of_mem (by simp)
  obtain ⟨w,hw⟩ := local_script
    (l := 𝓝[{x : Mat | x.det = g.det}] g) nhdsWithin_le_nhds
    (fun x => (extend D)⁻¹ * x) (by fun_prop)
    (by
      filter_upwards [self_mem_nhdsWithin] with x (hx : x.det = g.det)
      rw [det_mul,det_nonsing_inv,hx,← det]
      exact Ring.inverse_mul_cancel _ ud)
  rw [eventually_nhdsWithin_iff] at hw
  refine ⟨D,w,hD,form,?_⟩
  have ne : g.det ≠ -g.det := fun e => (unit hg).ne_zero (by linarith)
  filter_upwards [hw,(continuous_id.matrix_det.continuousAt (x := g)).eventually
    (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds ne)] with x h n hx
  have e := (abs_eq_abs.mp (hx.trans hg.symm)).resolve_right n
  rw [h e,← Matrix.mul_assoc,mul_nonsing_inv _ ud,Matrix.one_mul]

lemma elementary : ElementaryResult ι := by
  intro g hg
  obtain ⟨D,w,_,form,h⟩ := decomposition hg
  refine ⟨extend D,w.map (fun t => (t.i,t.j,(t.c : Mat → ℝ))),_,form,h,?_,?_⟩
  · intro a ha
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨t.hij,t.c.continuous.continuousOn⟩
  · intro x hx; rw [List.map_map]; exact hx

/-! ### Families from scripts -/

variable [Digit]

abbrev Schedule (ι : Type) := ∀ n : ℕ, Equiv.Perm (box ι n)

def Safe (K : ℝ) (g : Mat) (p : Schedule ι) : Prop :=
  |g.det| = 1 ∧ ∃ s f, ∀ n, Tracks K s g f (p n)

lemma Safe.mono {K L : ℝ} {g : Mat} {p} (h : Safe K g p) (le : K ≤ L) :
    Safe L g p := by
  obtain ⟨d,s,f,w⟩ := h
  exact ⟨d,s,f,fun n => (w n).mono le⟩

/-- Local uniformity plus, at each radius, local constancy near the basepoint. -/
def GridChart (o : Mat) (g : Mat → Mat) : Prop :=
  ∃ (K : ℝ) (p : Mat → Schedule ι),
    (∀ᶠ x in 𝓝 o, |x.det| = 1 → Safe K (g x) (p x)) ∧
    ∀ n, ∀ᶠ x in 𝓝 o, p x n = p o n

variable {o : Matrix ι ι ℝ}

lemma chart_integral {g : Matrix ι ι ℤ} (hg : IsUnit g.det) :
    GridChart o (fun _ => extend g) := by
  obtain ⟨d,K,s,w⟩ := integral hg
  exact ⟨K,fun _ n => ((Region.radius n).aut hg).toEquiv,
    .of_forall fun _ _ => ⟨d,s,_,fun n => (w n).1⟩, fun _ => .of_forall fun _ => rfl⟩

lemma GridChart.mul {g h : Mat → Mat} (hg : GridChart o g) (hh : GridChart o h) :
    GridChart o (fun x => g x * h x) := by
  obtain ⟨K,p,w,c⟩ := hg
  obtain ⟨L,q,v,d⟩ := hh
  obtain ⟨N,t⟩ := combine ι (max K L)
  refine ⟨N,fun x n => (q x n).trans (p x n),?_,?_⟩
  · filter_upwards [w,v] with x wx vx dx
    obtain ⟨dp,_,_,u⟩ := (wx dx).mono (le_max_left K L)
    obtain ⟨dq,_,_,b⟩ := (vx dx).mono (le_max_right K L)
    obtain ⟨det,s,_,_,z⟩ := t dq dp (b 0).toModel (u 0).toModel
    exact ⟨det,s,_,fun n => z (b n) (u n)⟩
  · intro n
    filter_upwards [c n,d n] with x hx hy
    rw [hx,hy]

lemma chart_step (t : TransvectionStruct ι C(Mat, ℝ)) :
    GridChart o (fun x => transvection t.i t.j (t.c x)) := by
  obtain ⟨K,hK⟩ := twill_codes ι (|t.c o| + 1)
  let d (x : Mat) (n : ℕ) := if |t.c x - t.c o| < mesh n then t.c o else t.c x
  refine ⟨K,fun x n => twill t.hij (d x n) n,?_,?_⟩
  · filter_upwards [t.c.continuous.abs.continuousAt.eventually
      (gt_mem_nhds (lt_add_one |t.c o|))] with x hx _
    obtain ⟨det,s,w⟩ := hK t.hij hx.le
    refine ⟨det,s,_,fun n => w n (d x n) ?_⟩
    unfold d
    split
    · exact le_of_lt ‹_›
    · simpa using (mesh_pos n).le
  · intro n
    filter_upwards [t.c.continuous.continuousAt.eventually
      (Metric.ball_mem_nhds (t.c o) (mesh_pos n))] with x hx
    unfold d; rw [ite_eq_left (show |t.c x - t.c o| < mesh n from hx)]
    simp

lemma chart_play (w : Script ι Mat) : GridChart o (play w) := by
  induction w with
  | nil =>
    change GridChart o (fun _ => 1)
    have one : extend (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ (map_zero _) (_root_.map_one _)
    rw [← one]
    exact chart_integral (by simp)
  | cons t w ih => exact (chart_step t).mul ih

lemma chart (h : |o.det| = 1) : GridChart o id := by
  obtain ⟨D,w,hD,_,hw⟩ := decomposition h
  obtain ⟨K,p,hp,pc⟩ := (chart_integral (o := o) hD).mul (chart_play w)
  refine ⟨K,p,?_,pc⟩
  filter_upwards [hp,hw] with x u v hx
  simpa only [v hx,id] using u hx

lemma compact {S : Set Mat} (hS : IsCompact S) :
    ∃ K, ∀ g ∈ S, |g.det| = 1 → ∃ p, Safe K g p := by
  let A := S ∩ {g | |g.det| = 1}
  have hA : IsCompact A :=
    hS.inter_right (isClosed_eq continuous_id.matrix_det.abs continuous_const)
  have : ∀ᶠ z : ℝ × Mat in atTop ×ˢ 𝓝ˢ A, |z.2.det| = 1 → ∃ p, Safe z.1 z.2 p := by
    refine hA.mem_prod_nhdsSet_of_forall fun g hg => ?_
    obtain ⟨K,p,w,_⟩ := chart hg.2
    exact mem_of_superset (prod_mem_prod (eventually_ge_atTop K) w)
      fun z hz hd => ⟨_, (hz.2 hd).mono hz.1⟩
  obtain ⟨K,hK⟩ := this.curry.exists
  exact ⟨K,fun g hg hd => subset_of_mem_nhdsSet hK (show g ∈ A from ⟨hg,hd⟩) hd⟩

public lemma icompact {S : Set (Matrix ι ι ℝ)} (hS : IsCompact S) :
    ∃ K, ∀ g ∈ S, |g.det| = 1 → ∀ n : ℕ, ∃ p : Equiv.Perm (box ι n), Implements K g p := by
  obtain ⟨K,u⟩ := compact hS
  obtain ⟨L,v⟩ := (implement ι K).exists
  refine ⟨L,fun g hg hd n => ?_⟩
  obtain ⟨p,_,_,_,w⟩ := u g hg hd
  exact ⟨p n,v hd (w n)⟩

public lemma near_identity (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ K, ∀ n : ℕ, ∀ᶠ g : Matrix ι ι ℝ in 𝓝 1, |g.det| = 1 →
      Implements K g (Equiv.refl (box ι n)) := by
  have d : |(1 : Matrix ι ι ℝ).det| = 1 := by simp
  obtain ⟨K,p,w,c⟩ := chart d
  obtain ⟨L,hL⟩ := (implement ι K).exists
  obtain ⟨B,b⟩ := isymm ι L
  obtain ⟨N,t⟩ := itrans ι B L
  obtain ⟨_,_,_,w₀⟩ := w.self_of_nhds d
  refine ⟨N,fun n => ?_⟩
  filter_upwards [w,c n] with g hg e dg
  obtain ⟨_,_,_,wg⟩ := hg dg
  have back := b d (hL d (w₀ n))
  rw [inv_one] at back
  simpa [e] using t d dg back (hL dg (wg n))

lemma implementations : ImplementationResults ι where
  compose := combine ι
  invert := reverse ι
  integral := integral
  transvection M := by
    obtain ⟨K,h⟩ := twill_codes ι M
    refine ⟨K,fun i j ne c hc => ?_⟩
    obtain ⟨d,s,w⟩ := h ne hc
    exact ⟨d,s,fun n => ⟨_,w n c (by simpa using (mesh_pos n).le),fun _ => rfl⟩⟩
  compact hS := by
    obtain ⟨K,u⟩ := compact hS
    refine ⟨K,fun g hg d => ?_⟩
    obtain ⟨p,_,s,f,w⟩ := u g hg d
    exact ⟨s,f,fun n => ⟨_,w n⟩⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.Cube

namespace OAI.NumberTheory.Transcendence.PeriodBounds

public theorem CubeClaim.of_prerequisites : CubeClaim :=
  fun _ _ _ => ⟨Cube.models,Cube.elementary,fun [_] => ⟨Cube.grids,Cube.implementations⟩⟩

end OAI.NumberTheory.Transcendence.PeriodBounds
