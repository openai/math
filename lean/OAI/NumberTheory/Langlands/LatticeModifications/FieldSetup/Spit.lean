module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Shoreline
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.GuildProof
import OAI.NumberTheory.Langlands.Place.Approximation
import OAI.NumberTheory.Langlands.MGL.Level

/-!
# Joint gauge choices

For gauge sets at finitely many places we can choose a rational
adjustment of the representative so that the local components
belong to even the level. Then by a single level remarking we
arrive at exact white coordinates.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Set

open MGL _root_.NumberField

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

section

variable {I : Type} [Finite I] (v : I → Place F) (inj : Function.Injective v)
include inj

omit inj in
private lemma openValGL (K : Type) [NormedField K] :
    IsOpenMap (Units.val : MGL n K → Matrix (Fin n) (Fin n) K) := by
  let D := {m : Matrix (Fin n) (Fin n) K | m.det ≠ 0}
  have dop : IsOpen D := isOpen_ne_fun continuous_id.matrix_det continuous_const
  let f (m : D) : MGL n K :=
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr m.property)).unit
  have cf : Continuous f := by
    refine Units.continuous_iff.mpr ⟨continuous_subtype_val,?_⟩
    simp only [Matrix.coe_units_inv]
    change Continuous (fun m : D => m.val⁻¹)
    apply continuous_iff_continuousAt.mpr
    intro m
    exact (continuousAt_matrix_inv m.val
      (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ m.property)).comp
        continuous_subtype_val.continuousAt
  intro s hs
  convert dop.isOpenMap_subtype_val _ (hs.preimage cf) using 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    have h : y.val ∈ D := ((Matrix.isUnit_iff_isUnit_det _).mp y.isUnit).ne_zero
    have e : f ⟨_,h⟩ = y := Units.ext rfl
    exact ⟨_, show f ⟨_,h⟩ ∈ s from e.symm ▸ hy,rfl⟩
  · rintro ⟨m,hm,rfl⟩
    exact ⟨f m,hm,rfl⟩

omit inj [NumberField F] in
private lemma approxM (K : I → Type) [∀ i, NormedField (K i)]
    [∀ i, Algebra F (K i)]
    (dens : DenseRange (algebraMap F (Π i, K i)))
    (U : ∀ i, Set (MGL n (K i)))
    (ho : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty) :
    ∃ m : Matrix (Fin n) (Fin n) F, ∀ i,
      (algebraMap F (K i)).mapMatrix m ∈ Units.val '' U i := by
  let A := Fin n → Fin n → Π i, (K i)
  let f : Matrix (Fin n) (Fin n) F → A :=
    Pi.map (fun _ => Pi.map (fun _ => algebraMap F _))
  have hf : DenseRange f := .piMap fun _ => .piMap fun _ => dens
  let q (i : I) (x : A) : Matrix (Fin n) (Fin n) (K i) :=
    Matrix.of fun a b => x a b i
  let P i := (q i) ⁻¹' (Units.val '' U i)
  have open' (i) : IsOpen (P i) :=
    (openValGL _ _ (ho i)).preimage
      (show Continuous (q i) from continuous_matrix fun a b =>
        (continuous_apply i).comp ((continuous_apply b).comp (continuous_apply a)))
  choose x hx using hne
  obtain ⟨m,hm⟩ := hf.exists_mem_open (isOpen_iInter_of_finite open')
    ⟨fun a b i => (x i).val a b, mem_iInter.mpr fun i => ⟨x i,hx i,rfl⟩⟩
  exact ⟨m,fun i => mem_iInter.mp hm i⟩

private lemma approx
    (U : ∀ i, Set (MGL n (v i).Comp))
    (ho : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty) :
    ∃ g : MGL n F, ∀ i, eval (v i) (rat g) ∈ U i := by
  cases isEmpty_or_nonempty I
  · exact ⟨1, isEmptyElim⟩
  obtain ⟨m,hm⟩ := approxM (fun i => (v i).Comp) (Place.denseRange_pi v inj) U ho hne
  have unit : IsUnit m := by
    let i := Classical.ofNonempty (α := I)
    obtain ⟨y,_,hy⟩ := hm i
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h
    apply ((Matrix.isUnit_iff_isUnit_det _).mp y.isUnit).ne_zero
    rw [hy]
    rw [← RingHom.map_det,h,map_zero]
  refine ⟨unit.unit, fun i => ?_⟩
  obtain ⟨y,hy,e⟩ := hm i
  simpa only [show y = eval (v i) (rat unit.unit) by exact Units.ext e] using hy

end

theorem white_level (S : FieldSetup F) (T : Finset Nat.Primes)
    (d : AutoSpace S.n F) :
    ∃ k ∈ S.b, k⁻¹ • d ∈ S.white T := by
  obtain ⟨m, pos, small⟩ := (basis_finLevel S.n F).mem_iff.mp
    (S.recipe_guild.isOpen.mem_nhds (Subgroup.one_mem _))
  have sub : levelK S.n F m ≤ S.b :=
    fun k hk => small (show (⟨k, levelK_le_finGL _ hk⟩ : FinGL S.n F) ∈ finLevel S.n F m from hk)
  obtain ⟨g,rfl⟩ := toAuto_surjective d
  let s := (FinPlace.p : FinPlace F → _) ⁻¹' (T : Set Nat.Primes)
  let : Finite s := T.finite_toSet.preimage' (fun p _ => FinPlace.finite_over F p)
  let v (i : s) := i.val.toPlace
  let U i := (· * eval (v i) g) ⁻¹' (levelAt S.n m (v i) : Set _)
  obtain ⟨a,ha⟩ := approx v (fun _ _ h => Subtype.ext (Place.finite.inj h)) U
    (fun i => (isOpen_levelAt _ pos.ne' _).preimage (continuous_id.mul continuous_const))
    (fun i => ⟨(eval (v i) g)⁻¹, by simp [U]⟩)
  let h := rat a * g
  let k := cut (range v) h
  have hk : k ∈ S.b := sub <| by
    rw [mem_levelK]
    intro w
    by_cases hw : w ∈ range v
    · rw [eval_cut_of_mem _ hw]
      rcases hw with ⟨i,rfl⟩
      rw [map_mul]
      exact ha i
    · rw [eval_cut_of_notMem _ hw]
      exact one_mem _
  refine ⟨k⁻¹, inv_mem hk, h*k⁻¹, ?_, fun p hp => ?_⟩
  · rw [toAuto_mul, toAuto_rat_mul]
  · funext w
    change eval w.val.toPlace _ = 1
    rw [map_mul,map_inv,eval_cut_of_mem _ _,mul_inv_cancel]
    exact ⟨⟨w.val, show w.val.p ∈ T from w.property.symm ▸ hp⟩,rfl⟩

/-- In any finite donor family choose a (possibly new) marking of the plaque,
with the same land, within the white palette. -/
theorem white_marking (S : FieldSetup F) (T : Finset Nat.Primes) (v : S.FanMap) :
    ∃ w : S.FanMap, w.land = v.land ∧ w.front ⊆ S.white T ∧
      ∀ i, w.base i ∈ S.white T := by
  obtain ⟨w,eq,h⟩ := v.regauge (S.white_level T)
  exact ⟨w,eq,w.front_tides (S.tides_white T) h,h⟩

/-!
## Remarking whole current

We can in fact re-mark by a map defined on all labels, by level shifts
constant on each archimedean orbit. Thus turns by offsets persist even
across sheet boundaries and across different plaques.
-/

/-- Level changer for marking into the simultaneous white palette. -/
structure Wash (S : FieldSetup F) (T : Finset Nat.Primes) where
  k : AutoSpace S.n F → MGL S.n (Adele F)
  level (d) : k d ∈ S.b
  shift (d) (g : Offset S.n F) : k ((Offset.adel g)⁻¹ • d) = k d
  white (d) : (k d)⁻¹ • d ∈ S.white T
  fix (d) : d ∈ S.white T → k d = 1

namespace Wash

variable {S : FieldSetup F} {T : Finset Nat.Primes}

private lemma commute (d : AutoSpace S.n F) (g : Offset S.n F) {k}
    (hk : k ∈ S.b) :
    k⁻¹ • (Offset.adel g)⁻¹ • d = (Offset.adel g)⁻¹ • k⁻¹ • d := by
  have e : Commute (Offset.adel g) k := commute_ofArch _ (S.b_le hk)
  rw [← mul_smul, ← mul_smul, ← mul_inv_rev, ← mul_inv_rev, e.eq]

lemma nonempty (S : FieldSetup F) (T : Finset Nat.Primes) : Nonempty (Wash S T) := by
  classical
  let P (d : AutoSpace S.n F) : Set (MGL S.n (Adele F)) :=
    {k | k ∈ S.b ∧ k⁻¹ • d ∈ S.white T}
  have ne (d) : (P d).Nonempty := S.white_level T d
  let pick (s : Set (MGL S.n (Adele F))) :=
    if 1 ∈ s then 1 else Classical.epsilon (· ∈ s)
  have ok (d) : pick (P d) ∈ P d := by
    unfold pick
    split
    · assumption
    · exact Classical.epsilon_spec (ne d)
  have ss (d) (g : Offset S.n F) : P d ⊆ P ((Offset.adel g)⁻¹ • d) := by
    intro k h
    refine ⟨h.1,?_⟩
    rw [commute _ _ h.1]
    exact S.tides_white T g h.2
  refine ⟨⟨fun d => pick (P d), fun d => (ok d).1, ?_, fun d => (ok d).2, ?_⟩⟩
  · intro d g
    apply congrArg pick
    refine Subset.antisymm ?_ (ss _ _)
    simpa using ss ((Offset.adel g)⁻¹ • d) g⁻¹
  · intro d h
    apply ite_eq_left
    exact ⟨one_mem _, by simpa using h⟩

variable (f : S.Wash T)

def push (d : AutoSpace S.n F) := (f.k d)⁻¹ • d

lemma turn (d : AutoSpace S.n F) (g : Offset S.n F) :
    f.push ((Offset.adel g)⁻¹ • d) = (Offset.adel g)⁻¹ • f.push d := by
  rw [push, f.shift, commute _ _ (f.level _)]
  rfl

def mark (v : S.FanMap) : S.FanMap :=
  v.remarked (fun i => f.k (v.base i)) (fun _ => f.level _)

lemma land (v : S.FanMap) : (f.mark v).land = v.land :=
  (v.remarked _ _).property

lemma front (v : S.FanMap) : (f.mark v).front = f.push '' v.front := by
  unfold FanMap.front
  rw [image_iUnion]
  refine iUnion_congr fun i => ?_
  rw [← image_comp]
  congr 1
  funext g
  exact (f.turn _ _).symm

lemma fresh (v : S.FanMap) : (f.mark v).front ⊆ S.white T := by
  rw [f.front]
  rintro _ ⟨d,_,rfl⟩
  exact f.white d

lemma slides {v w : S.FanMap} {g} (h : v.Slides w g) :
    (f.mark v).Slides (f.mark w) g := by
  rw [FanMap.Slides, f.front, f.front]
  rintro _ ⟨d,hd,rfl⟩
  dsimp only
  rw [← f.turn]
  exact mem_image_of_mem _ (h hd)

lemma compact {v : S.FanMap} (h : IsClosed v.front) :
    IsCompact (f.mark v).front := by
  let a (d : AutoSpace S.n F) (g : Offset S.n F) := (Offset.adel g)⁻¹ • d
  let m (i : Fin v.n) : Set (Offset S.n F) := v.mask i
  have c (d) : Continuous (a d) := Offset.continuous_adel.inv.smul continuous_const
  have eq : v.front = ⋃ i, a (v.base i) '' closure (m i) := by
    refine Subset.antisymm (iUnion_mono fun _ => image_mono subset_closure) ?_
    refine iUnion_subset fun i => ?_
    exact image_subset_iff.mpr (closure_minimal
      (image_subset_iff.mp (subset_iUnion (fun j => a (v.base j) '' m j) i))
      (h.preimage (c _)))
  rw [f.front, eq, image_iUnion]
  refine isCompact_iUnion (fun i => ?_)
  have t : f.push ∘ a (v.base i) = a (f.push (v.base i)) :=
    funext fun g => f.turn (v.base i) g
  rw [← image_comp,t]
  exact (v.mask i).property.compact.image (c _)

end Wash

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
