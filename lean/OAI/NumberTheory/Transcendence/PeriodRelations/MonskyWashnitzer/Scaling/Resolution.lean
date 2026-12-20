module

public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Scaling.Monomials

/-!
# Quasicoherent modules and resolution step

Work on the diagram of intersections, with `QC` just the
localization properties. Direct clearing of denominators
gives enough maps from strictly negative twists.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Scaling
namespace Kit

variable (k : Kit)

structure Mod where
  M (s : Face k.ι) : Type
  [add (s) : AddCommGroup (M s)]
  [module_ (s) : Module (k.R s) (M s)]
  res {s t} (h : s ≤ t) : M s →ₛₗ[k.r h] M t
  id {s} (x) : res (le_refl s) x = x
  comp {s t p} (h : s ≤ t) (g : t ≤ p) (x) : res g (res h x) = res (h.trans g) x

attribute [instance] Mod.add Mod.module_

def twist (n : ℕ) : k.Mod where
  M := k.R
  res h :=
    { toFun := fun x => k.θ h ^ n * k.r h x
      map_add' := by intros; rw [map_add,mul_add]
      map_smul' := fun a b => by
        change _ * k.r h (a*b) = _ * (_ * _)
        rw [map_mul,mul_left_comm] }
  id := by intros; change k.θ _ ^ n * _ = _; rw [θ_id,r_id,one_pow,one_mul]; rfl
  comp h g x := by
    change _ * k.r g (_ * _) = _ * _
    rw [map_mul,map_pow,← RingHom.comp_apply _ _ x,r_comp,← mul_assoc,← mul_pow,θ_comp]

def act : Option k.O → (s : Face k.ι) → k.R s →+* k.R s
  | none => fun _ => .id _
  | some c => k.scale c

lemma act_θ {s t} (c) (h : s ≤ t) : k.act c t (k.θ h) = k.θ h := by
  cases c
  · rfl
  · exact k.scale_θ _ _

lemma act_r {s t} (c) (h : s ≤ t) (x) :
    k.act c t (k.r h x) = k.r h (k.act c s x) := by
  cases c
  · rfl
  · exact k.scale_r _ _ _

namespace Mod

variable {k} (X : k.Mod) {Y Z : k.Mod}

structure Hom (Y : k.Mod) (c : Option k.O) where
  map (s) : X.M s →ₛₗ[k.act c s] Y.M s
  nat {s t} (h : s ≤ t) (x) : Y.res h (map s x) = map t (X.res h x)

def twistHom (n : ℕ) (c : Option k.O) : (k.twist n).Hom (k.twist n) c where
  map s := ⟨(k.act c s).toAddMonoidHom.toAddHom,fun _ _ => map_mul (k.act c s) _ _⟩
  nat {s t} h x := by
    let y : k.R s := x
    change k.θ h ^ n * k.r h (k.act c s y) = k.act c t (k.θ h ^ n * k.r h y)
    rw [map_mul, map_pow, act_θ]
    exact congrArg (fun z : k.R t => k.θ h ^ n * z) (k.act_r c h y).symm

structure Gen where
  n : ℕ
  pos : 0 < n
  val (s) : X.M s
  eqn {s t} (h : s ≤ t) : X.res h (val s) = k.θ h ^ n • val t

def Gen.map {X : k.Mod} {c} (g : X.Gen) (f : X.Hom Y c) : Y.Gen where
  n := g.n
  pos := g.pos
  val s := f.map s (g.val s)
  eqn h := by rw [f.nat,g.eqn,LinearMap.map_smulₛₗ,map_pow,act_θ]

open Filter

structure QC : Prop where
  clears {i s t} (d : k.Adds i s t) (y : X.M t) :
    ∃ n : ℕ, ∃ x, X.res d.le x = k.r d.le (k.ratio s i) ^ n • y
  detect {i s t} (d : k.Adds i s t) (x) : X.res d.le x = 0 →
    ∃ n : ℕ, k.ratio s i ^ n • x = 0

variable {X} {s t p : Face k.ι}

lemma QC.clears_late (q : X.QC) {i} (d : k.Adds i s t) (y) :
    ∀ᶠ n : ℕ in atTop, ∃ x, X.res d.le x = k.r d.le (k.ratio s i) ^ n • y := by
  obtain ⟨n,x,e⟩ := q.clears d y
  filter_upwards [eventually_ge_atTop n] with m hm
  exact ⟨k.ratio s i ^ (m-n) • x, by
    rw [LinearMap.map_smulₛₗ,map_pow,e, ← mul_smul,← pow_add,Nat.sub_add_cancel hm]⟩

lemma QC.detect_late (q : X.QC) {i} (d : k.Adds i s t) (x y)
    (e : X.res d.le x = X.res d.le y) :
    ∀ᶠ n : ℕ in atTop, k.ratio s i ^ n • x = k.ratio s i ^ n • y := by
  obtain ⟨n,h⟩ := q.detect d (x-y) (by rw [map_sub,e,sub_self])
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [← sub_eq_zero, ← smul_sub, ← Nat.sub_add_cancel hm, pow_add,mul_smul,h,smul_zero]

lemma add_grow (i : k.ι) (s) : k.Adds i s (Box.grow i s.val) :=
  ⟨Box.le_grow .., Finset.mem_insert_self .., fun _ h =>
    (Finset.mem_insert.mp h).symm.imp_right Eq.symm⟩

lemma QC.extend (q : X.QC) (hs : s.val = {anchor s}) (x : X.M s) :
    ∃ g : X.Gen, g.val s = x := by
  let i := anchor s
  let u (t : Face k.ι) := Box.grow i t.val
  have a (t) : k.Adds i t (u t) := add_grow ..
  have b (t) : s ≤ u t := by
    change s.val ⊆ (u t).val
    rw [hs]; exact Finset.singleton_subset_iff.mpr (a t).mem

  obtain ⟨n,pos,h⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (eventually_all.mpr (fun t => q.clears_late (a t) (X.res (b t) x)))).exists
  choose v hv using h
  have all (t p) (h : t ≤ p) :
      ∀ᶠ m : ℕ in atTop, k.ratio p i ^ m • X.res h (v t) =
        k.ratio p i ^ m • (k.θ h ^ n • v p) := by
    refine q.detect_late (a p) _ _ ?_
    have e : u t ≤ u p := Box.grow_mono _ h
    rw [comp, ← X.comp (a t).le e, hv, LinearMap.map_smulₛₗ,
      LinearMap.map_smulₛₗ _ (k.θ h ^ n),hv, X.comp,
      map_pow,map_pow,← mul_smul,← mul_pow]
    rw [← RingHom.comp_apply,r_comp,
      ← map_mul, ← r_ratio, ← RingHom.comp_apply,r_comp]
  obtain ⟨m,j⟩ := (eventually_all.mpr (fun t => eventually_all.mpr
    (fun p => eventually_all.mpr (all t p)))).exists

  have eqn (t p) (h : t ≤ p) :
      X.res h (k.ratio t i ^ m • v t) =
        k.θ h ^ (m+n) • (k.ratio p i ^ m • v p) := by
    rw [LinearMap.map_smulₛₗ,map_pow,r_ratio,mul_pow,mul_smul,j,
      pow_add,mul_smul,smul_comm (k.ratio p i ^ m)]
  refine ⟨⟨m+n,by omega,_,fun h => eqn _ _ h⟩, ?_⟩
  change k.ratio s i ^ m • _ = _
  have r : k.ratio s i = 1 := k.ratio_anchor _
  rw [r,one_pow,one_smul]
  obtain ⟨_,e⟩ := (q.detect_late (a s) (v s) x (by rw [hv,r,map_one,one_pow,one_smul])).exists
  simpa [r] using e

open Finsupp

variable (X)

abbrev Free (s : Face k.ι) := X.Gen →₀ k.R s

def freeRes (h : s ≤ t) : X.Free s →ₛₗ[k.r h] X.Free t :=
  lsum (k.R t) (fun g => (lsingle g).comp ((k.twist g.n).res h))

lemma free_single (h : s ≤ t) (g : X.Gen) (x) :
    X.freeRes h (single g x) = single g (k.θ h ^ g.n * k.r h x) :=
  lsum_single ..

lemma free_apply (h : s ≤ t) (x) (g) :
    (X.freeRes h x) g = k.θ h ^ g.n * k.r h (x g) := by
  classical
  induction x using induction_linear with
  | zero => simp
  | add x y a b => simp [a,b,mul_add]
  | single g' x =>
    by_cases e : g' = g <;> simp [free_single,e]

def cover : k.Mod where
  M := X.Free
  res := X.freeRes
  id := by intros; ext; simp [free_apply,θ_id,r_id]
  comp := by
    intros; ext
    rw [free_apply,free_apply,free_apply,map_mul,map_pow,← mul_assoc,
      ← mul_pow,θ_comp, ← RingHom.comp_apply, r_comp]

def inj (g : X.Gen) : (k.twist g.n).Hom X.cover none where
  map _ := lsingle g
  nat _ _ := free_single ..

def pr (g : X.Gen) : X.cover.Hom (k.twist g.n) none where
  map _ := lapply g
  nat _ _ := (free_apply ..).symm

lemma split (x : X.cover.M s) :
    ∀ᶠ u : Finset X.Gen in atTop,
      ∑ g ∈ u, (X.inj g).map s ((X.pr g).map s x) = x := by
  classical
  let y : X.Free s := x
  change ∀ᶠ u in atTop, (∑ g ∈ u, single g (y g)) = y
  filter_upwards [eventually_ge_atTop y.support] with u h
  ext g : 1
  simp only [finsetSum_apply, single_apply, Finset.sum_ite_eq']
  split
  · rfl
  · exact (notMem_support_iff.mp (mt (fun e => h e) ‹_›)).symm

def val (s : Face k.ι) : X.Free s →ₗ[k.R s] X.M s :=
  lsum (k.R s) (fun g => LinearMap.toSpanSingleton _ _ (g.val s))

lemma val_single (s) (g : X.Gen) (x) :
    X.val s (single g x) = x • g.val s :=
  lsum_single ..

lemma val_nat (h : s ≤ t) (x) : X.res h (X.val s x) = X.val t (X.freeRes h x) := by
  induction x using induction_linear with
  | zero => simp
  | add _ _ a b => simp [a,b]
  | single g x =>
    rw [val_single,free_single,val_single,LinearMap.map_smulₛₗ,g.eqn,← mul_smul,mul_comm]

def aug : X.cover.Hom X none := ⟨X.val,X.val_nat⟩

variable {X} {c : Option k.O} (f : X.Hom Y c)

def Hom.up (s) : X.Free s →ₛₗ[k.act c s] Y.Free s :=
  lsum (k.R s) (fun g => (lsingle (g.map f)).comp ((twistHom g.n c).map s))

lemma Hom.up_single (s) (g : X.Gen) (x) :
    f.up s (single g x) = single (g.map f) (k.act c s x) :=
  lsum_single ..

def Hom.cover : X.cover.Hom Y.cover c where
  map := f.up
  nat {s t} h := by
    change ∀ x : X.Free s, Y.freeRes h (f.up s x) = f.up t (X.freeRes h x)
    intro x
    induction x using induction_linear with
    | zero => simp
    | add _ _ a b => simp [a,b]
    | single g x =>
      rw [up_single,free_single,free_single,up_single,map_mul,map_pow,act_θ,act_r]; rfl

lemma Hom.cover_inj (s) (g : X.Gen) (x) :
    f.cover.map s ((X.inj g).map s x) =
      (Y.inj (g.map f)).map s ((twistHom g.n c).map s x) :=
  up_single ..

lemma Hom.cover_aug (s) (x) : Y.aug.map s (f.cover.map s x) = f.map s (X.aug.map s x) := by
  change Y.val s (f.up s x) = f.map s (X.val s x)
  induction x using induction_linear with
  | zero => simp
  | add _ _ a b => rw [map_add,map_add,a,b,map_add,map_add]
  | single g x => rw [up_single,val_single,val_single, LinearMap.map_smulₛₗ]; rfl

lemma QC.surj (q : X.QC) (s) : Function.Surjective (X.val s) := by
  induction h : s.val.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    let i := anchor s
    by_cases e : s.val = {i}
    · intro x
      obtain ⟨g,m⟩ := q.extend e x
      exact ⟨single g 1, by rw [val_single,m,one_smul]⟩
    have non : (s.val.erase i).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (fun b =>
        e ((Finset.insert_erase (anchor_mem s)).symm.trans (by rw [b]; rfl)))
    let t : Face k.ι := ⟨_,non⟩
    have d : k.Adds i t s := ⟨Finset.erase_subset _ _,anchor_mem s,
      fun j hj => if h : i = j then .inr h else .inl (Finset.mem_erase.mpr ⟨Ne.symm h,hj⟩)⟩

    intro x
    obtain ⟨j,y,v⟩ := q.clears d x
    obtain ⟨z,rfl⟩ := ih _ (h ▸ Finset.card_erase_lt_of_mem (anchor_mem s)) t rfl y
    rw [val_nat] at v
    obtain ⟨u,w⟩ := isUnit_iff_exists_inv'.mp (d.unit.pow j)
    exact ⟨u • X.freeRes d.le z, by rw [map_smul,v,← mul_smul,w,one_smul]⟩

variable (X)

lemma free_inj (h : s ≤ t) : Function.Injective (X.freeRes h) := by
  intro x y e
  ext g : 1
  have z := DFunLike.congr_fun e g
  rw [free_apply,free_apply] at z
  exact k.r_inj _ (((k.θ_unit _).pow _).mul_right_inj.mp z)

lemma free_clears {i} (d : k.Adds i s t) (x : X.Free t) :
    ∀ᶠ n : ℕ in atTop, ∃ y, X.freeRes d.le y = k.r d.le (k.ratio s i) ^ n • x := by
  induction x using induction_linear with
  | zero => exact Eventually.of_forall fun _ => ⟨0,by rw [map_zero,smul_zero]⟩
  | add _ _ a b =>
    filter_upwards [a,b] with n ⟨y,e⟩ ⟨z,f⟩
    exact ⟨y+z,by rw [map_add,e,f,smul_add]⟩

  | single g x =>
    obtain ⟨y,rfl⟩ : ∃ y, x = k.θ d.le ^ g.n * y :=
      ((k.θ_unit _).pow _).dvd
    obtain ⟨n,z,h⟩ := d.clear y
    filter_upwards [eventually_ge_atTop n] with m e
    refine ⟨single g (k.ratio s i ^ (m-n) * z), ?_⟩
    rw [free_single,map_mul,map_pow,h,← mul_assoc _ _ y, ← pow_add,Nat.sub_add_cancel e,
      smul_single,smul_eq_mul, mul_left_comm]

def rel : k.Mod where
  M s := LinearMap.ker (X.val s)
  res h := (X.freeRes h).restrict (fun x (e : X.val _ x = 0) =>
    show X.val _ _ = 0 by rw [← val_nat,e,map_zero])
  id x := Subtype.ext (X.cover.id x.val)
  comp h g x := Subtype.ext (X.cover.comp h g x.val)

def inc : X.rel.Hom X.cover none where
  map s := (LinearMap.ker (X.val s)).subtype
  nat _ _ := rfl

variable {X}

def Hom.rel : X.rel.Hom Y.rel c where
  map s := (f.cover.map s).restrict (fun x (e : X.aug.map s x = 0) =>
    show Y.aug.map s _ = 0 by rw [cover_aug,e,map_zero])
  nat h x := Subtype.ext (f.cover.nat h x.val)

lemma Hom.cover_inc (s) (x) :
    Y.inc.map s (f.rel.map s x) = f.cover.map s (X.inc.map s x) := rfl

lemma QC.ses (q : X.QC) (s) :
    Function.Injective (X.inc.map s) ∧
    Function.Exact (X.inc.map s) (X.aug.map s) ∧
    Function.Surjective (X.aug.map s) :=
  ⟨Subtype.val_injective, fun _ => ⟨fun e => ⟨⟨_,e⟩,rfl⟩, by rintro ⟨x,rfl⟩; exact x.property⟩,
    q.surj _⟩

lemma QC.rel (q : X.QC) : X.rel.QC where
  detect {i s t} d x e := ⟨0,Subtype.ext (by
    apply X.free_inj d.le
    change X.freeRes d.le (k.ratio s i ^ 0 • (x.val : X.Free s)) = X.freeRes d.le 0
    rw [pow_zero,one_smul,map_zero]
    exact congrArg Subtype.val e)⟩
  clears {i s t} d x := by
    obtain ⟨n,y,v⟩ := (X.free_clears d x.val).exists
    obtain ⟨m,e⟩ := q.detect d (X.val _ y) (by
      rw [val_nat,v,map_smul,show X.val _ x.val = 0 from x.property,smul_zero])
    refine ⟨m+n,⟨k.ratio s i ^ m • y, (X.val s).map_smul (k.ratio s i ^ m) y |>.trans e⟩,Subtype.ext ?_⟩
    change X.freeRes d.le (k.ratio s i ^ m • y) = k.r d.le (k.ratio s i) ^ (m+n) • (x.val : X.Free t)
    rw [LinearMap.map_smulₛₗ,v,map_pow, ← mul_smul,← pow_add]

end Mod
end Kit
end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Scaling
