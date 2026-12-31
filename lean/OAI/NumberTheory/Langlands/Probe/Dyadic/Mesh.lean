module

public import OAI.NumberTheory.Langlands.Probe.Path
import OAI.NumberTheory.Langlands.Trails

/-!
# Literal dyadic probes

P5 recognition tool. This file:
* dyadic widths and grids; also inclusion into rational probe
* the dyadic tower. Same proof as `Trails`.
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe.Dyadic
set_option backward.isDefEq.lazyProjDelta false


open Filter _root_.CategoryTheory DG

def widths : AddSubgroup ℚ where
  carrier := {q | ∀ᶠ n : ℕ in atTop, ∃ j : ℤ, q = j / 2^n}
  zero_mem' := Eventually.of_forall fun _ => ⟨0,by simp⟩
  neg_mem' {x} h := (show ∀ᶠ n : ℕ in atTop, ∃ j : ℤ, x = j / 2^n from h).mono
    (by rintro _ ⟨j,rfl⟩; exact ⟨-j,by rw [Int.cast_neg,neg_div]⟩)
  add_mem' {x y} hx hy := by
    change ∀ᶠ n : ℕ in atTop, ∃ j : ℤ, x = j / 2^n at hx
    change ∀ᶠ n : ℕ in atTop, ∃ j : ℤ, y = j / 2^n at hy
    change ∀ᶠ n : ℕ in atTop, ∃ j : ℤ, x+y = j / 2^n
    filter_upwards [hx,hy] with _ hj hk
    obtain ⟨j,rfl⟩ := hj
    obtain ⟨k,rfl⟩ := hk
    exact ⟨j+k,by rw [← add_div,← Int.cast_add]⟩

/-- Dyadic widths. -/
abbrev 𝔻 : Type := widths

lemma mem_widths {q : ℚ} : q ∈ widths ↔ ∃ (n : ℕ) (j : ℤ), q = j / 2^n := by
  refine ⟨fun h => Eventually.exists h, ?_⟩
  rintro ⟨n,j,rfl⟩
  change ∀ᶠ m : ℕ in atTop, ∃ k : ℤ, (j:ℚ) / 2^n = k / 2^m
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨j * 2^p, ?_⟩
  push_cast
  rw [pow_add]
  field_simp

def unitStep (n : ℕ) : ℤ →+ 𝔻 where
  toFun j := ⟨j / 2^n, mem_widths.mpr ⟨_,_,rfl⟩⟩
  map_zero' := Subtype.ext (by simp)
  map_add' j k := Subtype.ext (by simp [add_div])

lemma unitStep_val (n j) : (unitStep n j).val = j / 2^n := rfl
lemma unitStep_strict (n) : StrictMono (unitStep n) := by
  intro j k h
  change ((j:ℚ) / _) < _
  exact div_lt_div_of_pos_right (Int.cast_lt.mpr h) (by positivity)

lemma unitStep_cofinal (x : 𝔻) : ∀ᶠ n in atTop, x ∈ Set.range (unitStep n) :=
  (show ∀ᶠ n : ℕ in atTop, ∃ j : ℤ, x.val = j / 2^n from x.property).mono
    (by rintro _ ⟨j,h⟩; exact ⟨j,Subtype.ext h.symm⟩)


variable (ι : Type)

def inc : Affine ι 𝔻 ℚ where
  scale _ := widths.subtype
  shift := 0
  nonneg _ _ h := h

def zoom (n : ℕ) : Zoom ι where
  step _ := (2^n)⁻¹
  origin := 0
  pos _ := by positivity

def grid (n : ℕ) : Affine ι ℤ 𝔻 where
  scale _ := unitStep n
  shift := 0
  nonneg _ _ h := by rw [← map_zero (unitStep n)]; exact (unitStep_strict _).monotone h

lemma sub {m n : ℕ} (le : m ≤ n) :
    (zoom ι m).Sub (zoom ι n) := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le le
  apply Zoom.sub_of_coordinates (fun _ => 2^p) 0
  · intro i
    simp only [zoom,pow_add]
    push_cast
    field_simp
  · simp [zoom]

lemma zoom_zero : zoom ι 0 = Zoom.refl ι := by ext <;> simp [zoom,Zoom.refl]

variable {ι}

lemma inc_apply (x : ι → 𝔻) (i) : (inc ι).level x i = (x i).val := add_zero _

lemma inc_injective : Function.Injective (inc ι).level :=
  fun _ _ e => funext fun i => Subtype.ext (by rw [← inc_apply,← inc_apply,e])

lemma grid_apply (n) (x : ι → ℤ) (i) :
    (grid ι n).level x i = unitStep n (x i) := add_zero _

lemma grid_level (n) (x : ι → ℤ) :
    (inc ι).level ((grid ι n).level x) = (zoom ι n).index x := by
  funext i
  rw [inc_apply, grid_apply, unitStep_val,Zoom.index_apply]
  simp [zoom,div_eq_inv_mul]

lemma grid_cofinal [Finite ι] (x : ι → 𝔻) :
    ∀ᶠ n in atTop, ∃ a, (grid ι n).level a = x := by
  filter_upwards [eventually_all.mpr (fun i => unitStep_cofinal (x i))] with n hn
  choose a ha using hn
  exact ⟨a,funext fun i => (grid_apply ..).trans (ha i)⟩

lemma grid_inc (n) : (grid ι n).trans (inc ι) = (zoom ι n).ints :=
  Affine.ext_level (by intro; rw [Affine.trans_level, grid_level, Zoom.ints_level])

lemma sub_grid {m n} (le : m ≤ n) :
    (sub ι le).affine.trans (grid ι n) = grid ι m :=
  Affine.ext_level (fun _ => inc_injective (by
    rw [Affine.trans_level,grid_level,grid_level,(sub ι le).index]))

lemma zoom_param (z : ι → ℂ) (n i) :
    (zoom ι n).param z i = 2^n * z i := by
  simp [Zoom.param_apply,zoom,mul_comm]

lemma height {z : ι → ℂ} (hz : z ∈ upper) (i) :
    Tendsto (fun n => ((zoom ι n).param z i).im) atTop atTop := by
  simp_rw [Zoom.param_im]
  simp only [zoom,Rat.cast_inv,Rat.cast_pow,Rat.cast_ofNat,div_inv_eq_mul]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_mul_atTop (hz i)


variable (d : ι → ℕ)

abbrev mesh (n : ℕ) (T : DGCat) : Strict (cat 𝔻 d T) (cat ℤ d T) :=
  (grid ι n).res d T

lemma mesh_inc (n) (T : DGCat) :
    (mesh d n T).comp ((inc ι).res d T) = (zoom ι n).mesh d T := by
  rw [mesh,← Affine.res_trans,grid_inc]

lemma sub_mesh {m n} (le : m ≤ n) (T : DGCat) :
    ((sub ι le).res d T).comp (mesh d n T) = mesh d m T := by
  rw [mesh,Zoom.Sub.res,← Affine.res_trans,sub_grid le]

variable (p : March)

abbrev step (ι : Type) (p : March) (k : ℕ) := sub ι (p.increasing k.le_succ)

abbrev rotor (T : DGCat) : Rotor (cat 𝔻 d T) where
  cat _ := cat ℤ d T
  d k := (step ι p k).res d T
  r k := mesh d (p.n k) T
  comp k := sub_mesh d (p.increasing k.le_succ) T

abbrev tower (T : DGCat.{0}) [Stable T] : Tower (cat 𝔻 d T).triCat :=
  { (rotor d p T).tower with
    D := fun _ => (cat ℤ d T).triCat
    f := fun k => ((step ι p k).res d T).h
    r := fun k => (mesh d (p.n k) T).h }


variable {d}

private lemma obj_inj (n) : Function.Injective ((grid ι n).line d).obj := by
  intro x y e
  apply (zoom ι n).obj_inj
  rw [← grid_inc,Affine.line_trans,Functor.comp_obj,Functor.comp_obj,e]

private lemma map_inj (n) (x y : Line ℤ d) :
    Function.Injective (((grid ι n).line d).map (X := x) (Y := y)) := by
  intro f g e
  apply (zoom ι n).map_inj
  erw [← grid_inc,Affine.line_trans,Functor.comp_map,Functor.comp_map]
  exact congrArg ((inc ι).line d).map e

private lemma edge {x y : ι → ℤ} {n}
    (a : Monom d ((grid ι n).level x) ((grid ι n).level y))
    (h : ∀ i j, a.pow i j ∈ Set.range (unitStep n)) :
    Takes ((grid ι n).line d) a.edge := by
  choose m hm using h
  let b : Monom d x y := {
    pow := m
    nonneg i j := (unitStep_strict n).le_iff_le.mp (by
      rw [Pi.zero_apply,Pi.zero_apply,map_zero,hm]; exact a.nonneg i j)
    degree i := (unitStep_strict n).injective (by
      simp only [map_sum,hm,a.degree,grid_apply,map_sub]) }
  have e : (grid ι n).monom b = a := Monom.ext (funext fun i => funext (hm i))
  exact ⟨_,_,b.edge,rfl,rfl,by rw [Affine.line_edge,e];rfl⟩

variable [Finite ι]

private lemma takes {x y : ι → 𝔻} (f : bundle d x ⟶ bundle d y) :
    ∀ᶠ n in atTop, Takes ((grid ι n).line d) f := by
  induction f using Line.induction with
  | zero =>
    filter_upwards [grid_cofinal x,grid_cofinal y] with n hx hy
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨bundle d x,bundle d y,0,rfl,rfl,by rw [Functor.map_zero]; rfl⟩
  | add _ _ ih ik => exact (ih.and ik).mono fun _ h => h.1.add h.2 (obj_inj _)
  | smul _ _ ih => exact ih.mono fun _ h => h.smul _
  | edge m =>
    filter_upwards [grid_cofinal x,grid_cofinal y,eventually_all.mpr
      (fun i => eventually_all.mpr (fun j => unitStep_cofinal (m.pow i j)))] with n hx hy h
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact edge m h

variable (d)

private lemma increasing :
    Increasing (fun k => (grid ι (p.n k)).line d)
      (fun k => (step ι p k).affine.line d) where
  comp k := by rw [← Affine.line_trans,sub_grid (p.increasing k.le_succ)]
  obj _ := obj_inj _
  faith _ := map_inj _
  takes f := p.tendsto.eventually (takes f)

private lemma hits (z) (hz : (spec 𝔻 d).rel z) :
    ∀ᶠ n in atTop, ∃ y, (spec ℤ d).rel y ∧
      (cpx.map ((grid ι n).line d)).obj y = z := by
  obtain ⟨x,i,h,hh,rfl⟩ := hz
  filter_upwards [grid_cofinal x,unitStep_cofinal h] with n hx ht
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨t,rfl⟩ := ht
  have v : 0 ≤ t := (unitStep_strict n).le_iff_le.mp (by rw [map_zero]; exact hh)
  exact ⟨_,⟨x,i,t,v,rfl⟩,Affine.map_ks ..⟩

private abbrev sweep :=
  (increasing d p).sweepMarked (fun _ => Affine.admits _ _)
    (fun _ => Affine.admits _ _) (fun z hz => p.tendsto.eventually (hits d z hz))

lemma valid (T : DGCat) : (rotor d p T).Valid :=
  (sweep d p).valid T

lemma milnor (T : DGCat.{0}) [Stable T] : (tower d p T).Milnor :=
  (valid d p T).milnor


abbrev leg (i) := (grid ι i).map d

def doubling (ι : Type) : Affine ι ℤ ℤ where
  scale _ := {
    toFun := (2 * ·)
    map_zero' := mul_zero _
    map_add' := mul_add _ }
  shift := 0
  nonneg _ _ h := mul_nonneg (by norm_num : (0:ℤ) ≤ 2) h

/-- The dyadic probe shape presentation is the filtered union
of integer ones under squaring. Also the strict limit property
of diagrams in small targets (rotor at `March.basic` = full dyadic
sequence): Rotor.Valid plus joint injectivity on objects. -/
structure Squaring : Prop where
  comp (i) : (leg d (i+1)).comp ((doubling ι).map d) = leg d i
  step (i) : (sub ι (Nat.le_succ i)).affine = doubling ι
  mono (i) : (leg d i).Mono
  hit {x y} (a : (shape 𝔻 d).edge x y) :
    ∃ i x' y', ∃ b : (shape ℤ d).edge x' y',
      (leg d i).obj x' = x ∧ (leg d i).obj y' = y ∧ (leg d i).map b ≍ a
  marks {x y} (a : (shape 𝔻 d).edge x y) :
    (shape 𝔻 d).marked a → ∃ i x' y', ∃ b : (shape ℤ d).edge x' y',
      (leg d i).obj x' = x ∧ (leg d i).obj y' = y ∧ (leg d i).map b ≍ a ∧
        (shape ℤ d).marked b
  limitValid (T : DGCat.{0}) : (rotor d .basic T).Valid
  joint {T : DGCat.{0}} (X Y : (cat 𝔻 d T).Obj) :
    (∀ i, (mesh d i T).obj X = (mesh d i T).obj Y) → X = Y

theorem squaring : Squaring d := by
  let S := sweep d .basic
  have e (i) : (sub ι (Nat.le_succ i)).affine = doubling ι := by
    apply Affine.ext_level
    intro x
    apply (zoom ι (i+1)).injective
    rw [(sub ι (Nat.le_succ i)).index]
    funext j
    have a : (doubling ι).level x j = 2 * x j := add_zero _
    rw [Zoom.index_apply,Zoom.index_apply,a]
    simp [zoom,pow_succ]
    field_simp
  exact {
    step := e
    comp i := by rw [← e i]; exact S.comp i
    mono := S.mono
    hit := S.hit
    marks := S.marks
    limitValid := S.valid
    joint {T} X Y h := by
      have g (i) : ((S.leg i).pull T).obj X = ((S.leg i).pull T).obj Y := h i
      apply Diag.ext
      · funext x
        obtain ⟨i,x,_,_,rfl,_⟩ := S.hit (x := x) (y := x) 0
        exact congrArg (fun f => f.ob x) (g i)
      · intro x y a
        obtain ⟨i,_,_,c,rfl,rfl,l⟩ := S.hit a
        cases l
        have r {f g : Diag (S.part i) T} (e : f = g) : f.on c ≍ g.on c := by cases e; rfl
        exact (heq_of_eq ((S.leg i).pull_on X c)).symm.trans
          ((r (g i)).trans (heq_of_eq ((S.leg i).pull_on Y c))) }

end OAI.NumberTheory.Langlands.Probe.Dyadic
