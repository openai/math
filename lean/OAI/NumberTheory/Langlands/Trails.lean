module

public import OAI.NumberTheory.Langlands.Probe.Path
public import OAI.NumberTheory.Langlands.DG.Union
public import OAI.NumberTheory.Langlands.ProbeUpper

/-!
# Rational probe as tower of mesh restrictions
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.DG.Takes

variable {A B : Type} [Category.{0} A] [Preadditive A]
    [Category.{0} B] [Preadditive B]
    {F : B ⥤ A} [F.Additive] {X Y : A} {f g : X ⟶ Y}

lemma add (h : Takes F f) (k : Takes F g) (obj : Function.Injective F.obj) : Takes F (f + g) := by
  obtain ⟨x,y,u,rfl,rfl,e⟩ := h
  obtain ⟨x',y',v,a,b,e'⟩ := k
  obtain rfl := obj a
  obtain rfl := obj b
  exact ⟨_,_,u+v,rfl,rfl,by rw [F.map_add,eq_of_heq e,eq_of_heq e']⟩

omit [F.Additive] in
lemma smul [Linear ℚ A] [Linear ℚ B] [F.Linear ℚ] (h : Takes F f) (r : ℚ) : Takes F (r • f) := by
  obtain ⟨x,y,u,rfl,rfl,e⟩ := h
  exact ⟨_,_,r • u,rfl,rfl,by rw [F.map_smul,eq_of_heq e]⟩

end OAI.NumberTheory.Langlands.DG.Takes

namespace OAI.NumberTheory.Langlands.Probe

open DG Filter

variable {ι : Type} {d : ι → ℕ}

namespace Zoom
variable (u : Zoom ι) {x y : ι → ℤ}

lemma obj_inj : Function.Injective (u.ints.line d).obj := by
  intro a b e
  have k : u.ints.level a.level = u.ints.level b.level := congrArg Line.level e
  rw [ints_level,ints_level] at k
  exact congrArg (bundle d) (u.injective k)

lemma scale_strict (i : ι) : StrictMono (u.ints.scale i) :=
  fun _ _ h => mul_lt_mul_of_pos_left (Int.cast_lt.mpr h) (u.pos i)

lemma monom_inj {a b : Monom d x y} :
    u.ints.monom a = u.ints.monom b ↔ a = b := by
  refine ⟨fun e => ?_,congrArg _⟩
  ext i j
  exact (u.scale_strict i).injective (congrFun (congrFun (congrArg Monom.pow e) i) j)

lemma coeff (f : bundle d x ⟶ bundle d y) (m : Monom d x y) :
    Line.coeff (x := u.ints.level x) (y := u.ints.level y) ((u.ints.line d).map f) (u.ints.monom m) = Line.coeff f m := by
  classical
  induction f using Line.induction with
  | zero => erw [Functor.map_zero,map_zero,map_zero]; rfl
  | add _ _ ih ik =>
    rw [Functor.map_add]
    erw [map_add,map_add,Finsupp.add_apply,Finsupp.add_apply,ih,ik]
  | smul _ _ ih =>
    rw [Functor.map_smul]
    erw [map_smul,map_smul,Finsupp.smul_apply,Finsupp.smul_apply,ih]
  | edge n =>
    rw [Affine.line_edge,Line.coeff_edge,Line.coeff_edge,
      Finsupp.single_apply,Finsupp.single_apply]
    simp only [u.monom_inj]

lemma map_inj {f g : bundle d x ⟶ bundle d y} (e : (u.ints.line d).map f = (u.ints.line d).map g) :
    f = g :=
  Line.coeff.injective (Finsupp.ext fun m => by rw [← u.coeff, ← u.coeff g,e])

lemma takes (a : Monom d (u.ints.level x) (u.ints.level y))
    (h : ∀ i j, a.pow i j ∈ Set.range (u.ints.scale i)) :
    Takes (u.ints.line d) a.edge := by
  choose m hm using h

  let b : Monom d x y := {
    pow := m
    nonneg i j := (u.scale_strict i).le_iff_le.mp (by rw [Pi.zero_apply,Pi.zero_apply,map_zero,hm]; exact a.nonneg i j)
    degree i := (u.scale_strict i).injective (by
      simp only [map_sum,hm,a.degree,Affine.level_apply,map_sub,add_sub_add_right_eq_sub]) }
  have e : u.ints.monom b = a := Monom.ext (funext fun i => funext (hm i))
  exact ⟨_,_,b.edge,rfl,rfl,by rw [Affine.line_edge,e];rfl⟩

end Zoom

namespace March

variable [Finite ι] (p : March)

lemma level (x : ι → ℚ) : ∀ᶠ k in atTop, ∃ a, (p.zoom ι k).ints.level a = x := by
  simpa only [Zoom.ints_level] using p.index x

lemma scale (i : ι) (t : ℚ) :
    ∀ᶠ k in atTop, t ∈ Set.range ((p.zoom ι k).ints.scale i) := by
  filter_upwards [p.level (fun _ : ι => t),p.level (0 : ι → ℚ)] with k ht hz
  obtain ⟨a,ha⟩ := ht
  obtain ⟨b,hb⟩ := hz
  refine ⟨a i - b i, ?_⟩
  rw [map_sub, ← add_sub_add_right_eq_sub _ _ ((p.zoom ι k).ints.shift i)]
  change (p.zoom ι k).ints.level a i - (p.zoom ι k).ints.level b i = _
  erw [congrFun ha i,congrFun hb i,Pi.zero_apply,sub_zero]

lemma takes {x y : ι → ℚ} (f : bundle d x ⟶ bundle d y) :
    ∀ᶠ k in atTop, Takes ((p.zoom ι k).ints.line d) f := by
  induction f using Line.induction with
  | zero =>
    filter_upwards [p.level x,p.level y] with k hx hy
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨bundle d x,bundle d y,0,rfl,rfl,by rw [Functor.map_zero]; rfl⟩
  | add _ _ ih ik => exact (ih.and ik).mono fun _ h => h.1.add h.2 (Zoom.obj_inj _)

  | smul _ _ ih => exact ih.mono fun _ h => h.smul _
  | edge m =>
    filter_upwards [p.level x,p.level y,eventually_all.mpr
      (fun i => eventually_all.mpr (fun j => p.scale i (m.pow i j)))] with k hx hy h
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact Zoom.takes _ m h

variable (d)

lemma increasing_line :
    Increasing (fun k => (p.zoom ι k).ints.line d)
      (fun k => (p.step ι k).affine.line d) where
  comp k := by rw [← Affine.line_trans, (p.step _ k).trans_ints]
  obj _ := Zoom.obj_inj _
  faith _ _ _ := fun _ _ => Zoom.map_inj _
  takes f := p.takes f

lemma hits (z) (hz : (spec ℚ d).rel z) :
    ∀ᶠ k in atTop, ∃ y, (spec ℤ d).rel y ∧
      (cpx.map ((p.zoom ι k).ints.line d)).obj y = z := by
  obtain ⟨x,i,h,hh,rfl⟩ := hz
  filter_upwards [p.level x,p.scale i h] with k hx ht
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨t,rfl⟩ := ht
  have v : 0 ≤ t := ((p.zoom ι k).scale_strict i).le_iff_le.mp (by rw [map_zero]; exact hh)
  exact ⟨_,⟨x,i,t,v,rfl⟩,Affine.map_ks ..⟩

lemma valid (T : DGCat) : (p.rotor d T).Valid :=
  ((p.increasing_line d).sweepMarked (fun _ => Affine.admits _ _)
    (fun _ => Affine.admits _ _) (p.hits d)).valid T

end March

lemma marchAPI : MarchAPI where
  milnor p _ _ d T _ := (p.valid d T).milnor

end OAI.NumberTheory.Langlands.Probe

/-!
# Mesh gluing in slabs and patches
-/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.Probe

open DG

set_option backward.isDefEq.lazyProjDelta false

variable {ι G H : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]

private lemma sub_ext {d : ι → ℕ} {s : Set (ι → G)} {C : Type} [Category.{0} C]
    {F F' : C ⥤ SubLine d s} (e : F ⋙ SubLine.inc d s = F' ⋙ SubLine.inc d s) :
    F = F' := by
  have aux (K K' : C ⥤ Line G d) (h : K = K') (u : ∀ x, (K.obj x).level ∈ s)
      (v : ∀ x, (K'.obj x).level ∈ s) :
      FullDom.lift (p := fun x => Line.level x ∈ s) K u = FullDom.lift K' v := by subst K'; rfl
  exact aux _ _ e (fun x => (F.obj x).ok) (fun x => (F'.obj x).ok)

namespace Slab
open SubLine
variable (d : ι → ℕ) (u : Affine ι G H) {s : Set (ι → G)} {t : Set (ι → H)} (p : s ⊆ u.level ⁻¹' t)

include p in
lemma routed (l) : ((inc d s ⋙ u.line d).obj l).level ∈ t := by exact p l.ok

abbrev send : SubLine d s ⥤ SubLine d t :=
  FullDom.lift (inc d s ⋙ u.line d) (routed d u p)

lemma send_add : (send d u p).Additive := by unfold send; infer_instance

lemma fits_iff (x i) {h} (hh : 0 ≤ h) :
    Fits d (u.level ⁻¹' t) x i h ↔ Fits d t (u.level x) i (u.scale i h) := by
  change (∀ v, ((koszul d x i hh ⋙ u.line d).obj v).level ∈ t) ↔ _
  rw [Affine.line_cube]
  rfl

lemma send_cube (x i) {h} (hh : 0 ≤ h) (fit : Fits d s x i h)
    (fits : Fits d t (u.level x) i (u.scale i h)) :
    (cpx.map (send d u p)).obj (Cube.tot (cube d s x i hh fit)) =
      Cube.tot (cube d t _ i (u.nonneg i hh) fits) := by
  rw [Cube.map_tot]
  exact congrArg Cube.tot (sub_ext (u.line_cube d x i hh))

lemma send_admits : (spec d s).Admits (spec d t) (send d u p) := by
  apply KillSpec.admits_of_rel
  rintro _ ⟨x,i,h,hh,fit,rfl⟩
  exact ⟨_,_,_,_,_,send_cube _ _ _ _ _ _ _ ((fits_iff d u _ _ hh).mp fun v => p (fit v))⟩

lemma send_pull (T : DGCat) :
    ((send_admits d u p).map.pull T).comp (res d t T) =
      (res d s T).comp (u.res d T) := by
  unfold res inclusion Affine.res Affine.map
  rw [← Shape.Hom.comp_pull,← Shape.Hom.comp_pull,
    ← KillSpec.Admits.map_trans,← KillSpec.Admits.map_trans]

lemma send_restrict (T : DGCat) :
    (lin.restrict (send d u p) T).comp (restrict d t T) =
      (restrict d s T).comp (u.res d T) := by
  rw [← corners_res,← corners_res, Strict.comp_assoc,
    ← Strict.comp_assoc, ← send_pull d u p,
    ← Strict.comp_assoc]
  rw [show (corners d s T).comp ((send_admits d u p).map.pull T) = _ from
    (send_admits d u p).skeleton_pull T]

end Slab
attribute [local instance] Slab.send_add

namespace March
open SubLine Filter
variable (p : March) (d : ι → ℕ) (s : Set (ι → ℚ))

abbrev part (k) := (p.zoom ι k).ints.level ⁻¹' s

abbrev leg (k) : SubLine d (p.part s k) ⥤ SubLine d s :=
  Slab.send d (p.zoom ι k).ints .rfl

lemma adj (k) : p.part s k ⊆ (p.step ι k).affine.level ⁻¹' p.part s (k+1) := by
  intro x hx
  change (p.zoom ι (k+1)).ints.level ((p.step ι k).affine.level x) ∈ s
  rwa [← Affine.trans_level,(p.step ι k).trans_ints]

variable [Finite ι]

lemma incPart :
    Increasing (p.leg d s) (fun k => Slab.send d _ (p.adj s k)) where
  comp k := sub_ext (show inc d (p.part s k) ⋙ ((p.step ι k).affine.line d ⋙
     (p.zoom ι (k+1)).ints.line d) = inc d _ ⋙ (p.zoom ι k).ints.line d by
       rw [(p.increasing_line d).comp k])
  obj k := by
    rintro ⟨x,_⟩ ⟨y,_⟩ e
    obtain rfl := (p.increasing_line d).obj k (show _ = _ from congrArg FullDom.val e)
    rfl
  faith k _ _ := (p.increasing_line d).faith k _ _
  takes := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ f
    filter_upwards [(p.increasing_line d).takes (X := x) (Y := y) f] with k h
    obtain ⟨a,b,g,rfl,rfl,e⟩ := h
    exact ⟨⟨a,hx⟩,⟨b,hy⟩,g,rfl,rfl,e⟩

lemma hitsPart (z) (hz : (Slab.spec d s).rel z) :
    ∀ᶠ k in atTop, ∃ y, (Slab.spec d (p.part s k)).rel y ∧
      (cpx.map (p.leg d s k)).obj y = z := by
  obtain ⟨x,i,h,hh,fit,rfl⟩ := hz
  filter_upwards [p.level x,p.scale i h] with k hx ht
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨t,rfl⟩ := ht
  have v : 0 ≤ t := ((p.zoom ι k).scale_strict i).le_iff_le.mp (by rw [map_zero]; exact hh)

  exact ⟨_,⟨x,i,t,v,(Slab.fits_iff d (p.zoom ι k).ints x i v).mpr fit,rfl⟩,Slab.send_cube ..⟩

abbrev marked :=
  (p.incPart d s).sweepMarked (fun _ => Slab.send_admits _ _ _)
    (fun _ => Slab.send_admits _ _ _) (p.hitsPart d s)

omit [Finite ι] in
lemma ord (k) {x y} :
    (p.zoom ι k).ints.level x ≤ (p.zoom ι k).ints.level y ↔ x ≤ y := by
  rw [Zoom.ints_level,Zoom.ints_level,Zoom.index_le]

lemma upperParts (x : ι → ℚ) :
    ∃ p : March, ∀ k, ∃ a, Set.Ici a ⊆ p.part (Set.Ici x) k := by
  obtain ⟨m,h⟩ := eventually_atTop.mp (basic.level x)
  refine ⟨fromN m, fun k => ?_⟩
  obtain ⟨a,e⟩ := h (k+m) (by omega)
  exact ⟨a, fun _ hy => e ▸ (ord basic (k+m)).mpr hy⟩

lemma boxParts (x y : ι → ℚ) (lt : ∀ i, x i < y i) :
    ∃ p : March, ∀ k, ∃ a, box d a ⊆ p.part (Set.Icc x y) k ∧
      p.part (Set.Ici x) k ⊆ Set.Ici a := by
  have small (i) : ∀ᶠ k in atTop, d i / ((k:ℕ).factorial : ℚ) ≤ y i - x i := by
    obtain ⟨m,hm⟩ := exists_nat_gt ((d i : ℚ) / (y i - x i))
    filter_upwards [eventually_ge_atTop m] with k hk
    apply (div_le_iff₀ (by exact_mod_cast k.factorial_pos)).mpr
    rw [mul_comm]
    exact (div_le_iff₀ (sub_pos.mpr (lt i))).mp (hm.le.trans
      (Nat.cast_le.mpr (hk.trans (Nat.self_le_factorial k))))

  obtain ⟨m,h⟩ := eventually_atTop.mp ((basic.level x).and (eventually_all.mpr small))
  refine ⟨fromN m, fun k => ?_⟩
  obtain ⟨⟨a,rfl⟩,e⟩ := h (k+m) (by omega)
  refine ⟨a, fun z hz => ⟨(ord basic _).mpr (fun i => (hz i).1),?_⟩,
    fun _ => (ord basic _).mp⟩
  refine le_trans ((ord basic (k+m)).mpr
    (show z ≤ lid d a from fun i => (hz i).2)) ?_
  intro i
  have hi := e i
  rw [Zoom.ints_level] at hi ⊢
  change _ ≤ _ - (Zoom.factorial ι (k+m)).index _ _ at hi
  change (Zoom.factorial ι (k+m)).index _ _ ≤ _
  rw [Zoom.factorial_index] at hi ⊢
  simpa [lid,add_div] using le_sub_iff_add_le'.mp hi

universe u

variable [MoritaLaw] [VertexLaw.{u}] (T : DGCat.{u}) [Stable T]

theorem upper (h : IsUpperSet s) (ne : s.Nonempty) :
    (Slab.res d s T).HEquiv := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨p,hp⟩ := upperParts x
  refine (p.valid d T).equivalence ((p.marked d s).valid T)
    (fun _ => inferInstanceAs (Stable (Probe.cat ℤ d T))) _
    (fun k => Slab.res d (p.part s k) T)
    (fun k => (Slab.send_pull d (p.zoom _ k).ints (t := s) .rfl T).symm)
    (fun k => Slab.send_pull d _ (p.adj s k) T) (fun k => ?_)
  obtain ⟨a,ha⟩ := hp k
  exact Slab.upper_res d T (fun _ _ le hy => h ((p.ord k).mpr le) hy)
    ⟨a,h (ha (le_refl a)) hx⟩

variable {d s T}

omit [MoritaLaw] [VertexLaw] in
lemma via (h : ∀ k, ∀ X Y, BijHom (restrict d (p.part s k) T).h X Y)
    (X Y : (Probe.cat ℚ d T).Obj) : BijHom (restrict d s T).h X Y := by
  refine Strict.QPair.bij ((p.valid d T).compare ((p.incPart d s).sweep.valid T) _
    (fun k => restrict d (p.part s k) T)
    (fun k => (Slab.send_restrict d (p.zoom _ k).ints (t := s) .rfl T).symm)
    (fun k => (Strict.qpair_iff_l ..).mpr (fun _ _ => h k _ _)))

theorem patch (hs : Patch s) (X Y : (Probe.cat ℚ d T).Obj) :
    BijHom (restrict d s T).h X Y := by
  cases hs with
  | tail x sub =>
    obtain ⟨p,hp⟩ := upperParts x
    refine p.via (fun k => ?_) X Y
    obtain ⟨a,h⟩ := hp k
    exact Slab.tail_bij a (fun _ hy => sub (h hy))
  | base x y lt sub bot =>
    obtain ⟨p,hp⟩ := boxParts d x y lt
    refine p.via (fun k => ?_) X Y
    obtain ⟨a,h,g⟩ := hp k
    exact Slab.base_bij (a := a) (fun _ hy => sub (h hy)) (fun _ hy => g (bot hy))

theorem lan {t : Set (ι → ℚ)} {x y : ι → ℚ}
    (lt : ∀ i, x i < y i) (start : Set.Icc x y ⊆ s) (sub : s ⊆ t) (bot : t ⊆ Set.Ici x)
    (X : (Probe.cat ℚ d T).Obj) (Y : (SubLine.cat d t T).Obj) :
    BijHom (trim d sub T).h ((restrict d t T).obj X) Y := by
  obtain ⟨p,hp⟩ := boxParts d x y lt
  have q (k) : p.part s k ⊆ p.part t k := Set.preimage_mono sub
  refine Strict.QPair.bij (((p.incPart d t).sweep.valid T).compare
    ((p.incPart d s).sweep.valid T) _ (fun k => trim d (q k) T)
    (fun k => ?_) (fun k => ?_))
  · change (trim d (q k) T).comp (lin.restrict (p.leg d t k) T) =
      (lin.restrict (p.leg d s k) T).comp _
    unfold trim widenMap lin.restrict
    rw [← Shape.Hom.comp_pull, ← Shape.Hom.comp_pull, ← Strict.comp_bar, ← Strict.comp_bar]
    rfl
  · obtain ⟨a,h,g⟩ := hp k
    change (trim d (q k) T).QPair
      (((lin.restrict (Slab.send d (p.zoom _ k).ints (t := t) .rfl) T).comp (restrict d t T)).obj X) _
    erw [Slab.send_restrict,Strict.qpair_iff_r]
    exact fun _ _ => Slab.box_lan T (a := a) (fun _ hz => start (h hz)) (q k)
      (fun _ hz => g (bot hz)) (((p.zoom ι k).ints.res d T).obj X) _

end March

universe u

theorem patchAPI [MoritaLaw] [VertexLaw.{u}] : SubLine.PatchAPI.{u} where
  bijective p := fun X Y => March.patch p X Y
  lan lt start sub bot := fun X Y => March.lan lt start sub bot X Y

theorem regionAPI [MoritaLaw] [VertexLaw.{0}] : RegionAPI where
  equivalence R d T _ := (Slab.region d T R).mpr (March.upper d R.set T R.upper R.nonempty)

end OAI.NumberTheory.Langlands.Probe
