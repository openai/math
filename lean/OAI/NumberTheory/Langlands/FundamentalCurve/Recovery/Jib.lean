module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Universal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Ajar
public import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Bridge
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Torsor.TorsorCalc
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Away
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Glue

/-!
# Finite atlases on a row chart
-/

/-!
## Local frames of a torsor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery
open Sites CategoryTheory Ajar PrimeSpectrum Set
open scoped Classical

variable {k : Type} [CommRing k] {D : Display k} {X Y Z : D.Test}

abbrev germ (f : Y ⟶ X) := (coeff (baseMap f)).toRingHom

theorem germ_id (X : D.Test) (a) : germ (𝟙 X) a = a := by unfold germ; rw [baseMap_id]; rfl

theorem germ_comp (g : Z ⟶ Y) (f : Y ⟶ X) (a) :
    germ (g ≫ f) a = germ g (germ f a) := by unfold germ; rw [baseMap_comp]; rfl

abbrev Runs (f : Y ⟶ X) (a) := IsUnit (germ f a)

theorem runs_comp {f : Y ⟶ X} {a} (h : Runs f a) (g : Z ⟶ Y) :
    Runs (g ≫ f) a := by unfold Runs; rw [germ_comp]; exact h.map _

theorem runs_mem {f : Y ⟶ X} {a} (h : Runs f a) (x) : locMap f x ∈ door a :=
  inside_map h x

theorem runs_mul {f : Y ⟶ X} {a b} :
    Runs f (a*b) ↔ Runs f a ∧ Runs f b := by unfold Runs; rw [map_mul,IsUnit.mul_iff]

theorem runs_one (f : Y ⟶ X) : Runs f 1 := isUnit_one.map _


structure Hatch (X : D.Test) (a : X.base.unop) where
  Y : D.Test
  ar : Y ⟶ X
  run : Runs ar a
  mono : Mono ar
  lift {Z : D.Test} (g : Z ⟶ X) : Runs g a → ∃ h, h ≫ ar = g
  range : Set.range (locMap ar) = door a
  embed : Topology.IsOpenEmbedding (locMap ar)

attribute [instance] Hatch.mono

theorem hatch [IsSite D] (X : D.Test) (a) : Nonempty (Hatch X a) := by
  obtain ⟨y,f,c,e⟩ := IsSite.hasLift X _ (principal_toAway _ a).flat
  have mono : Mono (baseMap f) := by rw [e]; infer_instance
  have loc : (locMap f : _ → _) = comap (into a) := by unfold locMap; rw [e]; rfl
  refine ⟨⟨_,f,?_,⟨?_⟩,?_,?_,?_⟩⟩
  · unfold Runs germ; rw [e]; exact toAway_unit _ _
  · intro Z g h w
    exact c.ext ((cancel_mono (baseMap f)).mp (by rw [← baseMap_comp,← baseMap_comp,w])) w
  · intro Z g h
    obtain ⟨r,d⟩ := (principal_toAway _ a).exists_lift (baseMap g).unop h
    obtain ⟨s,m,_⟩ := c g r.op (by rw [e]; exact Quiver.Hom.unop_inj d.symm)
    exact ⟨s,m.1⟩
  · rw [loc]; exact door_range a
  · rw [loc]; exact localization_away_isOpenEmbedding _ a

namespace Hatch
variable {a : X.base.unop} (h : Hatch X a)
def hop (f : Z ⟶ X) (r : Runs f a) := (h.lift f r).choose

theorem hop_fac (f : Z ⟶ X) (r) : h.hop f r ≫ h.ar = f := (h.lift f r).choose_spec

theorem hop_comp (f : Y ⟶ X) (r) (g : Z ⟶ Y) :
    h.hop (g ≫ f) (runs_comp r g) = g ≫ h.hop f r := by
  rw [← cancel_mono h.ar,hop_fac,Category.assoc,hop_fac]

theorem hop_self : h.hop h.ar h.run = 𝟙 _ := by
  rw [← cancel_mono h.ar,hop_fac,Category.id_comp]

end Hatch

theorem pass [IsSite D] {a} {x} (ha : x ∈ door (R := X.base.unop) a) :
    ∃ Y, ∃ f : Y ⟶ X, Runs f a ∧ x ∈ range (locMap f) := by
  obtain ⟨h⟩ := hatch X a
  exact ⟨_,_,h.run,h.range.symm ▸ ha⟩

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {Q : Torsor D G}

/-- Local frame over one door on X. -/
structure Jib (Q : Torsor D G) (X : D.Test) where
  key : X.base.unop
  rd {Y : D.Test} (f : Y ⟶ X) : Runs f key → Q.obj Y
  nat {Y Z : D.Test} (f : Y ⟶ X) (h) (g : Z ⟶ Y) :
    Q.res g (rd f h) = rd (g ≫ f) (runs_comp h g)

namespace Jib

def ofHatch {a} (h : Hatch X a) (v : Q.obj h.Y) : Jib Q X where
  key := a
  rd f r := Q.res (h.hop f r) v
  nat f r g := by rw [h.hop_comp,Q.res_comp]

def whole (v : Q.obj X) : Jib Q X where
  key := 1
  rd f _ := Q.res f v
  nat _ _ _ := (Q.res_comp ..).symm

theorem ext {i j : Jib Q X} (e : i.key = j.key)
    (h : ∀ {Y} (f : Y ⟶ X) (r s), i.rd f r = j.rd f s) : i = j := by
  obtain ⟨a,v,_⟩ := i
  obtain ⟨b,w,_⟩ := j
  change a = b at e
  subst b
  obtain rfl : @v = @w := by funext Y f r; exact h ..
  rfl

variable (i j l : Jib Q X)

theorem rd_congr {f g : Y ⟶ X} (e : f = g) {r s} : i.rd f r = i.rd g s :=
  by subst g; rfl

abbrev dom : Set X.base.space := door i.key

def pull (f : Y ⟶ X) : Jib Q Y where
  key := germ f i.key
  rd g h := i.rd (g ≫ f) (by unfold Runs; rw [germ_comp]; exact h)
  nat g _ w := (i.nat ..).trans (i.rd_congr (Category.assoc w g f).symm)

theorem pull_id : i.pull (𝟙 X) = i :=
  ext (germ_id ..) (fun f _ _ => i.rd_congr (Category.comp_id f))

theorem pull_comp (g : Z ⟶ Y) (f : Y ⟶ X) : i.pull (g ≫ f) = (i.pull f).pull g :=
  ext (germ_comp ..) (fun w _ _ => i.rd_congr (Category.assoc w g f).symm)

theorem dom_pull (f : Y ⟶ X) : (i.pull f).dom = locMap f ⁻¹' i.dom := rfl

theorem cover₂ [IsSite D] {x} (a : x ∈ i.dom) (b : x ∈ j.dom) :
    ∃ Y, ∃ f : Y ⟶ X, Runs f i.key ∧ Runs f j.key ∧ x ∈ range (locMap f) := by
  obtain ⟨Y,f,h,m⟩ := pass (show x ∈ door (i.key*j.key) by rw [door_mul]; exact ⟨a,b⟩)
  exact ⟨Y,f,(runs_mul.mp h).1,(runs_mul.mp h).2,m⟩

variable [IsSite D]

theorem ratio_ex :
    ∃ r : X.base.space → G, ContinuousOn r (i.dom ∩ j.dom) ∧
      ∀ {Y} (f : Y ⟶ X) (a b y),
        r (locMap f y) = Q.coord (i.rd f a) (j.rd f b) y := by
  obtain ⟨h⟩ := hatch X (i.key*j.key)
  obtain ⟨a,b⟩ := runs_mul.mp h.run
  let k := Q.coord (i.rd h.ar a) (j.rd h.ar b)
  let r := Function.extend (locMap h.ar) k (fun _ => 1)
  have e y : r (locMap h.ar y) = k y := h.embed.injective.extend_apply ..
  refine ⟨r,?_,?_⟩
  · unfold dom; rw [← door_mul, ← h.range]
    exact continuous_on h.embed (k.continuous.congr (fun _ => (e _).symm))
  · intro Y f a' b' y
    obtain ⟨g,rfl⟩ := h.lift f (runs_mul.mpr ⟨a',b'⟩)
    rw [← i.nat _ a, ← j.nat _ b,locMap_comp,Q.coord_res]
    exact e _

def ratio : X.base.space → G := (i.ratio_ex j).choose

theorem cont : ContinuousOn (i.ratio j) (i.dom ∩ j.dom) := (i.ratio_ex j).choose_spec.1

theorem spec (f : Y ⟶ X) (a b y) :
    i.ratio j (locMap f y) = Q.coord (i.rd f a) (j.rd f b) y :=
  (i.ratio_ex j).choose_spec.2 ..

theorem triangle {x} (a : x ∈ i.dom) (b : x ∈ j.dom) (c : x ∈ l.dom) :
    i.ratio j x * j.ratio l x = i.ratio l x := by
  obtain ⟨Y,f,r,y,rfl⟩ := pass (show x ∈ door (i.key*j.key*l.key) by
    rw [door_mul,door_mul]; exact ⟨⟨a,b⟩,c⟩)
  rw [runs_mul,runs_mul] at r
  rw [i.spec j f r.1.1 r.1.2, j.spec l f r.1.2 r.2,i.spec l f r.1.1 r.2]
  exact DFunLike.congr_fun (Q.coord_mul ..) y

theorem self {x} (a : x ∈ i.dom) : i.ratio i x = 1 :=
  mul_right_cancel ((i.triangle _ _ a a a).trans (one_mul _).symm)

theorem shift (f : Y ⟶ X) {y} (a : y ∈ (i.pull f).dom) (b : y ∈ (j.pull f).dom) :
    (i.pull f).ratio (j.pull f) y = i.ratio j (locMap f y) := by
  obtain ⟨Z,g,h,r,z,rfl⟩ := cover₂ _ _ a b
  rw [spec _ _ g h r,← ContinuousMap.comp_apply (locMap f), ← locMap_comp]
  exact (i.spec j (g ≫ f) _ _ _).symm

theorem ext_ratio (e : i.key = j.key)
    (h : ∀ x, x ∈ i.dom → x ∈ j.dom → i.ratio j x = 1) : i = j := by
  refine ext e (fun f r s => ?_)
  have : Q.coord (i.rd f r) (j.rd f s) = 1 := by
    ext y; rw [← spec]
    exact h _ (runs_mem r _) (runs_mem s _)
  rw [← Q.act_one (i.rd ..), ← this, Q.act_coord]

theorem pull_inj [T2Space G] (f : Y ⟶ X) (h : Function.Injective (germ f)) :
    Function.Injective (fun i : Jib Q X => i.pull f) := by
  intro i j e
  have d : DenseRange (locMap f) := denseRange_spec _ h
  refine ext_ratio i j (h (congrArg key e)) (fun x a b => ?_)
  refine dense_eq d ((openDoor _).inter (openDoor _)) (i.cont j) continuousOn_const
    (fun y m => ?_) (x := x) ⟨a,b⟩
  change i.pull f = j.pull f at e
  rw [← i.shift j f m.1 m.2,e]
  exact self _ m.2

end Jib

variable {I : Type} [Fintype I]

theorem door_cover {R : Type} [CommRing R] {a : I → R} (h : ∑ i, a i = 1)
    (x : PrimeSpectrum R) : ∃ i, x ∈ door (a i) := by
  by_contra! hn
  exact (inferInstance : x.asIdeal.IsPrime).ne_top ((Ideal.eq_top_iff_one _).mpr
    (h ▸ x.asIdeal.sum_mem (fun i _ => not_not.mp (hn i))))

/-- A finite palette of local frames. -/
structure Rack (Q : Torsor D G) (X : D.Test) (I : Type) [Fintype I] where
  atIdx : I → Jib Q X
  total : ∑ i, (atIdx i).key = 1

instance : CoeFun (Rack Q X I) (fun _ => I → Jib Q X) := ⟨Rack.atIdx⟩

namespace Rack
variable (R : Rack Q X I)

theorem hit (x) : ∃ i, x ∈ (R i).dom := door_cover R.total x

def pull (f : Y ⟶ X) : Rack Q Y I :=
  ⟨fun i => (R i).pull f, by
    change ∑ i, germ f (R i).key = 1
    rw [← map_sum,R.total,map_one]⟩

theorem pull_at (f : Y ⟶ X) (i) : R.pull f i = (R i).pull f := rfl

@[ext]
theorem ext {R S : Rack Q X I} (h : ∀ i, R i = S i) : R = S := by
  cases R; cases S; congr; exact funext h

theorem pull_id : R.pull (𝟙 X) = R := ext (fun i => (R i).pull_id)

theorem pull_comp (g : Z ⟶ Y) (f : Y ⟶ X) :
    R.pull (g ≫ f) = (R.pull f).pull g := ext (fun i => (R i).pull_comp ..)

variable [IsSite D]

theorem compare (i j : Jib Q X) (e : i.key = j.key)
    (h : ∀ k x, x ∈ i.dom → x ∈ j.dom → x ∈ (R k).dom →
      i.ratio (R k) x = j.ratio (R k) x) : i = j := by
  refine i.ext_ratio j e (fun x a b => ?_)
  obtain ⟨k,m⟩ := R.hit x
  exact mul_right_cancel ((i.triangle _ _ a b m).trans
    ((h k x a b m).trans (one_mul _).symm))

theorem locally : Locally X (fun _ f => ∃ i, Runs f (R i).key) := by
  have t : AffBasic (fun i => (toAway _ (R i).key).op) :=
    .inl ⟨_,(Ideal.eq_top_iff_one _).mpr (by
      rw [← R.total]; exact Submodule.sum_mem _ (fun _ _ => Ideal.subset_span (mem_range_self _))),
      fun _ => principal_toAway ..⟩
  exact (BasicCover.lift X t).covering.locally (fun i _ g =>
    ⟨i,runs_comp (by unfold Runs germ; erw [BasicCover.base_lift]; exact toAway_unit ..) g⟩)

theorem glue_whole (s : I → X.base.space → G)
    (c : ∀ i, ContinuousOn (s i) (R i).dom)
    (t : ∀ i j x, x ∈ (R i).dom → x ∈ (R j).dom → (R i).ratio (R j) x * s j x = s i x) :
    ∃ v : Q.obj X, ∀ i {Y} (f : Y ⟶ X) (h y),
      Q.coord ((R i).rd f h) (Q.res f v) y = s i (locMap f y) := by
  let P {Y} (f : Y ⟶ X) (v : Q.obj Y) :=
    ∃ i h, ∀ y, Q.coord ((R i).rd f h) v y = s i (locMap f y)
  have mk {Y} (f : Y ⟶ X) (i) (h) :
      ∃ v, ∀ y, Q.coord ((R i).rd f h) v y = s i (locMap f y) :=
    ⟨Q.act ((R i).rd f h) ⟨_,(c i).comp_continuous (locMap f).continuous (runs_mem h)⟩,
      fun _ => by rw [Q.coord_act]; rfl⟩
  have has : Locally X (fun _ f => ∃ v, P f v) :=
    R.locally.mono (fun _ f ⟨i,h⟩ => (mk f i h).imp fun _ hv => ⟨i,h,hv⟩)
  obtain ⟨v,hv,_⟩ := existsUnique_glue Q.isSheaf @P has (by
    rintro _ f _ ⟨i,h,e⟩ _ g
    refine ⟨i,runs_comp h g, fun y => ?_⟩
    rw [← (R i).nat f h,locMap_comp]
    exact (DFunLike.congr_fun (Q.coord_res g _ _) y).trans (e _)) (by
    rintro _ f a b ⟨i,h,e⟩ ⟨j,k,d⟩
    let w := (R i).rd f h
    have : Q.coord w a = Q.coord w b := by
      rw [← Q.coord_mul w ((R j).rd f k) b]
      ext y
      rw [e,ContinuousMap.mul_apply,d, ← (R i).spec]
      exact (t i j _ (runs_mem h _) (runs_mem k _)).symm
    exact (Q.act_coord w a).symm.trans (by rw [this,Q.act_coord]))
  refine ⟨v, ?_⟩
  intro i Y f h y
  obtain ⟨u,r⟩ := mk f i h
  have e : Q.res f v = u := hv f u ⟨i,h,r⟩
  rw [e,r]

theorem glue (a : X.base.unop) (s : I → X.base.space → G)
    (c : ∀ i, ContinuousOn (s i) ((R i).dom ∩ door a))
    (t : ∀ i j x, x ∈ door a → x ∈ (R i).dom → x ∈ (R j).dom →
      (R i).ratio (R j) x * s j x = s i x) : ∃ j : Jib Q X, j.key = a := by
  obtain ⟨h⟩ := hatch X a
  obtain ⟨v,_⟩ := (R.pull h.ar).glue_whole (fun i => s i ∘ locMap h.ar)
    (fun i => (c i).comp (locMap _).continuous.continuousOn
      (fun _ m => ⟨m,runs_mem h.run _⟩)) (fun i j x m n => by
        rw [pull_at,pull_at,(R i).shift _ _ m n]
        exact t i j _ (runs_mem h.run _) m n)
  exact ⟨.ofHatch h v,rfl⟩

end Rack
end OAI.NumberTheory.Langlands.FundamentalCurve.Recovery

end
end

/-!
## Using an atlas of local frames on the bridge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery
open Sites CategoryTheory Ajar PrimeSpectrum Set
open scoped Classical

variable {k : Type} [CommRing k] {D : Display k} {X Y Z : D.Test}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {Q : Torsor D G}
variable {I : Type} [Fintype I]

private def route (T : TransLaw D G) (v : Q.obj X) (f : Y ⟶ X) : Q.obj Y :=
  Q.act (Q.res f v) (T.trans f)⁻¹

private theorem route_comp (T : TransLaw D G) (v : Q.obj X) (f : Y ⟶ X) (g : Z ⟶ Y) :
    route T v (g ≫ f) = route T (route T v f) g := by
  unfold route
  rw [Q.res_act,Q.res_comp,← Q.act_mul]
  congr 1
  ext
  simp

private theorem route_eq (T : TransLaw D G) (v : Q.obj X) (f : Y ⟶ X) (u) :
    route T v f = u ↔ Q.res f v = Q.act u (T.trans f) :=
  ⟨fun h => by rw [← h,route,← Q.act_mul,inv_mul_cancel,Q.act_one],
   fun h => by rw [route,h,← Q.act_mul,mul_inv_cancel,Q.act_one]⟩


variable {α : Type} {row : α → (X ⟶ X)}

theorem present (h : RowChart row) (T : TransLaw D G) (v : Q.obj X)
    (nat : ∀ a, Q.res (row a) v = Q.act v (T.trans (row a))) :
    Nonempty (Q.Frame T) := by
  have eq {Y} (f g : Y ⟶ X) : route T v f = route T v g := by
    induction h.connected f g with
    | rel _ _ e =>
      obtain ⟨a,rfl⟩ := e
      rw [route_comp,(route_eq ..).mpr (nat a)]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  let pay Y := (h.reaches Y).some
  exact ⟨⟨fun Y => route T v (pay Y), fun f => (route_eq ..).mp (by rw [← route_comp]; exact eq ..)⟩⟩

namespace Rack

variable [IsSite D]

theorem present_from (R : Rack Q X I) (h : RowChart row) (T : TransLaw D G)
    (s : I → X.base.space → G)
    (c : ∀ i, ContinuousOn (s i) (R i).dom)
    (t : ∀ i j x, x ∈ (R i).dom → x ∈ (R j).dom → (R i).ratio (R j) x * s j x = s i x)
    (t' : ∀ a i j x, x ∈ (R i).dom → locMap (row a) x ∈ (R j).dom →
      (R i).ratio ((R j).pull (row a)) x * s j (locMap (row a) x) = s i x * T.trans (row a) x) :
    Nonempty (Q.Frame T) := by
  obtain ⟨v,b⟩ := R.glue_whole s c t
  refine present h T v (fun a => ((Q.act_eq_iff ..).mpr ?_).symm)
  ext x
  obtain ⟨i,m⟩ := R.hit x
  obtain ⟨j,n⟩ := R.hit (locMap (row a) x)
  obtain ⟨Z,g,k,l,y,rfl⟩ := Jib.cover₂ (R i) ((R j).pull (row a)) m n
  let u := (R i).rd g k
  let w := ((R j).pull (row a)).rd g l
  have m₁ : Q.coord w (Q.res g (Q.res (row a) v)) y = s j (locMap (g ≫ row a) y) := by
    rw [← Q.res_comp]; exact b j (g ≫ row a) _ y
  apply mul_left_cancel (a := s i (locMap g y))
  rw [← t' a i j _ m n, Jib.spec _ _ g k l,← b i g k]
  rw [locMap_comp,ContinuousMap.comp_apply] at m₁
  rw [← m₁,← ContinuousMap.mul_apply,Q.coord_mul]
  exact (DFunLike.congr_fun (Q.coord_mul u (Q.res g v) _) y).symm.trans
    (by rw [Q.coord_res]; rfl)

theorem exists_of_prine (Q : Torsor D G) (h : Prine X) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (Rack Q X I) := by
  obtain ⟨I,n,d,top,t⟩ := h (fun _ _ f => Nonempty.map (Q.res f)) (Q.inhabit X)
  obtain ⟨w,sum⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (show 1 ∈ Ideal.span (range d) from top ▸ Submodule.mem_top)
  let h i := (hatch X (w i * d i)).some
  have val i : Nonempty (Q.obj (h i).Y) := t i (h i).ar (runs_mul.mp (h i).run).2
  exact ⟨I,n,⟨fun i => .ofHatch (h i) (val i).some, sum⟩⟩

end Rack

def LeanIndex (Q : Torsor D G) (X : D.Test) (I : Type) [Fintype I] : Prop :=
  ∀ {J : Type} [Fintype J], Rack Q X J → Fintype.card I ≤ Fintype.card J

theorem lean_index [IsSite D] (Q : Torsor D G) (h : Prine X) :
    ∃ (I : Type) (_ : Fintype I), LeanIndex Q X I ∧ Nonempty (Rack Q X I) := by
  have ha : ∃ n, ∃ (I : Type) (_ : Fintype I), Fintype.card I = n ∧ Nonempty (Rack Q X I) :=
    let ⟨I,i,r⟩ := Rack.exists_of_prine Q h
    ⟨_,I,i,rfl,r⟩
  obtain ⟨I,i,e,r⟩ := Nat.find_spec ha
  exact ⟨_,i,fun {J} _ s => e.trans_le (Nat.find_min' ha ⟨J,_,rfl,⟨s⟩⟩),r⟩

theorem LeanIndex.used (h : LeanIndex Q X I) (R : Rack Q X I) (i) :
    (R i).key ≠ 0 := by
  intro e
  have t := R.total
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,e,zero_add] at t
  let S : Rack Q X {j // j ≠ i} := ⟨fun j => R j.val,t⟩
  exact (h S).not_gt (Fintype.card_subtype_lt (not_not.mpr rfl))

end OAI.NumberTheory.Langlands.FundamentalCurve.Recovery

end
end
