import OAI.Topology.AffinePlot

/-!
Points, intervals, simplices and their products form a category of prisms with piecewise affine
maps.
-/

/-! Small category of products of simplices and segments with piecewise affine maps, for
indexing diagrams. -/

namespace OAI.Topology

noncomputable section

namespace AffinePlot
open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
variable {s : Set E} {t : Set F}
variable {X Y : Type} (P : AffinePlot X) (Q : AffinePlot Y)

def IsPlot (f : s → X) := ∃ g : E → X, P.Piecewise g s ∧ ∀ x : s, g x = f x

abbrev IsPLMap (f : s → t) := (affine F).IsPlot (fun x => (f x).val)

variable {P Q}

lemma IsPlot.piecewise {f : s → X} (h : P.IsPlot f) {g : E → X}
    (e : ∀ x : s, g x = f x) : P.Piecewise g s :=
  Family.piecewise ⟨f, h⟩ e

lemma Piecewise.isPlot {g : E → X} (h : P.Piecewise g s) : P.IsPlot (fun x : s => g x) :=
  ⟨g, h, fun _ => rfl⟩

lemma Admissible.isPlot {hs : Cell s} {g : E → X} (h : P.Admissible hs g) :
    P.IsPlot (fun x : s => g x) :=
  (Piecewise.one hs h).isPlot

lemma IsPlot.const (P : AffinePlot X) (hs : Cell s) (x : X) :
    P.IsPlot (fun _ : s => x) := (P.const hs x).isPlot

lemma IsPlot.reindex {f : t → X} (h : P.IsPlot f)
    {a : s → t} (ha : IsPLMap a) : P.IsPlot (f ∘ a) := by
  obtain ⟨g, h, e⟩ := h
  obtain ⟨k, m, b⟩ := ha
  exact ⟨_, h.comp m (fun x hx => (b ⟨x, hx⟩).symm ▸ (a ⟨x, hx⟩).prop),
    fun x => (congrArg g (b x)).trans (e (a x))⟩

lemma IsPlot.map {f : s → X} (h : P.IsPlot f) {q : X → Y} (k : P.PieceMap Q q) :
    Q.IsPlot (q ∘ f) := by
  obtain ⟨g, h, e⟩ := h
  exact ⟨_, k h, fun x => congrArg q (e x)⟩

lemma IsPlot.induce {f : s → Y} {q : Y → X}
    (hs : Cell s) (h : P.IsPlot (q ∘ f)) : (P.induced q).IsPlot f := by
  classical
  let g (x : E) := f (if h : x ∈ s then ⟨x, h⟩ else ⟨_, hs.nonempty.choose_spec⟩)
  have e (x : s) : g x = f x := by simp [g]
  exact ⟨_, (piecewise_induced ..).mpr (h.piecewise (fun x => congrArg q (e x))), e⟩

lemma IsPlot.and {R : AffinePlot X} {f : s → X} (h : P.IsPlot f) (k : R.IsPlot f) :
    (P.and R).IsPlot f := by
  obtain ⟨g, h, e⟩ := h
  exact ⟨g, (piecewise_and ..).mpr ⟨h, k.piecewise e⟩, e⟩

lemma IsPlot.prod {f : s → X} {g : s → Y} (h : P.IsPlot f) (k : Q.IsPlot g) :
    (P.prod Q).IsPlot (fun x => (f x, g x)) :=
  (Family.prod ⟨_, h⟩ ⟨_, k⟩).piece

section
omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
lemma IsPLMap.affine (hs : Cell s) {f : s → t} (a : E →ᵃ[ℝ] F)
    (e : ∀ x : s, (f x).val = a x) : IsPLMap f :=
  ⟨a, Piecewise.one hs ⟨a, fun _ _ => rfl⟩, fun x => (e x).symm⟩

lemma IsPLMap.const (hs : Cell s) (x : t) : IsPLMap (fun _ : s => x) :=
  IsPlot.const _ hs x.val

lemma IsPLMap.id (hs : Cell s) : IsPLMap (fun x : s => x) :=
  .affine hs (.id ℝ E) (fun _ => rfl)

end

omit [FiniteDimensional ℝ G] in
lemma IsPLMap.comp {u : Set G} {f : t → u} (h : IsPLMap f)
    {g : s → t} (k : IsPLMap g) : IsPLMap (f ∘ g) :=
  h.reindex k

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

lemma IsPlot.coord (hs : Cell s) :
    (affine E).IsPlot (fun x : s => x.val) := IsPLMap.id hs

abbrev IsPL (f : s → F) := (affine F).IsPlot f

lemma IsPlot.chain {f : s → F} (h : IsPL f) (a : F →ᵃ[ℝ] G) :
    IsPL (fun x => a (f x)) := by
  apply h.map
  refine Map.piece ?_
  rintro _ _ _ _ _ _ _ ⟨b, e⟩
  exact ⟨a.comp b, fun _ hx => congrArg a (e hx)⟩

lemma IsPlot.pair {f : s → F} {g : s → G} (h : IsPL f) (k : IsPL g) :
    IsPL (fun x => (f x, g x)) := by
  refine (h.prod k).map (q := id) (Map.piece ?_)
  rintro _ _ _ _ _ _ _ ⟨⟨a, e⟩, ⟨b, d⟩⟩
  exact ⟨a.prod b, fun _ hx => Prod.ext (e hx) (d hx)⟩

lemma IsPlot.binary {f g : s → F} (h : IsPL f) (k : IsPL g)
    (a : (F × F) →ᵃ[ℝ] G) : IsPL (fun x => a (f x, g x)) :=
  (h.pair k).chain a

lemma IsPlot.add {f g : s → F} (h : IsPL f) (k : IsPL g) :
    IsPL (fun x => f x + g x) :=
  h.binary k ((LinearMap.fst ℝ F F) + (LinearMap.snd ℝ F F)).toAffineMap

lemma IsPlot.neg {f : s → F} (h : IsPL f) : IsPL (fun x => -f x) :=
  h.chain (-LinearMap.id).toAffineMap

lemma IsPlot.sub {f g : s → F} (h : IsPL f) (k : IsPL g) : IsPL (fun x => f x - g x) :=
  h.binary k ((LinearMap.fst ℝ F F) - (LinearMap.snd ℝ F F)).toAffineMap

lemma IsPlot.mul {f : s → ℝ} (h : IsPL f) (a : ℝ) : IsPL (fun x => f x * a) :=
  h.chain (LinearMap.id.smulRight a).toAffineMap

lemma IsPlot.min {f g : s → ℝ} (h : IsPL f) (k : IsPL g) :
    IsPL (fun x => min (f x) (g x)) := by
  refine (h.pair k).map (q := fun x => Min.min x.1 x.2) ?_
  intro A _ _ _ _ z m
  refine m.by_piece fun _ ht _ => ?_
  rintro ⟨a, e⟩
  let c : Bool → A →ᵃ[ℝ] ℝ
    | false => (LinearMap.fst ℝ ℝ ℝ).toAffineMap.comp a
    | true => (LinearMap.snd ℝ ℝ ℝ).toAffineMap.comp a
  refine Piecewise.of_min ht c fun i _ hu sub b => .one hu ⟨c i, fun x hx => ?_⟩
  simp only [Function.comp_apply, e (sub hx)]
  cases i
  · exact min_eq_left (b x hx true)
  · exact min_eq_right (b x hx false)

lemma IsPlot.max {f g : s → ℝ} (h : IsPL f) (k : IsPL g) :
    IsPL (fun x => max (f x) (g x)) := by
  simpa [neg_inf] using (h.neg.min k.neg).neg

lemma isPL_const (hs : Cell s) (v : F) : IsPL (fun _ : s => v) :=
  IsPlot.const _ hs v

lemma isPL_pi (hs : Cell s) {ι : Type} [Fintype ι] {f : s → ι → F}
    (h : ∀ i, IsPL (fun x => f x i)) : IsPL f := by
  choose g hg e using h
  refine ⟨fun x i => g i x, ?_, fun x => funext (fun i => e i x)⟩
  have p := (piecewise_iInf (fun i : ι => (affine F).induced fun z : ι → F => z i) hs).mpr
    (fun i => (piecewise_induced ..).mpr (hg i))
  refine p.by_piece fun _ ht _ k => .one ht ?_
  choose a ha using k
  exact ⟨AffineMap.pi a, fun x hx => funext (fun i => ha i hx)⟩

lemma IsPlot.sum {ι : Type*} (hs : Cell s) {g : ι → s → F} (fin : Finset ι)
    (h : ∀ i, IsPL (g i)) : IsPL (fun x => ∑ i ∈ fin, g i x) := by
  classical
  induction fin using Finset.induction with
  | empty => simpa using isPL_const hs (0:F)
  | @insert i t hi k => simpa [hi] using (h i).add k

end AffinePlot

inductive Prism
 | simplex (n : SimplexCategory)
 | seg (a b : ℝ) (h : a ≤ b)
 | prod (P Q : Prism)

namespace Prism

structure Data where
  E : Type
  [normedGroup : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [finiteDimensional : FiniteDimensional ℝ E]
  s : Set E
  cell : AffinePlot.Cell s

attribute [instance] Data.normedGroup Data.space Data.finiteDimensional

private abbrev simplexData (n : SimplexCategory) : Data :=
  {E := AffinePlot.simplexAmbient n, s := AffinePlot.standardSimplex n, cell := AffinePlot.simplexCell _}

private abbrev segData (a b : ℝ) (h : a ≤ b) : Data :=
  {E := ℝ, s := Set.Icc a b, cell := ⟨Set.nonempty_Icc.mpr h, isCompact_Icc, convex_Icc _ _⟩}

private abbrev prodData (_ _ : Prism) (p q : Data) : Data :=
  {E := p.E × q.E, s := p.s ×ˢ q.s, cell := p.cell.prod q.cell}

abbrev data : Prism → Data :=
  rec (motive := fun _ => Data) simplexData segData prodData

abbrev E (P : Prism) := P.data.E

abbrev s (P : Prism) : Set P.E := P.data.s

lemma cell (P : Prism) : AffinePlot.Cell P.s := P.data.cell

abbrev unit := seg 0 0 le_rfl

abbrev interval := seg 0 1 zero_le_one

abbrev Points (P : Prism) : Type := P.s

instance : CoeSort Prism Type := ⟨Points⟩

variable {P Q R : Prism}

def pair (x : P) (y : Q) : P.prod Q :=
  ⟨(x.val, y.val), x.prop, y.prop⟩

def left (x : P.prod Q) : P := ⟨(show P.E × Q.E from x.val).1, x.prop.1⟩

def right (x : P.prod Q) : Q := ⟨(show P.E × Q.E from x.val).2, x.prop.2⟩

open _root_.CategoryTheory

structure Map (P Q : Prism) where
  val : P → Q
  piecewiseLinear : AffinePlot.IsPLMap val

instance : SmallCategory Prism where
  Hom := Map
  id P := ⟨id, .id P.cell⟩
  comp f g := ⟨g.val ∘ f.val, .comp g.piecewiseLinear f.piecewiseLinear⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance : FunLike (Map P Q) P Q where
  coe := Map.val
  coe_injective := by rintro ⟨_,_⟩ ⟨_,_⟩ h; cases h; rfl

instance : ConcreteCategory Prism Map where
  hom f := f
  ofHom f := f
  hom_ofHom _ := rfl
  ofHom_hom _ := rfl
  id_apply _ := rfl
  comp_apply _ _ _ := rfl

lemma ext {f g : P ⟶ Q} (h : ∀ x : P, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ h

lemma piecewiseLinear (f : P ⟶ Q) : AffinePlot.IsPLMap (fun x : P => (f x : Q)) :=
  Map.piecewiseLinear f

def const (P : Prism) (y : Q) : P ⟶ Q := ⟨fun _ => y, .const P.cell y⟩

def fst (P Q : Prism) : P.prod Q ⟶ P :=
  ⟨left, .affine (cell _) (LinearMap.fst ℝ _ _).toAffineMap (fun _ => rfl)⟩

def snd (P Q : Prism) : P.prod Q ⟶ Q :=
  ⟨right, .affine (cell _) (LinearMap.snd ℝ _ _).toAffineMap (fun _ => rfl)⟩

def liftProd (f : R ⟶ P) (g : R ⟶ Q) : R ⟶ P.prod Q :=
  ⟨fun x => pair (P := P) (Q := Q) (f x) (g x), (piecewiseLinear f).pair (piecewiseLinear g)⟩

def prodMap {S : Prism} (f : P ⟶ R) (g : Q ⟶ S) : P.prod Q ⟶ R.prod S :=
  liftProd (fst P Q ≫ f) (snd P Q ≫ g)

def onLeft (P : Prism) (y : Q) : P ⟶ P.prod Q :=
  liftProd (𝟙 P) (const _ y)

def onRight (x : P) (Q : Prism) : Q ⟶ P.prod Q :=
  liftProd (const _ x) (𝟙 Q)

def simplexFunctor : SimplexCategory ⥤ Prism where
  obj := simplex
  map f := ⟨AffinePlot.push f, .affine (AffinePlot.simplexCell _) (AffinePlot.pushAff f) (fun _ => rfl)⟩
  map_id _ := ext fun _ => Analysis.FunctionSimplex.stdSimplex.map_id_apply _
  map_comp f g := ext fun x => (Analysis.FunctionSimplex.stdSimplex.map_comp_apply f g x).symm

def point (P : Prism) : P := ⟨_, P.cell.nonempty.choose_spec⟩

lemma unit_eq (x y : unit) : x = y :=
  Subtype.ext ((le_antisymm x.prop.2 x.prop.1).trans (le_antisymm y.prop.2 y.prop.1).symm)

open AffinePlot

abbrev interpolationDomain (P : Prism) := (P.prod P).prod interval

def triple (x y : P) (t : interval) : interpolationDomain P := pair (pair x y) t

def πx (P : Prism) : interpolationDomain P ⟶ P := fst _ _ ≫ fst _ _

def πy (P : Prism) : interpolationDomain P ⟶ P := fst _ _ ≫ snd _ _

def πt (P : Prism) : interpolationDomain P ⟶ interval := snd _ _

def square (f : P ⟶ Q) : interpolationDomain P ⟶ interpolationDomain Q :=
  prodMap (prodMap f f) (𝟙 _)

structure Interpolation (P : Prism) where
  map : interpolationDomain P ⟶ P
  first (x y : P) : map (triple x y 0) = x
  last (x y : P) : map (triple x y 1) = y
  fixed (x : P) (t : interval) : map (triple x x t) = x

namespace WeightInterpolation

def weight (L : ℝ) (x y : ℝ) (t : interval) : ℝ :=
  max (x - t.val*L) (min y (x+t.val*L))

lemma mono {L x x' y y' : ℝ} {t : interval} (hx : x ≤ x') (hy : y ≤ y') :
    weight L x y t ≤ weight L x' y' t :=
  max_le_max (by gcongr) (min_le_min hy (by gcongr))

lemma first (L x y : ℝ) : weight L x y 0 = x := by
  change max (x - 0*L) (min y (x+0*L)) = x
  simp

lemma last {a b x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    weight (b-a) x y 1 = y := by
  change max (x - 1*_) (min y (x+1*_)) = y
  rw [min_eq_left (by linarith [hx.1, hy.2])]
  exact max_eq_right (by linarith [hx.2, hy.1])

lemma fixed {L : ℝ} (h : 0 ≤ L) (x : ℝ) (t : interval) :
    weight L x x t = x := by
  have z : (0 : ℝ) ≤ t.val*L := mul_nonneg t.prop.1 h
  exact (congrArg (max (x - t.val*L)) (min_eq_left (le_add_of_nonneg_right z))).trans
    (max_eq_right (sub_le_self _ z))

lemma weight_piecewiseLinear (L : ℝ) {x y : P → ℝ} (hx : IsPL x) (hy : IsPL y) (t : P ⟶ interval) :
    IsPL (fun z => weight L (x z) (y z) (t z)) :=
  (hx.sub ((piecewiseLinear t).mul _)).max (hy.min (hx.add ((piecewiseLinear t).mul _)))

lemma mem {a b x y : ℝ} (h : a ≤ b) (hx : x ∈ Set.Icc a b)
    (hy : y ∈ Set.Icc a b) (t : interval) :
    weight (b-a) x y t ∈ Set.Icc a b :=
  ⟨(fixed (sub_nonneg.mpr h) a t).symm.le.trans (mono hx.1 hy.1),
    (mono hx.2 hy.2).trans (fixed (sub_nonneg.mpr h) b t).le⟩

def segInterpolation (a b : ℝ) (h : a ≤ b) : Interpolation (seg a b h) where
  map := ⟨fun z => ⟨_, mem h (left (left z)).prop (right (left z)).prop (right z)⟩,
    weight_piecewiseLinear _ (piecewiseLinear (πx _)) (piecewiseLinear (πy _)) (πt _)⟩
  first _ _ := Subtype.ext (first ..)
  last x y := Subtype.ext (last x.prop y.prop)
  fixed _ _ := Subtype.ext (fixed (sub_nonneg.mpr h) _ _)

variable {n : SimplexCategory}

def sum (x : simplex n) (i : ℕ) : ℝ :=
  ∑ j : Fin (n.len+1) with j.val < i, x.val j

lemma sum_zero (x : simplex n) : sum x 0 = 0 := by simp [sum]

lemma sum_end (x : simplex n) : sum x (n.len+1) = 1 := by
  rw [sum, Finset.filter_true_of_mem (by exact fun j _ => j.isLt)]
  exact x.prop.2

lemma sum_diff (x : simplex n) (i : Fin (n.len+1)) :
    sum x (i.val+1) - sum x i.val = x.val i := by
  unfold sum
  rw [show Finset.filter _ _ = insert i (Finset.filter (fun j => j.val < i.val) Finset.univ) by ext; simp; omega,
      Finset.sum_insert (by simp), add_sub_cancel_right]

lemma sum_mem (x : simplex n) (i : ℕ) : sum x i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.sum_nonneg (fun j _ => x.prop.1 j),
    x.prop.2 ▸ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset ..) (fun j _ _ => x.prop.1 j)⟩

lemma sum_piecewiseLinear (x : P ⟶ simplex n) (i : ℕ) : IsPL (fun z : P => sum (x z) i) :=
  IsPlot.sum P.cell _ (fun j => (piecewiseLinear x).chain (LinearMap.proj j).toAffineMap)

def cumulative (x y : simplex n) (t : interval) (i : ℕ) :=
  weight (1-0) (sum x i) (sum y i) t

lemma cumulative_piecewiseLinear (n : SimplexCategory) (i : ℕ) :
    IsPL (fun z : interpolationDomain (simplex n) => cumulative (left (left z)) (right (left z))
        (right z) i) :=
  weight_piecewiseLinear _ (sum_piecewiseLinear (πx _) _) (sum_piecewiseLinear (πy _) _) (πt _)

def mix (x y : simplex n) (t : interval) : simplex n :=
  ⟨fun i => cumulative x y t (i.val+1) - cumulative x y t i.val, by
    constructor
    · intro i
      have m (z : simplex n) : sum z i.val ≤ sum z (i.val+1) :=
        sub_nonneg.mp ((sum_diff z i).symm ▸ z.prop.1 i)
      exact sub_nonneg.mpr (mono (m x) (m y))
    · rw [Fin.sum_univ_eq_sum_range (fun i => cumulative x y t (i+1) - cumulative x y t i),
        Finset.sum_range_sub]
      rw [cumulative, sum_end, sum_end, fixed (by norm_num),
          cumulative, sum_zero, sum_zero, fixed (by norm_num), sub_zero]⟩

lemma mix_eq (x y : simplex n) (t : interval) (z : simplex n)
    (h : ∀ i, cumulative x y t i = sum z i) : mix x y t = z :=
  Subtype.ext (funext fun i =>
    (congrArg₂ (· - ·) (h _) (h _)).trans (sum_diff z i))

def simplexInterpolation (n : SimplexCategory) : Interpolation (simplex n) where
  map := ⟨fun z => mix (left (left z)) (right (left z)) (right z),
    isPL_pi (cell _) (fun _ => (cumulative_piecewiseLinear n _).sub (cumulative_piecewiseLinear n _))⟩
  first x y := mix_eq x y _ _ (fun _ => first ..)
  last x y := mix_eq x y _ _ (fun i => last (sum_mem x i) (sum_mem y i))
  fixed x t := mix_eq x x _ _ (fun _ => fixed (by norm_num) _ _)

def prodInterpolation (a : Interpolation P) (b : Interpolation Q) : Interpolation (P.prod Q) where
  map := liftProd (square (fst P Q) ≫ a.map) (square (snd P Q) ≫ b.map)
  first x y := congrArg₂ pair (a.first (left x) (left y)) (b.first (right x) (right y))
  last x y := congrArg₂ pair (a.last (left x) (left y)) (b.last (right x) (right y))
  fixed x t := congrArg₂ pair (a.fixed (left x) t) (b.fixed (right x) t)

end WeightInterpolation

def interpolator : ∀ P, Interpolation P :=
  rec WeightInterpolation.simplexInterpolation WeightInterpolation.segInterpolation
    (fun _ _ => WeightInterpolation.prodInterpolation)

def interpolation (x y : P) (t : interval) : P :=
  (interpolator P).map (triple x y t)

lemma interpolation_zero (x y : P) : interpolation x y 0 = x := (interpolator P).first x y

lemma interpolation_one (x y : P) : interpolation x y 1 = y := (interpolator P).last x y

lemma interpolation_fixed (x : P) (t : interval) : interpolation x x t = x :=
  (interpolator P).fixed x t

def interpolationMap (f g : P ⟶ Q) (t : P ⟶ interval) : P ⟶ Q :=
  liftProd (liftProd f g) t ≫ (interpolator Q).map

end Prism

end

end OAI.Topology
