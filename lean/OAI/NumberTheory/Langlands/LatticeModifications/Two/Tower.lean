module

public import OAI.NumberTheory.Langlands.LatticeModifications.Two.Flags
public import OAI.NumberTheory.Langlands.AG.Grass.Lift
public import OAI.NumberTheory.Langlands.AG.Grass.Kernel
public import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf
public import OAI.NumberTheory.Langlands.AG.AffSpace.Basic
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.ProjectiveDefs
public import OAI.NumberTheory.Langlands.AG.Grass.API
import OAI.NumberTheory.Langlands.AG.AffSpace.Affine
import OAI.NumberTheory.Langlands.GrassChart
import OAI.NumberTheory.Langlands.AG.Ample
import OAI.NumberTheory.Langlands.AG.QC.LocalFree
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.AG.Projective

/-! # Relative flags via bands -/

@[expose] public section
noncomputable section
open CategoryTheory Function
namespace OAI.NumberTheory.Langlands.LatticeModifications.Two
open AG Space

variable {k : Type} [Field k] {A B C : CommAlgCat.{0} k}
    {q n i j l : ℕ}
    {X Y : Space k}

structure NestPt (a : X ⟶ Plane k n i) (b : X ⟶ Plane k n j)
    (l : ℕ) (A : CommAlgCat.{0} k) where
  base : X A
  plan : Plan n l A
  left : (a.app base).kernel ≤ plan.kernel
  right : plan.kernel ≤ (b.app base).kernel

attribute [ext] NestPt

/-- Space of intermediate planes between two given planes. -/
def Nest (a : X ⟶ Plane k n i) (b : X ⟶ Plane k n j) (l : ℕ) : Space k where
  obj := NestPt a b l
  map φ x := ⟨X.map φ x.base,(Plane k n l).map φ x.plan,
    by rw [a.naturality]; exact send_mono φ.hom.toRingHom x.left,
    by rw [b.naturality]; exact send_mono φ.hom.toRingHom x.right⟩
  map_id x := NestPt.ext (X.map_id _) ((Plane ..).map_id _)
  map_comp φ ψ x := NestPt.ext (X.map_comp ..) ((Plane ..).map_comp ..)

namespace Nest

variable (a : X ⟶ Plane k n i) (b : X ⟶ Plane k n j) (l : ℕ)

def π : Nest a b l ⟶ X where
  app x := x.base
  naturality _ _ := rfl

def mid : Nest a b l ⟶ Plane k n l where
  app x := x.plan
  naturality _ _ := rfl

lemma first : Below (π a b l ≫ a) (mid a b l) := fun _ x => x.left

lemma second : Below (mid a b l) (π a b l ≫ b) := fun _ x => x.right


variable {a b} (h : Below a b)

def proj : (QC.pull (π a b l)).obj h.piece ⟶ (second a b l).piece :=
  (h.pre _).shift _ (first a b l) (Below.refl _)

lemma surj : QC.Surjective (proj l h) :=
  fun _ x => Band.shift_surj x.left _

def grass : Nest a b l ⟶ Grass h.piece (l-j) :=
  Grass.lift _ _ (second a b l).rank (proj l h) (surj l h)

def quotientIso :
    (QC.pull (grass l h)).obj (Grass.Q _ _) ≅ (second a b l).piece :=
  Grass.liftIso _ _ _ _ (surj l h)



lemma isIso (hj : j ≤ l) : IsIso (grass l h) := by
  rw [Space.isIso_iff_bijective]
  intro A
  constructor
  · rintro ⟨x,p,hl,hr⟩ ⟨y,p',hl',hr'⟩ e
    change Grass.Point.mk x _ = Grass.Point.mk y _ at e
    obtain rfl := congrArg Grass.Point.base e
    refine NestPt.ext rfl (QuotientPoint.ext ?_)
    exact Band.middle_unique hl hl' hr hr'
      (congrArg QuotientPoint.kernel (eq_of_heq (Grass.Point.mk.inj e).2))
  rintro ⟨x,K⟩
  obtain ⟨V,hl,hr,hK⟩ := Band.middle (h x) K.kernel
  have rank : HasRank A (Band V (b.app x).kernel) (l-j) := by
    let f := Band.shift hl (le_refl (b.app x).kernel)
    apply HasRank.equiv _ (f.quotKerEquivOfSurjective (Band.shift_surj hl _))
    rw [show LinearMap.ker f = _ from hK]
    exact K.hasRank
  have r := Band.add_rank rank (b.app x).hasRank hr
  rw [Nat.sub_add_cancel hj] at r
  exact ⟨⟨x,⟨V,r⟩,hl,hr⟩,congrArg (Grass.Point.mk x) (QuotientPoint.ext hK)⟩



def toMiddle : (first a b l).piece ⟶ (QC.pull (π a b l)).obj h.piece :=
  Below.shift (first a b l) (h.pre _) (.refl _) (second a b l)

def toK : (first a b l).piece ⟶ (QC.pull (grass l h)).obj (Grass.K _ _) :=
  QC.Hom.mk'
    (fun x => ((toMiddle l h).appL x).codRestrict _
      (fun y => (Band.shift_exact x.left x.right _).mpr ⟨y,rfl⟩))
    (fun _ _ _ => Subtype.ext ((toMiddle l h).naturality ..))

instance : IsIso (toK l h) := by
  apply QC.isIso_of_app_bijective
  intro A x
  constructor
  · intro y z e
    exact Band.shift_inj _ x.right (congrArg Subtype.val e)
  · rintro ⟨y,hy⟩
    obtain ⟨z,hz⟩ := (Band.shift_exact x.left x.right y).mp hy
    exact ⟨z,Subtype.ext hz⟩

end Nest

lemma plan_eq {x y : Plan n i A} (h : x.kernel ≤ y.kernel) : x = y := by
  refine QuotientPoint.ext (le_antisymm h (fun z hz => ?_))
  refine (Submodule.Quotient.mk_eq_zero _).mp
    (x.hasRank.injective_of_surjective y.hasRank (Submodule.factor_surjective h) ?_)
  rw [map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hz

lemma h_rank : HasRank A (Fin n → A) n := by simpa using HasRank.pi A (Fin n)

def bottomPt : Plan n n A :=
  ⟨⊥,h_rank.equiv (Submodule.quotEquivOfEqBot _ rfl).symm⟩

def topPt : Plan n 0 A :=
  ⟨⊤,by
    have : Subsingleton ((Fin n → A) ⧸ (⊤ : Submodule A (Fin n → A))) := inferInstance
    exact (h_rank (A := A) (n := 0)).equiv (LinearEquiv.ofSubsingleton _ _)⟩


lemma eq_bottom (x : Plan n n A) : x = bottomPt := (plan_eq bot_le).symm
lemma eq_top (x : Plan n 0 A) : x = topPt := plan_eq le_top

def bottom : X ⟶ Plane k n n where
  app _ := bottomPt
  naturality _ _ := (eq_bottom _).symm

def whole : X ⟶ Plane k n 0 where
  app _ := topPt
  naturality _ _ := (eq_top _).symm

lemma Below.bot (a : X ⟶ Plane k n i) : Below bottom a :=
  fun _ _ => bot_le

lemma Below.top (a : X ⟶ Plane k n i) : Below a whole :=
  fun _ _ => le_top

end OAI.NumberTheory.Langlands.LatticeModifications.Two

end
end

/-! # Local charts on flag towers -/

@[expose] public section
noncomputable section
open CategoryTheory Function
namespace OAI.NumberTheory.Langlands.LatticeModifications.Two
open AG Space

variable {k : Type} [Field k] {A B C : CommAlgCat.{0} k}
    {q n i j l : ℕ}
    {X Y Z : Space k} {d : ℕ}

/-- A projective space (in the sense: projective scheme), over a
parameter space Y and covered by relative cells of dimension d. -/
structure Tower (f : X ⟶ Y) (d : ℕ) : Prop where
  projective : ProjMap (toPt X)
  cell (x : X.Pt) :
    ∃ (U : Space k) (j : U ⟶ X) (ι : Type) (a : U ⟶ AffSpace Y ι),
      OpenImm j ∧ x ∈ Set.range (ptMap j) ∧ OpenImm a ∧
        a ≫ AffSpace.π Y ι = j ≫ f ∧ Finite ι ∧ Nat.card ι = d

namespace Tower

open Langlands

private def empty (X : Space k) : X ≅ AffSpace X Empty where
  hom := AffSpace.lift (𝟙 X) Empty.elim
  inv := AffSpace.π X Empty
  hom_inv_id := rfl
  inv_hom_id := Space.hom_ext (fun _ _ => Prod.ext rfl (funext (fun i => Empty.elim i)))

lemma id (hp : ProjMap (toPt X)) : Tower (𝟙 X) 0 :=
  ⟨hp,fun x => ⟨_,𝟙 X,_,(empty X).hom,.of_isIso _,⟨x,ptMap_id _⟩,.of_isIso _,rfl,
    inferInstance,by simp⟩⟩


private def join (Y : Space k) (ι δ : Type) : AffSpace (AffSpace Y ι) δ ≅ AffSpace Y (ι ⊕ δ) where
  hom := ⟨fun x => (x.1.1, Sum.elim x.1.2 x.2),
    fun _ _ => Prod.ext rfl (funext (by rintro (_|_) <;> rfl))⟩
  inv := ⟨fun x => ((x.1,fun i => x.2 (.inl i)),fun j => x.2 (.inr j)),
    fun _ _ => rfl⟩
  hom_inv_id := rfl
  inv_hom_id := Space.hom_ext (fun _ _ => Prod.ext rfl (funext (by rintro (_|_) <;> rfl)))

private lemma triv [IsScheme X] {M : QC X} (h : M.HasRank n) (x : X.Pt) :
    ∃ (V : Space k) (v : V ⟶ X), OpenImm v ∧ x ∈ Set.range (ptMap v) ∧
      Nonempty (QC.free V (Fin n) ≅ (QC.pull v).obj M) := by
  obtain ⟨A,z,hz,p,rfl⟩ := IsScheme.exists_chart x
  obtain ⟨s,hs,⟨e⟩⟩ := (h.local_free z p).exists_away
  refine ⟨_,_,hz.away s,?_,⟨e.symm⟩⟩
  rw [range_ptMap_ofPoint]
  obtain ⟨r,hr⟩ := exists_primeMap_toAway hs
  exact ⟨r, by rw [point_map,hr]⟩


lemma chart_lift {M : QC X} (r : ℕ) (v : Y ⟶ X) (hv : OpenImm v)
    (e : QC.free Y (Fin n) ≅ (QC.pull v).obj M)
    (x : (Grass M r).Pt) (hx : ptMap (Grass.π M r) x ∈ Set.range (ptMap v)) :
    ∃ (ι : Type) (a : AffSpace Y ι ⟶ Grass M r),
      OpenImm a ∧ x ∈ Set.range (ptMap a) ∧
      a ≫ Grass.π M r = AffSpace.π Y ι ≫ v ∧
      Finite ι ∧ Nat.card ι = r*(n-r) := by
  classical
  have sq := Grass.isPullback v M r
  obtain ⟨z,rfl⟩ : x ∈ Set.range (ptMap (Grass.pullback v M r)) :=
    sq.range_ptMap.symm ▸ hx
  obtain ⟨z,rfl⟩ : z ∈ Set.range (ptMap (Grass.congr r e).hom) :=
    (ptHomeo (Grass.congr r e)).surjective z
  obtain ⟨i,z,rfl⟩ := Grass.Chart.cover Y z
  refine ⟨_,Grass.Chart.map Y i ≫ (Grass.congr r e).hom ≫ Grass.pullback v M r,
    (Grass.Chart.openImm ..).comp ((OpenImm.of_isIso _).comp (hv.base sq.flip)),
    ⟨z, by rw [ptMap_comp,ptMap_comp]⟩,?_,inferInstance,?_⟩
  · rfl
  have c : Fintype.card {j // j ∈ Set.range i} = Fintype.card (Fin r) :=
    Fintype.card_congr (Equiv.ofInjective i i.injective).symm
  rw [Grass.Chart.indices, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_subtype_compl, c, Fintype.card_fin, Fintype.card_fin, mul_comm]


variable [AmpleAPI] {f : X ⟶ Y}

lemma of_iso (h : Tower f d) (g : Z ⟶ X) [IsIso g] :
    Tower (g ≫ f) d := by
  refine ⟨(ProjMap.of_isIso g).comp h.projective, fun z => ?_⟩
  obtain ⟨U,j,ι,a,hj,⟨x,e⟩,ha,eq,r⟩ := h.cell (ptMap g z)
  refine ⟨_,j ≫ inv g,_,a,hj.comp (.of_isIso _),⟨x,?_⟩,ha,?_,r⟩
  · rw [ptMap_comp,e, ← ptMap_comp,IsIso.hom_inv_id,ptMap_id]
  · simpa

variable [Grass.API]

lemma grass (h : Tower f d) {M : QC X} (he : M.HasRank n) (r : ℕ) :
    Tower (Grass.π M r ≫ f) (d + r*(n-r)) := by
  refine ⟨(Grass.projMap he.isBundle.isFinite r).comp h.projective,
    fun x => ?_⟩
  have := h.projective.finiteType.representable.scheme
  obtain ⟨U,j,ι,a,hj,⟨u,eu⟩,ha,eq,fi,c⟩ := h.cell (ptMap (Grass.π M r) x)
  have := hj.scheme
  obtain ⟨V,v,hv,⟨z,rfl⟩,⟨e⟩⟩ := triv (he.pull j) u
  obtain ⟨δ,b,hb,hx,eb,fd,m⟩ :=
    chart_lift r _ (hv.comp hj) e x ⟨z,(ptMap_comp ..).trans eu⟩

  refine ⟨_,b,_, AffSpace.map (v ≫ a) δ ≫ (join ..).hom,hb,hx,
    ((hv.comp ha).base (AffSpace.isPullback _ _).flip).comp (.of_isIso _),
    ?_,inferInstance, by rw [Nat.card_sum,c,m]⟩
  rw [← Category.assoc b, eb]
  change AffSpace.π V δ ≫ v ≫ a ≫ AffSpace.π Y ι = _
  rw [eq]
  rfl

lemma nest (h : Tower f d) {a : X ⟶ Plane k n i} {b : X ⟶ Plane k n j}
    (hab : Below a b) (hj : j ≤ l) :
    Tower (Nest.π a b l ≫ f) (d + (l-j)*(i-l)) := by
  have := Nest.isIso _ hab hj
  rw [show i-l = i-j-(l-j) by omega]
  exact (h.grass hab.rank (l-j)).of_iso (Nest.grass l hab)

end Tower

lemma projective_plane [Grass.API] [AmpleAPI] (n i : ℕ) :
    ProjMap (toPt (Plane k n i)) :=
  have h : (H k n).HasRank n := fun _ _ => h_rank
  (ProjMap.of_isIso isoGrass.hom).comp (Grass.projMap h.isBundle.isFinite i)

end OAI.NumberTheory.Langlands.LatticeModifications.Two
