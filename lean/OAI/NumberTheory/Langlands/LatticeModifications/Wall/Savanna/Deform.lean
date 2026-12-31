module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Savanna.Vanish
public import OAI.NumberTheory.Langlands.AG.Fiberwise

/-! Deformation along a perfect affine line. -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Savanna

open AG Space

variable {G : Savanna} {ι : Type} {X : Space G.k}

/-- Condition of testing the same order, for probes where f reduces to zero. -/
def SameOrder (f g : X ⟶ G.meadow ι) : Prop :=
  ∀ (A : G.Alg) [IsDomain A] [ValuationRing A] [PerfectRing A G.p]
    (x : X A), (∀ i, ¬ IsUnit (core.proj G.p _ (f.app x i))) →
    ∀ b : A, (∀ i, b ∣ core.proj G.p _ (f.app x i)) ↔
      ∀ i, b ∣ core.proj G.p _ (g.app x i)

abbrev anneal (G : Savanna) := G.meadow Unit

def right (G : Savanna) : pt G.k ⟶ G.anneal where
  app := fun _ _ => 1
  naturality _ _ := funext fun _ => (map_one _).symm

variable (f g : X ⟶ G.meadow ι)

set_option backward.isDefEq.respectTransparency.types false in
def mix : prod X G.anneal ⟶ G.meadow ι where
  app v i := (1 - v.2 ()) * f.app v.1 i + v.2 () * g.app v.1 i
  naturality := by
    intro A B r v
    funext i
    simp only [prod_map, Hom.naturality]
    change _ = (core.map _ r) (_ + _)
    rw [map_add,map_mul,map_mul,map_sub,map_one]
    rfl

lemma mix_left : insertParam _ (G.meadowOrigin Unit) ≫ mix f g = f := by
  refine hom_ext fun _ _ => funext fun i => ?_
  change (1 - 0) * _ + 0 * _ = _
  rw [zero_mul,add_zero,sub_zero,one_mul]
  rfl

lemma mix_right : insertParam _ G.right ≫ mix f g = g := by
  refine hom_ext fun _ _ => funext fun i => ?_
  change (1 - 1) * _ + 1 * _ = _
  rw [sub_self,zero_mul,zero_add,one_mul]
  rfl

variable (G)

def mirrorMix : G.anneal ⟶ G.anneal where
  app v i := 1 - v i
  naturality r _ := funext fun _ => by
    change _ = core.map _ r (_ - _)
    rw [map_sub,map_one]
    rfl

def ahead (ι : Type) : G.anneal ⟶ prod (G.meadow ι) G.anneal :=
  prod.lift (toPt _ ≫ G.meadowOrigin ι) (𝟙 _)

variable {G}

namespace Mix

abbrev Z := pb (totalMap (mix f g)) (G.ahead _)
abbrev p : Z f g ⟶ prod X G.anneal := pb.fst ..
abbrev q : Z f g ⟶ G.anneal := pb.snd ..
abbrev val : Z f g ⟶ G.meadow ι := p f g ≫ prod.fst ≫ f

variable {f g} {x : pt G.k ⟶ X}
variable (hf : x ≫ f = G.meadowOrigin _) (hg : x ≫ g = G.meadowOrigin _)
include hf hg

def path : G.anneal ⟶ Z f g :=
  pb.lift (prod.lift (toPt _ ≫ x) (𝟙 _)) (𝟙 _) (by
    refine hom_ext fun A v => Prod.ext (funext fun i => ?_) rfl
    change _ * (x ≫ f).app () i + _ * (x ≫ g).app () i = _
    rw [hf,hg]
    change _ * 0 + _ * 0 = 0
    simp)

end Mix

open IsLocalRing

private lemma cut {A : Type} [CommRing A] [IsDomain A] [ValuationRing A]
    [Finite ι] (x y : ι → A) (a b : A)
    (h : ∀ c, (∀ i, c ∣ x i) → ∀ i, c ∣ y i)
    (ha : a + b = 1) (hb : ¬ IsUnit b)
    (hz : ∀ i, a * x i + b * y i = 0) (i : ι) :
    x i = 0 := by
  let : Preorder ι := {
    le := fun i j => x i ∣ x j
    le_refl := fun _ => dvd_refl _
    le_trans := fun _ _ _ => dvd_trans }
  obtain ⟨j,_,hj⟩ := exists_minimal_of_wellFoundedLT (fun _ : ι => True) ⟨i,trivial⟩
  have d (k) : x j ∣ x k := (ValuationRing.dvd_total _ _).elim id (fun hk => hj trivial hk)
  obtain ⟨z,e⟩ := h _ d j
  have w : (1 - b * (1 - z)) * x j = 0 := by
    nth_rw 1 [← ha]
    have := hz j
    rw [e] at this
    rw [← this]; ring
  rcases mul_eq_zero.mp w with h|h
  · exact (hb (isUnit_iff_exists_inv.mpr ⟨_,(sub_eq_zero.mp h).symm⟩)).elim
  exact zero_dvd_iff.mp (h ▸ d i)

private lemma reduces {z : X.Pt} {x : pt G.k ⟶ X} {t : (pt G.k).Pt}
    (hz : z = ptMap x t) {A : G.Alg} [IsLocalRing A]
    {y : X A} (hy : point y (closedPoint _) = z)
    (e : x ≫ f = G.meadowOrigin _) (i : ι) :
    ¬ IsUnit (core.proj G.p _ (f.app y i)) := by
  change _ ∈ (closedPoint A).asIdeal
  rw [← vanishes_point,hy,hz,vanishesAt, ← ptMap_comp,e]
  change vanishesAt _ _ _
  induction t using Pt.inductionField
  rw [vanishes_point]; change core.proj G.p _ 0 ∈ _; rw [map_zero]; exact Ideal.zero_mem _

namespace Mix

variable {f g} {x : pt G.k ⟶ X}
variable (hf : x ≫ f = G.meadowOrigin _) (hg : x ≫ g = G.meadowOrigin _)

lemma near_end [Finite ι] [IsScheme (Z f g)] (ord : SameOrder f g)
    {i : pt G.k ⟶ G.anneal} (hi : i = G.meadowOrigin Unit ∨ i = G.right)
    (t : (pt G.k).Pt) (k : ι) :
    ptMap (i ≫ path hf hg) t ∈ interior {z | vanishesAt (val f g) k z} := by
  apply germ_origin
  intro A _ _ _ y hy
  let z := ((p f g).app y).1
  let b : A := core.proj _ _ ((q f g).app y ())
  let X' := fun i => core.proj G.p _ (f.app z i)
  let Y' := fun i => core.proj G.p _ (g.app z i)
  have hu : ∀ i, ¬ IsUnit (X' i) :=
    reduces (val f g) rfl hy (show x ≫ f = _ from hf)
  have ho := ord A z hu
  have he (j) : (1 - b) * X' j + b * Y' j = 0 := by
    have l := y.property
    have e := congrFun (congrArg Prod.fst l) j
    have d := congrArg Prod.snd l
    change ((p f g).app y).2 = (q f g).app y at d
    change (1 - ((p f g).app y).2 ()) * _ + ((p f g).app y).2 () * _ = 0 at e
    rw [d] at e
    have m := congrArg (core.proj G.p _) e
    rw [map_add,map_mul,map_mul,map_sub,map_one,map_zero] at m
    exact m
  change ∀ i, X' i = 0
  rcases hi with rfl | rfl
  · have hb : ¬ IsUnit b := reduces (q f g) rfl hy rfl ()
    exact cut X' Y' _ b (fun c => (ho c).mp) (sub_add_cancel _ _) hb he
  · have hr := reduces (q f g ≫ G.mirrorMix) rfl hy (by
      refine hom_ext fun _ _ => funext fun _ => ?_
      exact sub_self _) ()
    change ¬ IsUnit (core.proj _ _ (1 - _)) at hr
    rw [map_sub,map_one] at hr
    have hm := cut Y' X' b (1 - b) (fun c => (ho c).mpr) (by abel) hr
      (fun j => (add_comm ..).trans (he j))
    exact fun i => zero_dvd_iff.mp ((ho 0).mpr (fun j => zero_dvd_iff.mpr (hm j)) i)

variable (f g) in
def site : Set (Z f g).Pt :=
  ⋂ k, interior {z | vanishesAt (val f g) k z}

variable [Finite ι] [IsScheme (Z f g)]

variable (f g) in
omit [IsScheme (Z f g)] in
lemma site_open : OpenImm (locus.incl (site f g)) :=
  openImm_onSet (isOpen_iInter_of_finite fun _ => isOpen_interior)

variable [IsPerfect G.p (Z f g)]

include hf in
lemma site_val [Mono f] :
    locus.incl (site f g) ≫ p f g ≫ prod.fst = toPt _ ≫ x := by
  have := (site_open f g).scheme
  have := (site_open f g).isPerfect G.p
  rw [← cancel_mono f, Category.assoc, Category.assoc, Category.assoc, hf]
  apply eq_origin
  intro k z
  rw [vanishesAt,ptMap_comp]
  have hm := interior_subset (Set.mem_iInter.mp (locus.mem z) k)
  exact hm

include hf hg in
lemma toBridge_open [Mono f] :
    OpenImm (locus.incl (site f g) ≫ q f g) := by
  let i := locus.incl (site f g)
  suffices s : IsPullback (𝟙 _) (i ≫ q f g) i (path hf hg) from (site_open f g).base s
  refine .mk' ?_ (fun _ _ _ h _ => by simpa using h) ?_
  · rw [Category.id_comp]
    have e : i ≫ p f g ≫ prod.snd = i ≫ q f g := by
      exact congrArg (fun a => i ≫ a ≫ prod.snd) (pb.condition ..)
    exact pb.hom_ext (prod.hom_ext (site_val hf) e) rfl
  · intro W a b h
    exact ⟨a, Category.comp_id _, congrArg (· ≫ q f g) h⟩

end Mix

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Savanna
