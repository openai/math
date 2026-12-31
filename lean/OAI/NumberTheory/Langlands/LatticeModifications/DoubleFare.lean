module

public import OAI.NumberTheory.Langlands.Star
public import OAI.CategoryTheory.Langlands.WindowTensor
public import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceFreight
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
import OAI.NumberTheory.Langlands.LatticeModifications.Vocalist.Combine
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Satchel.Postage

/-!
# Double fare

If a badge word is a concatenation of two words on disjoint slots, then
the revenue for a joint fee on its register is at least the sum (scaled
by the opposite volumes) of the two separate revenues. This is an
application of the Epic cart inequality to physical freight. Poses glue
modulo unused coordinates, and the fee hypothesis must account for this.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open Epic Mirror Custodian Filter

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {A B E : Badges} {I : Type}

lemma Terrain.toll_mul (t : Terrain l y) (q : Fuel) (z : Badge → ℕ)
    (w : CatWords A B E) (d : Disjoint A.slots B.slots) :
    t.unit q.gears (E.withZoom z) =
      t.unit q.gears (A.withZoom z) * t.unit q.gears (B.withZoom z) := by
  apply mul_left_cancel₀ (q.ribbon_pos (E.withZoom z)).ne'
  rw [show q.ribbon _ * t.unit _ _ = t.bounty q z E from rfl, ← t.bounty_mul q z w d]
  unfold Terrain.bounty
  rw [mul_mul_mul_comm]
  congr 1
  rw [← (w.zoom_in z).eq]
  exact (Finset.prod_union (w.zoom_in z).disj).symm

lemma Terrain.multi_quay (T : I → Terrain l y) (t : Terrain l y)
    (z : I → Badge → ℕ) (i : I) (n : ℕ)
    (w : CatWords A B E) (d : Disjoint A.slots B.slots)
    {x : (T i).poses A} {b : (T i).poses B}
    (hx : (Terrain.land T t z).Quay A n i x)
    (hy : (Terrain.land T t z).Quay B n i b) :
    ∃ c : (T i).poses E, (Terrain.land T t z).Quay E n i c ∧
      x.Twin (c.restrict w.slots_left) ∧ b.Twin (c.restrict w.slots_right) := by
  obtain ⟨c,ax,ay⟩ := Venue.Pose.glue d w.slots_union w.slots_left w.slots_right x b
  refine ⟨c,⟨?_,?_⟩,ax,ay⟩
  · erw [Terrain.land_allows]
    exact Terrain.Allows.glue (z := z i)
      ((t.land_allows ..).mp hx.1) ((t.land_allows ..).mp hy.1) w ax ay
  · exact Venue.Pose.twin_forall (R := fun _ P => P.Anchored ((n:ℝ)+1)⁻¹ n)
      w.slots_union ax ay hx.2 hy.2

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {V : ∀ i, Vocalist R p (C i)} {z : I → Badge → ℕ} {g : I → Gear}
  {b : ∀ i, Book (g i).N Badge}
  (k : ∀ i, Spark S (V i).vox (z i) (g i) (b i))
  (U : UFrame I) {T : I → Terrain l y} (t : Terrain l y) (q : Fuel)
  {M : Type*} {N : Type*} {P : Type*}
  (a : ∀ i, (T i).poses A → M) (s : ∀ i, (T i).poses B → N) (j : ∀ i, (T i).poses E → P)

namespace Spark

private lemma double_cart (w : CatWords A B E) (d : Disjoint A.slots B.slots) :
    Satchel.Cart U (freight k T t q A a) (freight k T t q B s) (freight k T t q E j) where
  width := Eventually.of_forall fun _ => ⟨rfl,rfl⟩
  unit := Eventually.of_forall fun i => by
    simp only [freight, Station.tote, Terrain.cap_unit]
    exact (T i).toll_mul q (z i) w d
  mass := by
    refine ⟨1, zero_le_one, Eventually.of_forall fun i => ?_⟩
    simp only [freight, Station.tote, Terrain.cap_mass, one_mul, Sigils.mass_withZoom]
    rw [← w.eq]
    exact (Finset.prod_union w.disj).le

variable {U a s j}

private lemma double_pairs (w : CatWords A B E) (d : Disjoint A.slots B.slots)
    {o : P → M} {r : P → N}
    (h : ∀ᶠ i in U.f, Venue.Pose.ProjectsSites (a i) (s i) (j i) o r) :
    Satchel.Pairs U (freight k T t q A a) (freight k T t q B s) (freight k T t q E j)
      (fun x y z => x = o z ∧ y = r z) := by
  intro n m
  refine ⟨max n m, ?_⟩
  filter_upwards [h] with i hi
  let f := (V i).parcelMerge S (w.zoom_in (z i))
  refine ⟨f.hom, f.hom_isIso, ?_⟩
  intro x hx y hy
  obtain ⟨c,hc,ax,ay⟩ := t.multi_quay T z i (max n m) w d (x := x) (b := y)
    (Station.Quay.mono hx (le_max_left _ _)) (Station.Quay.mono hy (le_max_right _ _))
  refine ⟨c,hc,hi _ _ _ _ _ ax ay,?_⟩
  let D := (V i).vox
  change ((gen _).map f.hom).push ((D.rect (T i) (A.withZoom (z i)) x).tensor
    (D.rect (T i) (B.withZoom (z i)) y)) ≤ D.rect (T i) (E.withZoom (z i)) c
  rw [ax.rect, ay.rect, ← (V i).parcelCombine_eq S (w.zoom_in (z i))]
  exact (D.panelCut_merge _ _ _ _ _ (w.zoom_in (z i))).le

variable {k t}
variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  {H : Fleet R p} {f : Supply.Face} {mask : Badges}

lemma Morning.revenue
    (m : Morning k U H f T t mask) (sol : Solvent k U T t (H.ore S) mask)
    (w : CatWords A B E) (d : Disjoint A.slots B.slots)
    (ha : A.Nonempty) (hb : B.Nonempty) (incl : E ⊆ mask)
    {o : P → M} {r : P → N}
    (h : ∀ᶠ i in U.f, Venue.Pose.ProjectsSites (a i) (s i) (j i) o r)
    {u v : ℝ} (u0 : 0 ≤ u) (v0 : 0 ≤ v)
    {α : M → ℝ} {β : N → ℝ}
    (α0 : 0 ≤ α) (β0 : 0 ≤ β) (ub : ∀ x, α x ≤ u) (vb : ∀ y, β y ≤ v)
    (deep : (reg k U T (H.ore S) E j).crate.Deep (u+v)) :
    t.sched.harvest B * (reg k U T (H.ore S) A a).crate.value α +
      t.sched.harvest A * (reg k U T (H.ore S) B s).crate.value β ≤
      (reg k U T (H.ore S) E j).crate.value (fun z => α (o z) + β (r z)) := by
  let q := H.ore S
  have ok := sol.reg_fiscal incl (ha.mono w.left) j
  rw [← ship_eq_reg k U T t q A a, ← ship_eq_reg k U T t q B s,
    ← ship_eq_reg k U T t q E j]
  refine (double_pairs k t q w d h).revenue (double_cart k U t q a s j w d) ?_
    u0 v0 α0 β0 ub vb ?_ (fun z => add_nonneg (α0 _) (β0 _))
    (fun z => add_le_add (ub _) (vb _))
    (m.funded _ sol (w.left.trans incl) ha)
    (m.funded _ sol (w.right.trans incl) hb) ?_
  · rintro x y z ⟨rfl,rfl⟩
    exact le_rfl
  · erw [ship_eq_reg k U T t q E j]; exact deep
  · erw [ship_eq_reg k U T t q E j]; exact ok.special.healthy

end Spark
end OAI.NumberTheory.Langlands.LatticeModifications
