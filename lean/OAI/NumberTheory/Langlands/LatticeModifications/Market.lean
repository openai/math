module

public import OAI.NumberTheory.Langlands.LatticeModifications.WageMoor
public import OAI.NumberTheory.Langlands.LatticeModifications.Spark
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment
public import OAI.NumberTheory.Langlands.LatticeModifications.Schedule.Yield

/-!
# A market year

Given a spark we have a canonical stall and can test authority
(epochwise). Packing and pressure interpretations come later.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Epic Mirror Supply Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {M : Type*} {M' : Type*} {M'' : Type*}
  {I : Type}

/-- Epic site table, using station tiers and physical width one. -/
def Station.store (r : Station I l y) (A : Badges) (site : ∀ i, r.poses A i → M) :
    Store (r.poses A) M where
  tier i n := {v | r.Quay A n i v}
  tag := site
  width _ := 1
  width_pos _ := zero_lt_one

lemma Terrain.cap_mass {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    (D : ∀ i, Vox R p (C i)) (z : I → Badge → ℕ)
    (T : I → Terrain l y) (t : Terrain l y) (q : Gears) (A : Badges) (i : I) :
    ((Terrain.land T t z).capsule D q ⊤ A).mass i = (A.withZoom (z i)).mass := by
  simp [Station.capsule, Terrain.land, Terrain.sched, Schedule.weight, Sigils.mass_withZoom]

lemma Terrain.cap_unit {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    (D : ∀ i, Vox R p (C i)) (z : I → Badge → ℕ)
    (T : I → Terrain l y) (t : Terrain l y) (q : Gears) (A : Badges) (i : I) :
    ((Terrain.land T t z).capsule D q ⊤ A).unit i = (T i).unit q (A.withZoom (z i)) := by
  rw [Terrain.unit_withZoom]; simp [Station.capsule, Terrain.land]

namespace Spark

section Year
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {z : Badge → ℕ} {g : Gear} {b : Book g.N Badge}
  (k : Spark S D z g b) (t : Terrain l y) (q : Fuel) (A : Badges)

/-- Raw stall over the ambient wire, at physical width one. -/
def stall (site : t.poses A → M) :
    Stall g M (k.amb.v A) where
  Pose := t.poses A
  tier n := {v | t.Allows (A.withZoom z) n v ∧ v.Moored n}
  tag := site
  seed v := (k.stamp A).red (D.rect t (A.withZoom z) v)
  width := 1
  mass := (k.stamp A).factor * (A.withZoom z).mass
  unit := (k.stamp A).factor * t.unit q.gears (A.withZoom z)
  width_pos := zero_lt_one
  mass_pos := mul_pos (k.stamp A).pos (Sigils.mass_pos _)
  unit_pos := mul_pos (k.stamp A).pos (Terrain.unit_pos ..)


variable {k q A} {mask A' A'' : Badges}
variable (site : t.poses A → M) (site' : t.poses A' → M') (site'' : t.poses A'' → M'')

lemma Good.mono (s : k.Good q mask) (e : A ⊆ mask) : k.Good q A where
  shifts _ i := s.shifts _ (i.trans e)
  factor _ i := s.factor _ (i.trans e)
  epi _ i := s.epi _ (i.trans e)
  ker _ i := s.ker _ (i.trans e)
  square h i := s.square h (i.trans e)
  weaves h i := s.weaves h (i.trans e)

lemma Good.mass (s : k.Good q mask) (h : CatWords A A' A'') (hm : A'' ⊆ mask) :
    (k.stall t q A site).mass * (k.stall t q A' site').mass =
      (k.stall t q A'' site'').mass := by
  simp only [stall, s.factor _ hm, s.factor _ (h.left.trans hm),
    s.factor _ (h.right.trans hm), Sigils.mass_withZoom]
  rw [mul_mul_mul_comm]
  congr 1
  · rw [← (h.zoom_in z).eq]
    exact (Finset.prod_union (h.zoom_in z).disj).symm
  · rw [← h.eq]
    exact (Finset.prod_union h.disj).symm

lemma stall_seed_restrict (v : t.poses A'') (e : A.slots ⊆ A''.slots) :
    (k.stall t q A site).seed (v.restrict e) =
      (k.stamp A).red (D.rect t (A.withZoom z) v) := by
  simp only [stall]
  rw [t.rect_restrict]
  intro j hj
  exact Finset.mem_image_of_mem _ (Badges.mem_withZoom.mp hj).1

lemma Good.seeds (s : k.Good q mask) (h : CatWords A A' A'') (hm : A'' ⊆ mask)
    (v : t.poses A'') (e : A.slots ⊆ A''.slots) (e' : A'.slots ⊆ A''.slots) :
    g.c.Leads (g.g.rect ((k.stall t q A site).seed (v.restrict e)) ⊤)
        (k.amb.mul A A' A'') ((k.stall t q A'' site'').seed v) ∧
    g.c.Leads (g.g.rect ⊤ ((k.stall t q A' site').seed (v.restrict e')))
        (k.amb.mul A A' A'') ((k.stall t q A'' site'').seed v) := by
  rw [stall_seed_restrict, stall_seed_restrict]
  simp only [stall, Vox.rect]
  rw [← D.panelCut_merge _ _ _ _ _ (h.zoom_in z)]
  exact ⟨(s.weaves h hm).left .., (s.weaves h hm).right ..⟩

end Year

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {D : ∀ i, Vox R p (C i)} {z : I → Badge → ℕ} {g : I → Gear}
  {b : ∀ i, Book (g i).N Badge}
  (k : ∀ i, Spark S (D i) (z i) (g i) (b i))
  (U : UFrame I) (T : I → Terrain l y) (t : Terrain l y) (q : Fuel) (A : Badges)
  (site : ∀ i, (T i).poses A → M)

def crate : Crate U g M (fun i => (k i).amb.v A) :=
  ⟨fun i => (k i).stall (T i) q A (site i)⟩

/-- Authority of the ordinary generic cut: captures coupons on every tier
and has the right limiting rank. -/
structure Paid : Prop where
  vol : Tendsto (fun i => rk ((k i).seed A) / (T i).unit q.gears (A.withZoom (z i)))
    U.f (𝓝 (t.sched.harvest A))
  catches (n : ℕ) (ε : ℝ) : 0 < ε → ∀ᶠ i in U.f, ∀ v : (T i).poses A,
    (T i).Allows (A.withZoom (z i)) n v →
    gap ((D i).rect (T i) (A.withZoom (z i)) v) ((k i).seed A)
      ≤ ε * (A.withZoom (z i)).mass

def ship : Shipment g (fun i => (k i).amb.v A)
    ((Terrain.land T t z).capsule D q.gears ⊤ A) :=
  ⟨fun i => (k i).stamp A⟩


lemma ship_crate :
    (ship k T t q A).crate ((Terrain.land T t z).store A site) U =
     crate k U T q A site := by
  unfold Shipment.crate crate
  congr 1
  funext i
  unfold Shipment.stall stall
  congr 1
  · funext n
    ext v
    exact and_congr (t.land_allows ..) Iff.rfl
  · rw [Terrain.cap_mass]
    rfl
  · rw [Terrain.cap_unit]
    rfl

variable {k U T t q A} {A' A'' : Badges}
  (site' : ∀ i, (T i).poses A' → M') (site'' : ∀ i, (T i).poses A'' → M'')

lemma blendAt (s : ∀ᶠ i in U.f, (k i).Good q A'') (h : CatWords A A' A'')
    (e : A.slots ⊆ A''.slots) (e' : A'.slots ⊆ A''.slots)
    (J : M → M' → M'' → Prop)
    (j : ∀ᶠ i in U.f, ∀ v : (T i).poses A'',
      J (site i (v.restrict e)) (site' i (v.restrict e')) (site'' i v)) :
    (crate k U T q A site).BlendAt (crate k U T q A' site') (crate k U T q A'' site'')
      (fun i => (k i).amb.mul A A' A'') J where
  width := .of_forall fun _ => ⟨rfl, rfl⟩
  mass := by
    refine ⟨1, ?_⟩
    filter_upwards [s] with i si
    rw [one_mul]
    exact (si.mass (T i) (site i) (site' i) (site'' i) h le_rfl).le
  poses n := by
    refine ⟨n, ?_⟩
    filter_upwards [s,j] with i si ji v hv
    change (T i).poses A'' at v
    change (T i).Allows _ _ v ∧ _ at hv
    obtain ⟨hv,mo⟩ := hv
    refine ⟨v.restrict e, ?_, v.restrict e', ?_, ji v, ?_⟩
    · exact ⟨⟨hv.1.restrict e,
        (hv.mono (Badges.withZoom_mono h.left) le_rfl).2⟩,mo.restrict _⟩
    · exact ⟨⟨hv.1.restrict e',
        (hv.mono (Badges.withZoom_mono h.right) le_rfl).2⟩,mo.restrict _⟩
    · exact si.seeds (T i) (site i) (site' i) (site'' i) h le_rfl v _ _

lemma blend (loc : (i : I) → {Z : Finset ℕ} → (T i).venue.Pose Z → M)
    (s : ∀ᶠ i in U.f, (k i).Good q A'') (h : CatWords A A' A'')
    (e : A.slots = A''.slots) (e' : A'.slots = A''.slots) :
    (crate k U T q A (fun i => loc i)).Blend
      (crate k U T q A' (fun i => loc i)) (crate k U T q A'' (fun i => loc i))
      (fun i => (k i).amb.mul A A' A'') := by
  apply blendAt _ _ _ s h e.le e'.le
  apply Eventually.of_forall
  intro i v
  have key (Z : Finset ℕ) (hz : Z = A''.slots) :
      loc i (v.restrict hz.le) = loc i v := by
    subst Z
    rfl
  exact ⟨key _ e, key _ e'⟩

end Spark
end OAI.NumberTheory.Langlands.LatticeModifications
