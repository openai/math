module

public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainWax
public import OAI.NumberTheory.Langlands.LatticeModifications.Quote
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Mesh
import OAI.NumberTheory.Langlands.LatticeModifications.Gather
import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-!
# Mesh of lease jets

Tensor estimate on deep fees in one-slot poses.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.KH
open Filter Terrain Supply
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} [GenericKit.{0}]
    (o : Outpost B) {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
    {a b w : Sigils}

def loom (o : Outpost B) (S : FieldSetup F) (a b w) :
    Mor (o.bundle S a ⊗ₒ o.bundle S b) (o.bundle S w) :=
  (o.cast.mul ..).hom ≫ₐ o.cast.map ((B.lib S).mul a b w)

lemma loom_iso (cat : CatWords a b w) : (loom o S a b w).IsIso :=
  (IsoA.hom_isIso _).seq (o.cast.map_isIso (B.rep.lib_mul_isIso _ cat))

abbrev knit (a b w : Sigils) (s : o.Cuts S a) (t : o.Cuts S b) : o.Cuts S w :=
  mesh (loom o S a b w) s t

lemma pair_loom (s : o.Cuts S a) (t : o.Cuts S b) (w : Sigils) :
    o.sys.map ((B.lib S).mul a b w) (o.sys.ten.rect s t) =
      ((gen o.C).map (loom o S a b w)).push (s.tensor t) := by
  change ((gen _).map _).push (o.fiber.wireSys.ten.rect _ _) = _
  erw [TFun.wireSys_rect]
  change Mor.push _ ((aid _ ≫ₐ (gen _).map _).push _) = _
  rw [loom,AF.map_seq,Mor.aid_seq,Mor.seq_push]
  rfl


variable [VelocityKit.{0}]
    {I : Type} {U : UFrame I} {j : ℕ} (T : I → Terrain l y) (t : Terrain l y)
    (z : I → Badge → ℕ) (f : Fleck (fun i => (T i).venue) j)

private lemma fray (cat : CatWords a b w)
    (ja : j ∈ a.forget.slots) (jb : j ∈ b.forget.slots) (i : I) (d : ℝ) :
    let gifts := fun a => (waxRecord o (T i) f.blot (f.center i) a).offers d
    ∀ c ∈ gifts w, ∃ s ∈ gifts a, ∃ r ∈ gifts b,
      c = ((gen o.C).map (loom o S a b w)).push (s.tensor r) := by
  rintro gifts _ ⟨P,⟨zone,width⟩,rfl⟩
  have piece (a : Sigils) (sa : a ⊆ w) (ja : j ∈ a.forget.slots) :
      o.vox.rect (T i) a P ∈ gifts a := by
    have sub : a.forget.slots ⊆ w.forget.slots :=
      Finset.image_subset_image (Finset.image_subset_image sa)
    exact ⟨P.restrict sub, ⟨(Fleck.restrict_iff _ sub ja).mpr zone,
      fun _ h => width _ (sa h)⟩,
      rect_restrict _ _ _ _ sub (fun _ h => Finset.mem_image_of_mem _
        (Finset.mem_image_of_mem _ h))⟩
  exact ⟨_,piece a cat.left ja,_,piece b cat.right jb,
    (rect_mul cat _ P).trans (pair_loom ..)⟩


variable {A L W : Badges}

local notation:max "lot" A:arg => Tender.lot A z
local notation "cap[" A "]" => cap o T t z A
local notation "job[" A "]" => Lease.job (lease o T t z A f)

private lemma quotes (A) (i : I) (d : ℝ) :
    job[A].box i d = (waxRecord o (T i) f.blot (f.center i) (lot A i)).offers d :=
  congrArg (PointBill.offers · d) (annuity_eq o T t z A f i)

private lemma fees (cat : CatWords A L W) (i) :
    job[W].mass i = job[A].mass i * job[L].mass i := by
  change cap[W].mass _ = cap[A].mass _ * cap[L].mass _
  rw [prize_mass,prize_mass,prize_mass]
  exact Tender.Pools.price_pair i cat

private lemma limit (h : cap[A].Valid U) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in U.f, ∀ d, ∀ s ∈ job[A].box i d,
      rk s ≤ r * job[A].mass i := by
  obtain ⟨r,b⟩ := h.cut_le
  refine ⟨max r 1,zero_lt_one.trans_le (le_max_right ..),?_⟩
  filter_upwards [b]
  rintro i h d _ ⟨x,-,rfl⟩
  exact (h x).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (cap[A].mass_pos i).le)


lemma mesh_strong (cat : CatWords A L W)
    (ja : j ∈ A.slots) (jb : j ∈ L.slots)
    (v : cap[A].Valid U) (v' : cap[L].Valid U)
    {a b} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {x y} (sx : job[A].Strong U a x) (sy : job[L].Strong U b y) :
    job[W].Strong U (a+b) (fun i => knit o (lot A i) (lot L i) (lot W i) (x i) (y i)) := by
  obtain ⟨r,hr,lim⟩ := limit o T t z f v
  obtain ⟨r',hr',lim'⟩ := limit o T t z f v'
  intro ε hε
  filter_upwards [lim,lim',sx _ (div_pos (half_pos hε) hr'),sy _ (div_pos (half_pos hε) hr)]
    with i h h' p q
  filter_upwards [eventually_gt_atTop 0,p,q] with d hd pd qd
  have ok := Tender.Pools.aligned (z := z) i cat
  have l := fray o T f ok (by simpa only [Tender.lot,Badges.forget_withZoom])
    (by simpa only [Tender.lot,Badges.forget_withZoom]) i d
  dsimp only at l
  rw [← quotes o T t z f, ← quotes o T t z f, ← quotes o T t z f] at l
  intro c hc
  obtain ⟨s,hs,m,hm,rfl⟩ := l c hc
  apply (invoice_mesh (loom_iso o ok) s (x i) m (y i)
    (mul_nonneg ha hd.le) (mul_nonneg hb hd.le) (add_mul _ _ _).symm).trans

  rw [fees o T t z f cat i]
  refine (add_le_add
    (mul_le_mul (pd _ hs) (h' _ _ hm) ((len _).nonneg _) ((gap_nonneg ..).trans (pd _ hs)))
    (mul_le_mul (qd _ hm) (h _ _ hs) ((len _).nonneg _) ((gap_nonneg ..).trans (qd _ hm)))).trans_eq ?_
  field_simp
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.KH
