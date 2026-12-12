module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformMotion
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformTube

/-!
# Uniformity over all points

Fix a motion and varying coefficient orders. On models, consider the
condition that over each geometric point of interest (here: over a
fixed-by-action strict center downstairs), the tube cohomology action
in a given degree is unipotent. The exponent and the scope in the
motion filter must be uniform, around the entire model.

We formulate this, introduce test objects, and give relative consequences
for proper maps, for use in our local uniformization argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform

open CategoryTheory Limits AlgebraicGeometry Filter

variable {B X Y Z T : Scheme.{0}}

structure Setup (B : Scheme.{0}) where
  G : Type
  lim : Filter G
  σ : G → (B ⟶ B)
  motion : Motion lim σ
  n : G → ℕ
  nz (g) : NeZero (n g)

attribute [instance] Setup.nz

namespace Setup
variable (S : Setup B)

abbrev act (p : X ⟶ B) := S.motion.act p

/-- Geometric points above a strict center, with base image fixed by motion. -/
structure Focus (p : X ⟶ B) (g : S.G) (x : X.GeomPt) : Prop where
  center : IsStrictCenter (p x.center)
  fixed : x.hom ≫ p ≫ S.σ g = x.hom ≫ p

def Bound (p : X ⟶ B) (g : S.G) (r k : ℕ) : Prop :=
  ∀ x, S.Focus p g x → At (S.n g) r k (S.act p g) x

def NiceDegree (p : X ⟶ B) (r : ℕ) : Prop :=
  ∃ k, ∀ᶠ g in S.lim, S.Bound p g r k

def Works (r : ℕ) : Prop :=
  ∀ {X : Scheme} (p : X ⟶ B) [IsFP p], S.NiceDegree p r

def Low (r : ℕ) : Prop :=
  ∀ j < r, S.Works j

/-- Action on this model fixes maps that are fixed downstairs. -/
def Stable (p : X ⟶ B) (g : S.G) : Prop :=
  ∀ {Z : Scheme} (a : Z ⟶ X), a ≫ p ≫ S.σ g = a ≫ p → a ≫ S.act p g = a

lemma eventually_stable (p : X ⟶ B) [IsFP p] :
    ∀ᶠ g in S.lim, S.Stable p g := S.motion.fixed p

variable {S} {p : X ⟶ B} {g : S.G} {r k l : ℕ} {x : X.GeomPt}

lemma focus_push (f : Y ⟶ X) (y : Y.GeomPt) :
    S.Focus p g (y.push f) ↔ S.Focus (f ≫ p) g y := by
  refine ⟨fun h => ⟨h.center,?_⟩, fun h => ⟨h.center,?_⟩⟩ <;>
    simpa only [OverPoint.push, Category.assoc] using h.fixed

lemma push_focus (f : Y ⟶ X) {y : Y.GeomPt} (h : S.Focus (f ≫ p) g y) :
    S.Focus p g (y.push f) := (focus_push f y).mpr h

lemma Stable.focus (h : S.Stable p g) (hx : S.Focus p g x) :
    x.push (S.act p g) = x :=
  congrArg (OverPoint.mk x.idx) (h x.hom hx.fixed)

lemma Bound.mono (h : S.Bound p g r k) (e : k ≤ l) : S.Bound p g r l :=
  fun x hx => (h x hx).mono e

lemma _root_.OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.finite_bound
    {I : Type*} [Finite I] {G : Type*} {l : Filter G} {P : I → ℕ → G → Prop}
    (h : ∀ i, ∃ k, ∀ᶠ g in l, P i k g) :
    ∃ k, ∀ᶠ g in l, ∀ i, ∃ m ≤ k, P i m g := by
  let := Fintype.ofFinite I
  choose m hm using h
  exact ⟨Finset.univ.sup m, (eventually_all.mpr hm).mono fun _ a i =>
    ⟨m i, Finset.le_sup (Finset.mem_univ i), a i⟩⟩

def Below (p : X ⟶ B) (g : S.G) (r k : ℕ) : Prop :=
  ∀ j < r, S.Bound p g j k

lemma below (h : ∀ j < r, S.NiceDegree p j) :
    ∃ k, ∀ᶠ g in S.lim, Below p g r k := by
  obtain ⟨k,hk⟩ := finite_bound (P := fun (i : Fin r) k g => S.Bound p g i k)
    (fun i => h i i.isLt)
  exact ⟨k,hk.mono fun g a j e =>
    let ⟨_,hm,hh⟩ := a ⟨j,e⟩
    hh.mono hm⟩

lemma Low.below (h : S.Low r) (p : X ⟶ B) [IsFP p] :
    ∃ k, ∀ᶠ g in S.lim, Below p g r k :=
  Setup.below (fun j e => h j e p)

lemma NiceDegree.pull [IsFP p] (h : S.NiceDegree p r)
    (f : Y ⟶ X) [IsFP (f ≫ p)] [StrictUniqueLift f] :
    S.NiceDegree (f ≫ p) r := by
  obtain ⟨k,h⟩ := h
  refine ⟨k,?_⟩
  filter_upwards [h, S.motion.comm (f ≫ p) p f rfl] with g a b
  intro y hy e
  exact (at_iff b rfl e).mpr (a _ (push_focus f hy)) e

variable (S)

structure Probe (p : X ⟶ B) (g : S.G) (x : X.GeomPt) : Prop where
  focus : S.Focus p g x
  push : x.push (S.act p g) = x

variable {S}

abbrev Probe.τ (c : S.Probe p g x) : x.loc ⟶ x.loc :=
  x.mapLocTo _ x c.push

@[reassoc]
lemma Probe.comm (c : S.Probe p g x) :
    c.τ ≫ x.locMap = x.locMap ≫ S.act p g := x.mapLocTo_locMap ..

lemma Probe.val (c : S.Probe p g x) :
    x.locPt.hom ≫ c.τ = x.locPt.hom := by
  have h : x.locPt.push c.τ = x.locPt := x.push_mapLocTo ..
  exact (OverPoint.mk.inj h).2 |> eq_of_heq

structure Rel (c : S.Probe p g x) (f : Y ⟶ X) where
  obj : Scheme.{0}
  a : obj ⟶ Y
  b : obj ⟶ x.loc
  pb : IsPullback a b f x.locMap
  τ : obj ⟶ obj
  ca : τ ≫ a = a ≫ S.act (f ≫ p) g
  cb : τ ≫ b = b ≫ c.τ

attribute [reassoc] Rel.ca Rel.cb

def Probe.rel (c : S.Probe p g x) {f : Y ⟶ X}
    (h : S.act (f ≫ p) g ≫ f = f ≫ S.act p g) :
    Rel c f where
  obj := pullback f x.locMap
  a := pullback.fst _ _
  b := pullback.snd _ _
  pb := .of_hasPullback ..
  τ := pullback.lift (pullback.fst _ _ ≫ _) (pullback.snd _ _ ≫ c.τ)
    (by rw [Category.assoc, h, pullback.condition_assoc, Category.assoc, c.comm])
  ca := pullback.lift_fst ..
  cb := pullback.lift_snd ..

namespace Rel

variable {c : S.Probe p g x} {f : Y ⟶ X} (R : Rel c f)

instance : StrictUniqueLift R.a := StrictUniqueLift.base_change R.pb.flip

def d : pullback f x.hom ⟶ R.obj :=
  R.pb.lift (pullback.fst _ _) (pullback.snd _ _ ≫ x.locPt.hom)
    (by rw [Category.assoc, OverPoint.locPt_locMap, pullback.condition])

@[reassoc (attr := simp)] lemma da :
    R.d ≫ R.a = pullback.fst f x.hom := R.pb.lift_fst ..

@[reassoc (attr := simp)] lemma db :
    R.d ≫ R.b = pullback.snd _ _ ≫ x.locPt.hom := R.pb.lift_snd ..

lemma sq :
    IsPullback R.d (pullback.snd _ _) R.b x.locPt.hom :=
  .of_right (by rw [da, OverPoint.locPt_locMap]; exact .of_hasPullback ..)
    R.db R.pb

include c
variable {i : ℤ}
lemma fix_fst :
    pullback.fst f x.hom ≫ (f ≫ p) ≫ S.σ g = pullback.fst f x.hom ≫ (f ≫ p) := by
  rw [Category.assoc, pullback.condition_assoc, c.focus.fixed, pullback.condition_assoc]

lemma focus_fst (z : (pullback f x.hom).GeomPt) :
    S.Focus (f ≫ p) g (z.push (pullback.fst _ _)) := by
  refine ⟨?_,?_⟩
  · change IsStrictCenter ((f ≫ p) (pullback.fst f x.hom z.center))
    rw [← Scheme.Hom.comp_apply, pullback.condition_assoc,
      Scheme.Hom.comp_apply, Subsingleton.elim (pullback.snd f x.hom z.center) default]
    exact c.focus.center
  · change (_ ≫ _) ≫ _ = (_ ≫ _) ≫ _
    rw [Category.assoc, fix_fst (c := c), Category.assoc]

variable [IsProper f]

lemma fiber (hs : S.Stable (f ≫ p) g) :
    Fiber R.τ R.d := by
  refine ⟨⟨_, _, _, _, _, default,
    MorphismProperty.of_isPullback (P := @IsProper) R.pb inferInstance,
    R.sq, isStrictCenter_field _, x.strict_loc⟩, R.pb.hom_ext ?_ ?_⟩
  · rw [Category.assoc, ca, da_assoc, da]
    exact hs _ (fix_fst (c := c))
  · rw [Category.assoc, cb, db_assoc, c.val, db]

lemma at_fst (hs : S.Stable (f ≫ p) g) (z : (pullback f x.hom).GeomPt) :
    At (S.n g) i k R.τ (z.push R.d) ↔
      At (S.n g) i k (S.act (f ≫ p) g) (z.push (pullback.fst _ _)) :=
  at_iff R.ca (by rw [← z.push_comp, da])
    (by rw [← z.push_comp, (R.fiber hs).eq])

lemma bound_d (hs : S.Stable (f ≫ p) g) (h : S.Bound (f ≫ p) g r k)
    (z : (pullback f x.hom).GeomPt) :
    At (S.n g) r k R.τ (z.push R.d) :=
  (R.at_fst hs z).mpr (h _ (focus_fst (c := c) z))

variable [EtProperBaseChange.{1}] [EtLocalBC.{0}]

lemma good (hs : S.Stable (f ≫ p) g) (h : Below (f ≫ p) g (r+1) k) :
    Good (S.n g) r (k + r*k) R.τ :=
  (R.fiber hs).good (fun j hj => R.bound_d hs (h j (by omega)))

lemma good_fin (hs : S.Stable (f ≫ p) g) (h : Below (f ≫ p) g r k)
    (i : ℤ) (hi : i < r) :
    Good (S.n g) i (k + r*k) R.τ := by
  by_cases e : i < 0
  · intro z
    exact (((Et.coeff_isGE _ _).Rsections).H i e).allEq ..
  · obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp e)
    exact (R.good (r := j) hs (fun j' e' => h j' (by omega))).mono
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)

end Rel

/-- At this action and degree, a bound on the *image* under pull to tubes. -/
def ImageAt (p : X ⟶ B) (f : Y ⟶ X) (g : S.G) (r k : ℕ) (y : Y.GeomPt) : Prop :=
  ∀ ⦃x⦄ (c : S.Probe p g x) (e : y.push f = x) v,
    pull (S.n g) r (y.mapLocTo f x e) (tdif (pull _ _ c.τ) k v) = 0

def ImageBound (p : X ⟶ B) (f : Y ⟶ X) (g : S.G) (r k : ℕ) : Prop :=
  ∀ y, ImageAt p f g r k y

variable {f : Y ⟶ X} {y : Y.GeomPt}

lemma ImageAt.mono (h : ImageAt p f g r k y) (e : k ≤ l) :
    ImageAt p f g r l y := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le e
  intro x c E v
  rw [Nat.add_comm, tdif_add]
  exact h c E _

lemma image_of_source (hs : S.Stable (f ≫ p) g)
    (hc : S.act (f ≫ p) g ≫ f = f ≫ S.act p g)
    (h : S.Bound (f ≫ p) g r k) :
    ImageBound p f g r k := by
  intro y x c e v
  have hy : S.Focus (f ≫ p) g y := (focus_push ..).mp (by rw [e]; exact c.focus)
  have he := hs.focus hy
  rw [tdif_nat _ (pull_comm (loc_comm hc e he c.push))]
  exact h y hy he _

lemma ImageBound.pre (h : ImageBound p f g r k) (a : Z ⟶ Y) :
    ImageBound p (a ≫ f) g r k := by
  intro z x c e v
  have e' : (z.push a).push f = x := by rwa [← OverPoint.push_comp]
  rw [← z.mapLocTo_comp a f _ x rfl e', pull_comp, h _ c e', map_zero]

lemma image_at_of_lift (a : Z ⟶ Y) [StrictUniqueLift a] (z : Z.GeomPt)
    (he : z.push a = y)
    (h : ImageAt p (a ≫ f) g r k z) : ImageAt p f g r k y := by
  intro x c e v
  apply (mapLoc_bij he).1
  rw [← pull_comp, OverPoint.mapLocTo_comp, h c, map_zero]

lemma image_at_of_open (U : Y.Opens) (hy : y.center ∈ U)
    (h : ImageBound p (U.ι ≫ f) g r k) : ImageAt p f g r k y := by
  have e : Set.range y.hom ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨w,rfl⟩
    rwa [Subsingleton.elim w default]
  let z : y.Lift U.ι := ⟨_, IsOpenImmersion.lift_fac U.ι y.hom e⟩
  exact image_at_of_lift _ _ z.push_up (h _)

variable (S) in
def NiceMap (p : X ⟶ B) (f : Y ⟶ X) (r : ℕ) : Prop :=
  ∃ k, ∀ᶠ g in S.lim, ImageBound p f g r k

lemma NiceMap.pre (h : S.NiceMap p f r) (a : Z ⟶ Y) :
    S.NiceMap p (a ≫ f) r :=
  h.imp fun _ hk => hk.mono fun _ e => e.pre a

lemma NiceDegree.map [IsFP p] [IsFP (f ≫ p)] (h : S.NiceDegree (f ≫ p) r) :
    S.NiceMap p f r := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,?_⟩
  filter_upwards [hk,S.eventually_stable (f ≫ p), S.motion.comm (f ≫ p) p f rfl]
    with g hg hs hc using image_of_source hs hc hg

lemma NiceMap.local_source [CompactSpace Y]
    (h : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧ S.NiceMap p (U.ι ≫ f) r) :
    S.NiceMap p f r := by
  choose U hu h using h
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun y => (U y : Set Y))
    (fun _ => (U _).isOpen) (fun y _ => Set.mem_iUnion.mpr ⟨y,hu y⟩)
  obtain ⟨k,hk⟩ := finite_bound
    (P := fun (i : s) k g => ImageBound p ((U i).ι ≫ f) g r k)
    (fun i => h i)
  refine ⟨k,hk.mono fun g hg y => ?_⟩
  obtain ⟨i,hi,hiy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y.center))
  obtain ⟨_,em,hm⟩ := hg ⟨i,hi⟩
  exact (image_at_of_open (U i) hiy hm).mono em

lemma NiceMap.id (h : S.NiceMap p (𝟙 X) r) : S.NiceDegree p r := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,hk.mono fun g hg x hx e v => ?_⟩
  simpa only [OverPoint.mapLocTo_id, pull_id] using hg x ⟨hx,e⟩ (by simp) v

namespace Rel

variable {c : S.Probe p g x} (R : Rel c f)

/-- Pull to a tube higher up the proper map. -/
lemma image_tube (h : ImageBound p f g r k)
    (z : R.obj.GeomPt)
    (hfocus : S.Focus p g ((z.push R.b).push x.locMap))
    (hz : (z.push R.b).push c.τ = z.push R.b) (v) :
    pull (S.n g) r (z.locMap ≫ R.b) (tdif (pull _ _ c.τ) k v) = 0 := by
  let w := z.push R.b
  let c' : S.Probe p g (w.push x.locMap) := ⟨hfocus,fixed c.comm hz rfl⟩
  have ef : (z.push R.a).push f = w.push x.locMap := by
    rw [← z.push_comp, R.pb.w, z.push_comp]
  let u := w.mapLocTo c.τ w hz
  have comm₁ : u ≫ w.locMap = w.locMap ≫ c.τ := w.mapLocTo_locMap ..
  let ρ := w.mapLocTo x.locMap _ rfl
  have comm₂ : u ≫ ρ = ρ ≫ c'.τ := loc_comm c.comm rfl hz c'.push
  obtain ⟨v',hv⟩ := (mapLoc_bij (x := w) (f := x.locMap) rfl).2
    (pull (S.n g) r w.locMap v)
  let u' := z.mapLocTo R.b w rfl
  have e : u' ≫ ρ = z.mapLocTo R.a _ rfl ≫ (z.push R.a).mapLocTo f _ ef := by
    dsimp only [u',ρ]
    rw [OverPoint.mapLocTo_comp, OverPoint.mapLocTo_comp]
    congr 1
    exact R.pb.w.symm
  have eb : u' ≫ w.locMap = z.locMap ≫ R.b := z.mapLocTo_locMap ..
  rw [← eb, pull_comp, tdif_nat _ (pull_comm comm₁), ← hv]
  rw [← tdif_nat _ (pull_comm comm₂), ← pull_comp, e, pull_comp, h _ c' ef, map_zero]

variable [EtProperBaseChange.{1}] [EtLocalBC.{0}]

lemma image [IsProper f] (hs : S.Stable (f ≫ p) g)
    (hb : Below (f ≫ p) g r k) (h : ImageBound p f g r l) (v) :
    pull (S.n g) r R.b (tdif (pull _ _ c.τ) (l + r*k) v) = 0 := by
  rw [tdif_add, tdif_nat _ (pull_comm R.cb)]
  have hf := R.fiber hs
  apply hf.joint_kernel (fun j hj => R.bound_d hs (hb j hj))
  intro z
  rw [← pull_comp]
  apply R.image_tube h
  · rw [← OverPoint.push_comp, ← R.pb.w, OverPoint.push_comp, ← z.push_comp, R.da]
    exact push_focus f (focus_fst (c := c) z)
  · exact fixed R.cb (by rw [← z.push_comp, hf.eq]) rfl

end Rel

lemma works_of_affine [IsAffine B]
    (h : ∀ {Z : Scheme} [IsAffine Z] (q : Z ⟶ B) [IsFP q], S.NiceDegree q r) :
    S.Works r := by
  intro X p hp
  have := (quasiCompact_iff_compactSpace p).mp inferInstance
  apply NiceMap.id
  apply NiceMap.local_source
  intro x
  obtain ⟨U,hU,hx,-⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  have : IsAffine U.toScheme := hU
  have : IsFP (U.ι ≫ p) := .mk
  refine ⟨U, hx, ?_⟩
  rw [Category.comp_id]
  exact (h _).map

variable [EtProperBaseChange.{1}] [EtLocalBC.{0}]

lemma global [IsProper p] (hs : S.Stable p g)
    (h : Below p g (r+1) k)
    (x : B.GeomPt) (hx : S.Focus (𝟙 B) g x) :
    Good (S.n g) r (k + r*k) (S.act p g) := by
  let d := pullback.fst p x.hom
  have sq := IsPullback.of_hasPullback p x.hom
  have fix : d ≫ p ≫ S.σ g = d ≫ p := by
    rw [← Category.assoc, sq.w, Category.assoc,
      show x.hom ≫ S.σ g = x.hom by simpa using hx.fixed]
  have hf : Fiber (S.act p g) d :=
    ⟨⟨_, _, _, _, _, default, inferInstance, sq,
      isStrictCenter_field _, hx.center⟩, hs d fix⟩
  refine hf.good fun j hj z => h j (by omega) _ ⟨?_,?_⟩
  · change IsStrictCenter ((d ≫ p) z.center)
    rw [sq.w, Scheme.Hom.comp_apply, Subsingleton.elim (pullback.snd p x.hom z.center) default]
    exact hx.center
  · change (_ ≫ _) ≫ _ = (_ ≫ _) ≫ _
    rw [Category.assoc, fix, Category.assoc]

lemma global_uniform [IsProper p] [IsFP p] (h : S.Low (r+1))
    (x : B.GeomPt) (hx : ∀ᶠ g in S.lim, S.Focus (𝟙 B) g x) :
    ∃ k, ∀ᶠ g in S.lim, Good (S.n g) r k (S.act p g) := by
  obtain ⟨k,hk⟩ := h.below p
  refine ⟨k + r*k, ?_⟩
  filter_upwards [S.eventually_stable p,hk,hx] with g hs hg h' using global hs hg x h'

end Setup

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform
