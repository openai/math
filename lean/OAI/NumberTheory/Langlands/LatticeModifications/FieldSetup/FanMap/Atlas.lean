module

public import OAI.NumberTheory.Langlands.Plaque.Geo.Cartogram
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.UnramWeight
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Compass
import OAI.NumberTheory.Langlands.Patch
import OAI.NumberTheory.Langlands.GeoOne
import OAI.NumberTheory.Langlands.Plaque.Geo.Cartogram.Trim
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic

/-!
# Absolute framed plaques
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Set

open MGL Plaque.Geo

variable {F : Type} [Field F] [NumberField F]

/-- A cartogram recorded in the common, donor-independent coordinates.
Each footprint comes with its base label: this data matters when using
the map for a **framed** center. -/
structure FanMap (S : FieldSetup F) where
  n : ℕ
  base : Fin n → AutoSpace S.n F
  mask : Fin n → Jordan (Offset.Haar S.n F S.b)
  reads (i) : InjOn (Offset.tube (base i))
    (closure (mask i : Set _) ×ˢ S.b)
  apart : Pairwise (fun i j => Disjoint
    (Offset.tube (base i) '' ((mask i : Set _) ×ˢ S.b))
    (Offset.tube (base j) '' ((mask j : Set _) ×ˢ S.b)))

namespace FanMap

variable {S : FieldSetup F} {p : Nat.Primes} (s : S.FanMap) (l : S.Scope p)

def land : Set (AutoSpace S.n F) :=
  ⋃ i, Offset.tube (s.base i) '' ((s.mask i : Set _) ×ˢ S.b)

def front : Set (AutoSpace S.n F) :=
  ⋃ i, (fun g : Offset S.n F => (Offset.adel g)⁻¹ • s.base i) '' s.mask i

def Sub (t : S.FanMap) : Prop := s.front ⊆ t.front

def Slides (t : S.FanMap) (g : Offset S.n F) : Prop :=
  MapsTo ((Offset.adel g)⁻¹ • ·) s.front t.front

def foot (i : Fin s.n) : l.geometry.Foot := ⟨s.base i, s.mask i⟩

variable [HaveLocale]

private def combine (f : l.geometry.Frame) : Offset S.n F × MGL S.n (Adele F) :=
  (f.1, insertPrime (l.localize f.2.1) * (f.2.2 : awayK S.n F p S.b).val)

omit [HaveLocale] in
private lemma factor (d) :
    letI := l.action
    l.geometry.view d = Offset.tube d ∘ combine l := by
  let := l.action
  funext ⟨g,j,v⟩
  change (v : awayK S.n F p S.b).val⁻¹ • (insertPrime (l.localize j))⁻¹ •
    (Offset.adel g)⁻¹ • d = (Offset.adel g *
      (insertPrime (l.localize j) * (v : awayK S.n F p S.b).val))⁻¹ • d
  simp only [mul_inv_rev,mul_smul]

private lemma combine_image (u : Set (Offset S.n F)) :
    combine l '' (u ×ˢ ((l.unitK : Set l.J) ×ˢ univ)) = u ×ˢ S.b := by
  ext ⟨g,k⟩
  constructor
  · rintro ⟨⟨g,j,v⟩,⟨hg,hj,-⟩,e⟩
    rw [← e]
    exact ⟨hg, S.b.mul_mem (l.insert_mem _ hj)
      (v : awayK S.n F p S.b).property.1⟩
  · rintro ⟨hg,hk⟩
    obtain ⟨j,hj,v,e⟩ := l.level_factor hk
    exact ⟨(g,j,v),⟨hg,hj,trivial⟩, Prod.ext rfl e.symm⟩

private lemma combine_injective : Function.Injective (combine l) := by
  rintro ⟨g,j,(v : awayK S.n F p S.b)⟩ ⟨h,k,(w : awayK S.n F p S.b)⟩ e
  have e₀ : g = h := congrArg Prod.fst e
  have e₁ : insertPrime (l.localize j) * v.val = insertPrime (l.localize k) * w.val :=
    congrArg Prod.snd e
  have p₁ := congrArg (primePart p) e₁
  have pv : primePart p v.val = 1 := v.property.2
  have pw : primePart p w.val = 1 := w.property.2
  simp only [map_mul, primePart_insertPrime,pv,pw,mul_one] at p₁
  have e₂ := l.localize_homeo.injective p₁
  subst h k
  have : v = w := Subtype.ext (mul_left_cancel e₁)
  rw [this]

lemma tube_eq (a : l.geometry.Foot) :
    letI := l.action
    a.tube l.unitK = Offset.tube a.base '' ((a.mask : Set _) ×ˢ S.b) := by
  let := l.action
  rw [Foot.tube, factor, image_comp, combine_image]

lemma reads_iff (a : l.geometry.Foot) :
    letI := l.action
    a.Reads l.unitK ↔ InjOn (Offset.tube a.base)
      (closure (a.mask : Set _) ×ˢ S.b) := by
  let := l.action
  rw [Foot.Reads, factor, ← combine_image l]
  constructor
  · rintro h _ ⟨_,ha,rfl⟩ _ ⟨_,hb,rfl⟩ e
    exact congrArg _ (h ha hb e)
  · exact fun h _ ha _ hb e => combine_injective l (h ⟨_,ha,rfl⟩ ⟨_,hb,rfl⟩ e)

/-- Read in local coordinates. -/
def cart : letI := l.action; l.geometry.Cartogram l.unitK :=
  letI := l.action
  ⟨s.n, s.foot l, fun i => (reads_iff l _).mpr (s.reads i),
    fun i j ne => by
      dsimp only
      rw [tube_eq l,tube_eq l]
      exact s.apart ne⟩

theorem cart_land : letI := l.action; (s.cart l).land = s.land :=
  letI := l.action
  iUnion_congr (fun i => tube_eq l (s.foot l i))

theorem cart_front : letI := l.action; (s.cart l).front = s.front := rfl

/-- Record in global coordinates; inverse to cart. -/
def ofCart : letI := l.action; l.geometry.Cartogram l.unitK → S.FanMap :=
  letI := l.action
  fun a =>
  ⟨a.n, fun i => (a.foot i).base, fun i => (a.foot i).mask,
    fun i => (reads_iff l _).mp (a.reads i),
    fun i j ne => by
      have h := a.apart ne
      dsimp only at h
      rw [tube_eq l,tube_eq l] at h
      exact h⟩

@[simp]
theorem ofCart_cart : ofCart l (s.cart l) = s := rfl

theorem cart_ofCart :
    letI := l.action
    ∀ a, (ofCart l a).cart l = a := fun _ => rfl

section
include l

theorem land_unram : S.UnramSmall s.land := by
  let := l.action
  rw [← s.cart_land l, ← l.smallUnram_iff]
  exact ⟨(l.geometry_OK.matches.small _).mpr
    ((s.cart l).small_land l.geometry_OK l.unitK_co),
    (s.cart l).fixed_land l.geometry_OK⟩

theorem exists_of_unram {u} (hu : S.UnramSmall u) : ∃ a : S.FanMap, a.land = u := by
  let := l.action
  obtain ⟨h,hf⟩ := (l.smallUnram_iff u).mpr hu
  obtain ⟨a,e⟩ := Cartogram.exists_of_small l.geometry_OK l.unitK_co
    ((l.geometry_OK.matches.small _).mp h) hf
  exact ⟨ofCart l a, (cart_land (ofCart l a) l).symm.trans e⟩

theorem cut {u} (hu : S.UnramSmall u) :
    ∃ a : S.FanMap, a.Sub s ∧ a.land = s.land ∩ u := by
  let := l.action
  obtain ⟨h,hf⟩ := (l.smallUnram_iff u).mpr hu
  obtain ⟨a,ha,e⟩ := (s.cart l).cut l.geometry_OK l.unitK_co
    ((l.geometry_OK.matches.small _).mp h).toLarge hf
  refine ⟨ofCart l a,ha,?_⟩
  rw [← cart_land _ l, ← s.cart_land l]
  exact e

theorem exists_translate (g : Offset S.n F) :
    ∃ a : S.FanMap, a.Slides s g ∧ s.Slides a g⁻¹ := by
  let := l.action
  obtain ⟨a,h₁,h₂⟩ := (s.cart l).exists_translate l.geometry_OK g
  exact ⟨ofCart l a,h₁,h₂⟩

open Filter in
theorem eventually_part (Ω : Jordan (Offset.Haar S.n F S.b)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r : Finpartition Ω in atBot, ∀ m ∈ r.parts,
      ∃ a : S.FanMap,
        (markMeasure S.n F).real s.land < (markMeasure S.n F).real a.land + ε ∧
        ∀ g ∈ closure (m : Set _), a.Slides s g := by
  let := l.action
  apply ((s.cart l).eventually_part l.geometry_OK l.unitK_co Ω he).mono
  intro r hr m hm
  obtain ⟨a,e,h⟩ := hr m hm
  refine ⟨ofCart l a, ?_, h⟩
  rw [← s.cart_land l, ← (ofCart l a).cart_land l]
  exact e

/-- Reading on actual labels (the unary compass). -/
def bearing (c : (l.setting Unit).Compass) (d : AutoSpace S.n F) : l.J :=
  letI := (l.setting Unit).action
  c.aim ((l.setting Unit).plaques.diagram (fun _ => d)) ()

/-- The compass reads the frames throughout the map. This definition
doesn't require locale; under locale it's just cartogram reading. -/
def Aligned (c : (l.setting Unit).Compass) : Prop :=
  letI := l.action
  ∀ d j, (j ∈ l.unitK ∧ ∃ x ∈ s.front, l.geometry.Blur (MulOpposite.op j • x) d) →
    bearing l c d = j

lemma aligned_iff (c : (l.setting Unit).Compass) :
    letI := l.action
    s.Aligned l c ↔ (s.cart l).Reads (bearing l c) := Iff.rfl

theorem exists_aligned (h : (l.setting Unit).Portrait) :
    ∃ c : (l.setting Unit).Compass, s.Aligned l c := by
  let := l.action
  obtain ⟨c,hc⟩ := Wall.Setting.Compass.patch l.geometry_OK h
    (fun _ a => a ()) (fun _ _ _ => rfl)
    (fun _ _ hu => l.geometry_OK.one_large.mpr ((l.geometry_OK.matches.large _).mpr hu))
    (fun _ => s.cart l)
  exact ⟨c,fun d j v => hc () (fun _ => d) j v⟩

end

variable {s l} {c : (l.setting Unit).Compass}

lemma Aligned.front (h : s.Aligned l c) {d} (hd : d ∈ s.front) : bearing l c d = 1 := by
  let := l.action
  exact h _ _ ((s.cart l).at_front l.geometry_OK hd)

omit [HaveLocale] in
lemma Aligned.sub (h : s.Aligned l c) {a : S.FanMap} (i : a.Sub s) : a.Aligned l c := by
  rintro d j ⟨hj,x,hx,v⟩
  exact h d j ⟨hj,x,i hx,v⟩

lemma Slides.land (l : S.Scope p) {a : S.FanMap} {g} (h : s.Slides a g) :
    MapsTo ((Offset.adel g)⁻¹ • ·) s.land a.land := by
  let := l.action
  rw [← s.cart_land l, ← a.cart_land l]
  exact Cartogram.Slides.land l.geometry_OK h

lemma Slides.bearing {a : S.FanMap} {g} (h : s.Slides a g) (h₁ : s.Aligned l c)
    {c' : (l.setting Unit).Compass} (h₂ : a.Aligned l c') {d} (hd : d ∈ s.land) :
    bearing l c d = bearing l c' ((Offset.adel g)⁻¹ • d) := by
  let := l.action
  rw [← s.cart_land l] at hd
  exact Cartogram.Slides.reads l.geometry_OK
    (show (s.cart l).Slides (a.cart l) g from h) h₁ h₂ hd

lemma Sub.land (l : S.Scope p) {a : S.FanMap} (h : s.Sub a) : s.land ⊆ a.land := by
  let := l.action
  rw [← s.cart_land l, ← a.cart_land l]
  exact Cartogram.Sub.land h

lemma Slides.le (l : S.Scope p) {a : S.FanMap} {g} (h : s.Slides a g) :
    (markMeasure S.n F).real s.land ≤ (markMeasure S.n F).real a.land := by
  let := l.action
  rw [← s.cart_land l, ← a.cart_land l]
  exact Cartogram.Slides.le l.geometry_OK l.unitK_co h

lemma foot_reads (s : S.FanMap) (l : S.Scope p) (i : Fin s.n) :
    letI := l.action; (s.foot l i).Reads l.unitK :=
  letI := l.action
  (s.cart l).reads i

end FanMap

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
