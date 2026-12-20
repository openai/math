/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Prism.Stripe
public import OAI.NumberTheory.RankCircuits.NSA.IPredTelescope
public import OAI.NumberTheory.RankCircuits.Flags.Via

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false



namespace OAI.NumberTheory.RankCircuits.Pas.Board

open NSA Growth HX HX.Obj IPred
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {S : NSA.Obj.{0}} [HIdx S]
variable {V : C.Obj}
variable {b : Board S V} {ok}

open Classical in
@[internal] def select {I : NSA.Obj} (f : S ⟶ᵢ I) (p : IPred I) : Swatch S :=
  ★(fun i => decide (p (f i)))

open Classical in
@[internal] def mark {I : NSA.Obj} (f : S ⟶ᵢ I) (x : I) : Swatch S :=
  ★(fun i => decide (f i = x))

namespace Covers
variable (h : b.Covers ok)
include h

lemma select_plus {I : NSA.Obj} (f : S ⟶ᵢ I) {p : IPred I} {x : I} (hx : x ∉ p) :
    b.mask (select f (plus x p)) = b.mask (select f p) + b.mask (mark f x) := by
  classical
  unfold mask
  rw [← h.add (h.ok_mask _) (h.ok_mask _)]
  congr 1
  standardize with hx
  ext i j
  by_cases e : i = j
  · subst j
    by_cases b : f i = x <;> simp [b,hx]
  · simp [e]

lemma detect {I : NSA.Obj.{0}} [G.Small I]
    (f : S ⟶ᵢ I) {U D : V.Sub}
    (sense : ∀ x, (b.mask (mark f x)).image U ≤ D) : U ≤ D := by
  have k := ipred_telescope
    (fun p => ((b.mask (select f p)).image U ⊔ D).dim)
    (by
      intro p x hx
      rw [h.select_plus f hx]
      refine Sub.dim_mono (sup_le ?_ le_sup_right)
      intro _ y hy
      obtain ⟨z,hz,rfl⟩ := Hom.mem_image.mp hy
      exact Sub.mem_sup.mpr ⟨_,Hom.mem_image_of_mem _ hz,
        _, sense x (Hom.mem_image_of_mem _ hz), (Hom.add_apply ..).symm⟩)
  rw [show select f fullP = iconst S (std true) by standardize; funext; simp,
    show select f emptyP = iconst S (std false) by standardize; funext; simp,
    h.mask_true,h.mask_false] at k
  rw [show Hom.image (1 : V ⟶ₕ V) U = U by ext; rw [Hom.mem_image]; simp,
    show Hom.image (0 : V ⟶ₕ V) U = ⊥ from bot_unique (by
      intro _ y hy; obtain ⟨_,_,rfl⟩ := Hom.mem_image.mp hy; simp),
    bot_sup_eq] at k
  exact sup_eq_right.mp (Sub.eq_of_le_of_dim_ge le_sup_right k).symm


lemma detect_print [Nonempty S] {f : Paint S} (pf : Printable G f)
    {X Y : V.Flag} (sense : ∀ x, G.Mod x → X.Via (b.mask (mark f x)) Y) :
    X ≤ Y := by
  let s := printGrain f pf
  have sf (i) : f i ∈ s.points :=
    mem_specks.mpr ⟨i,rfl⟩
  obtain ⟨u,e⟩ : ∃ u : S ⟶ᵢ s.index, ∀ i, f i = ival (u i) := by
    unfold Grain.index
    standardize with sf
    exact ⟨fun i => ⟨f i,sf i⟩,fun _ => rfl⟩
  intro t
  refine h.detect u fun i => ?_
  rw [show mark u i = mark f (s.weight i) by
    standardize with e
    funext
    simp_rw [e]
    simp]
  exact sense _ (Grain.weight_mod i) t


end Covers

/-- Identical upon restricting to a mask (both flags invariant
under that projection). -/
def Match (b : Board S V) (c : Swatch S) (X Y : V.Flag) :=
  X.Via (b.mask c) Y ∧ Y.Via (b.mask c) X

variable {c : Swatch S} {X Y Z W : V.Flag}

lemma Match.symm (k : b.Match c X Y) : b.Match c Y X := And.symm k

lemma Match.trans (h : b.Covers ok) (k : b.Match c X Y) (l : b.Match c Y Z) :
    b.Match c X Z := by
  have e : (b.mask c).comp (b.mask c) = b.mask c := h.mask_idem c
  exact ⟨e ▸ k.1.comp l.1, e ▸ l.2.comp k.2⟩

lemma Match.plus (k : b.Match c X Y) (l : b.Match c Z W) :
    b.Match c (X+Z) (Y+W) :=
  ⟨k.1.plus l.1,k.2.plus l.2⟩

lemma Match.shift (k : b.Match c X Y) (x mx) :
    b.Match c (X.shift x mx) (Y.shift x mx) :=
  ⟨fun _ => by rw [Flag.cut_shift,Flag.cut_shift]; exact k.1 _,
   fun _ => by rw [Flag.cut_shift,Flag.cut_shift]; exact k.2 _⟩

/-- Invariant under all color masks. -/
def Split (b : Board S V) (X : V.Flag) :=
  ∀ c, X.Via (b.mask c) X


lemma Split.match_self (k : b.Split X) (c) : b.Match c X X :=
  ⟨k c,k c⟩

lemma Split.zero (b : Board S V) : b.Split 0 := by
  intro c t
  rw [Flag.cut_zero]
  split
  · exact le_top
  · simp

lemma Split.plus (k : b.Split X) (l : b.Split Y) :
    b.Split (X+Y) := fun c => (k c).plus (l c)

omit [HIdx S] in
lemma mark_value {I : NSA.Obj} (f : S ⟶ᵢ I) (x i) :
    mark f x i = std true ↔ f i = x := by standardize; simp

lemma Striped.agree (h : b.Covers ok) {f g : Paint S}
    (k : b.Striped f X) (l : b.Striped g Y)
    (same : ∀ i, c i = std true → f i = g i) :
    b.Match c X Y :=
  ⟨k.image h l (h.ok_mask c) (fits_mask same),
    l.image h k (h.ok_mask c) (fits_mask (fun i a => (same i a).symm))⟩

lemma Striped.split (h : b.Covers ok) {f} (k : b.Striped f X) :
    b.Split X := fun _ => (k.agree h k (fun _ _ => rfl)).1

namespace Covers
variable (h : b.Covers ok) [Nonempty S] {f : Paint S}
include h

lemma patch_const (pf : Printable G f) {x : ℝˢ} (m : G.Mod x) :
    b.Match (mark f x) (b.stripe f) (V.const x m) :=
  (h.stripe pf).agree h h.stripe_const
    (fun i e => by rw [iconst_apply]; exact (mark_value ..).mp e)



lemma patch_shift (k : b.Split X) (pf : Printable G f)
    {x : ℝˢ} (m : G.Mod x) :
    b.Match (mark f x) (X + b.stripe f) (X.shift x m) := by
  rw [←Flag.plus_const]
  exact (k.match_self _).plus (h.patch_const pf m)

lemma ext_print (pf : Printable G f)
    (sense : ∀ x, G.Mod x → b.Match (mark f x) X Y) :
    X = Y :=
  le_antisymm (h.detect_print pf fun x m => (sense x m).1)
    (h.detect_print pf fun x m => (sense x m).2)

lemma add_stripe (k : b.Split X) (l : b.Split Y)
    (pf : Printable G f) :
    (X+b.stripe f)+Y = (X+Y)+b.stripe f := by
  refine h.ext_print pf fun x m => ?_
  have a := (h.patch_shift k pf m).plus (l.match_self _)
  rw [Flag.shift_add] at a
  exact a.trans h (h.patch_shift (k.plus l) pf m).symm

omit h [Nonempty S] in
lemma map_split {κH : HX.Sig G} {H : HX G κH} {U : H.Obj} (d : Board S U)
    (φ : CutMap V U)
    (ax : ∀ {c u v}, (b.mask c).image u ≤ v →
      (d.mask c).image (φ u) ≤ φ v)
    (k : b.Split X) : d.Split (φ.map X) :=
  fun _ _ => ax (k _ _)


lemma map_stripe {κH : HX.Sig G} {H : HX G κH} {U : H.Obj} {d : Board S U} {ok'}
    (i : d.Covers ok') (φ : CutMap V U)
    (ax : ∀ {c u v}, (b.mask c).image u ≤ v →
      (d.mask c).image (φ u) ≤ φ v)
    (k : b.Split X) (pf : Printable G f) :
    φ.map (X + b.stripe f) = φ.map X + d.stripe f := by
  refine i.ext_print pf fun x m => ?_
  refine Match.trans i ?_
    (i.patch_shift (map_split d φ ax k) pf m).symm
  rw [←CutMap.map_shift]
  exact ⟨fun _ => ax ((h.patch_shift k pf m).1 _),
    fun _ => ax ((h.patch_shift k pf m).2 _)⟩

end Covers
end OAI.NumberTheory.RankCircuits.Pas.Board
