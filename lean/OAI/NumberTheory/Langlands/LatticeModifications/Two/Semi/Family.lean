module

public import OAI.NumberTheory.Langlands.LatticeModifications.Two.Generate
public import OAI.NumberTheory.Langlands.LatticeModifications.IsLattice.LatticeBC

import OAI.NumberTheory.Langlands.LatticeModifications.StepBC
import OAI.Algebra.Langlands.SpanSquare
import OAI.NumberTheory.Langlands.After
import OAI.NumberTheory.Langlands.LatticeModifications.StepQuot

/-!
# Intervals in families

Dictionary between §3 models (including their lines) and modifications
of Witt lattices in a fixed interval, on perfect tests. Use frames
to keep track of the same interval over different rings.
-/

@[expose] public section
noncomputable section
open Function

namespace OAI.NumberTheory.Langlands.LatticeModifications.Two.Semi
open AG

attribute [local instance] wittPower

variable {p n i j : ℕ} [Fact p.Prime] {k : Type} [Field k]
  {A B C D : CommAlgCat.{0} k}
  {V U X Y : Type} [AddCommGroup V] [Module (WittVector p A) V]
  [AddCommGroup U] [Module (WittVector p B) U]
  [AddCommGroup X] [Module (WittVector p C) X]
  [AddCommGroup Y] [Module (WittVector p D) Y]

abbrev res (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] :
    WittVector p A →+* A :=
  WittVector.constantCoeff

/-- Rank i modification. -/
abbrev Step (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A]
    {V : Type} [AddCommGroup V] [Module (WittVector p A) V]
    (i : ℕ) (L M : Submodule (WittVector p A) V) : Prop :=
  IsModification (p : WittVector p A) (res p A) i L M

variable (p n A V) in
/-- A lattice with reduction framed. -/
structure Frame where
  top : Submodule (WittVector p A) V
  lattice : IsLattice (p : WittVector p A) n top
  red : top →ₛₗ[res p A] (Fin n → A)
  basis : IsBC red

abbrev Arrow (p : ℕ) [Fact p.Prime] {A B : Type} [CommRing A] [CommRing B] (σ : A →+* B)
    (V U : Type) [AddCommGroup V] [Module (WittVector p A) V]
    [AddCommGroup U] [Module (WittVector p B) U] :=
  V →ₛₗ[WittVector.map (p := p) σ] U

variable {σ : A →+* B}

/-- Base change. -/
structure Shift (T : Frame p n A V) (S : Frame p n B U)
    (f : Arrow p σ V U) : Prop where
  bc : IsBC f
  span : spanMap f T.top = S.top
  coord (x : T.top) (y : S.top) : f x.val = y.val → S.red y = ρ n σ (T.red x)

variable {T : Frame p n A V} {S : Frame p n B U} {R : Frame p n C X}
    {P : Frame p n D Y} {f : Arrow p σ V U}

variable [CharP k p]

namespace Frame
variable [PerfectRing A p]

section Lat
variable (T)

lemma surj : Surjective T.red := by
  let h := isBC_toChange (res p A) T.top
  intro y; obtain ⟨x, rfl⟩ := (h.compare T.basis).surjective y
  obtain ⟨v, rfl⟩ := (leg_p p A).surj_change x
  exact ⟨v, (h.compare_apply T.basis v).symm⟩

omit [CharP k p] [PerfectRing A p] in section

/-- Lattice in the interval corresponding to a plane in reduction. -/
def lat (x : Plan n i A) : Submodule (WittVector p A) V :=
  (x.kernel.comap T.red).map T.top.subtype

lemma upper (x : Plan n i A) : T.lat x ≤ T.top := by
  rintro _ ⟨v, _, rfl⟩
  exact v.2

lemma mem (x : Plan n i A) (v : T.top) :
    v.val ∈ T.lat x ↔ T.red v ∈ x.kernel := by
  refine ⟨?_, fun h => ⟨v, h, rfl⟩⟩
  rintro ⟨w, h, e⟩
  obtain rfl : w = v := Subtype.ext e
  exact h

end

lemma lat_le (x : Plan n i A) (y : Plan n j A) :
    T.lat x ≤ T.lat y ↔ x.kernel ≤ y.kernel := by
  constructor
  · intro h u hu
    obtain ⟨v, rfl⟩ := T.surj u
    exact (T.mem y v).mp (h ((T.mem x v).mpr hu))
  · exact fun h => Submodule.map_mono (Submodule.comap_mono h)

theorem inj : Injective (T.lat (i := i)) :=
  fun x y e => QuotientPoint.ext (((T.lat_le x y).mp e.le).antisymm
    ((T.lat_le y x).mp e.ge))

lemma step (x : Plan n i A) : Step p A i T.top (T.lat x) :=
  IsModification.of_surjective (leg_p p A) (T.upper x) (x.kernel.mkQ.comp T.red)
    (x.kernel.mkQ_surjective.comp T.surj)
    (fun v => (Submodule.Quotient.mk_eq_zero x.kernel).trans (T.mem x v).symm)
    x.hasRank

theorem isLattice (x : Plan n i A) : IsLattice (p : WittVector p A) n (T.lat x) :=
  (T.step x).isLattice (leg_p p A) T.lattice

theorem range_lat {L : Submodule (WittVector p A) V} :
    L ∈ Set.range (T.lat (i := i)) ↔ Step p A i T.top L := by
  refine ⟨by rintro ⟨x, rfl⟩; exact T.step x, fun h => ?_⟩
  let g := T.basis.lift (stepQuot (res p A) T.top L)
  have eq := T.basis.lift_apply (stepQuot (res p A) T.top L)
  have sg : Surjective g := by
    intro y; obtain ⟨v, rfl⟩ := surjective_stepQuot (leg_p p A) y
    exact ⟨_, eq v⟩
  let x : Plan n i A :=
    ⟨LinearMap.ker g, h.hasRank.equiv (g.quotKerEquivOfSurjective sg).symm⟩
  have c (v : T.top) : v.val ∈ T.lat x ↔ v.val ∈ L := by
    rw [T.mem]
    change T.basis.lift _ _ = 0 ↔ _
    rw [eq, stepQuot_eq_zero (leg_p p A) h.smul_mem]
  exact ⟨x, le_antisymm (fun _ a => (c ⟨_, T.upper _ a⟩).mp a)
    (fun _ a => (c ⟨_, h.le a⟩).mpr a)⟩

variable (x : Plan n i A) (y : Plan n j A)

/-- With x below y, the actual quotient of lattices identifies with
the band of planes used to define the quotient lines. -/
def band : T.lat y →ₛₗ[res p A] Band x.kernel y.kernel :=
  (Band.mk _ _).comp ((T.red.comp (Submodule.inclusion (T.upper y))).codRestrict
    y.kernel (fun v => (T.mem y _).mp v.2))

omit [CharP k p] [PerfectRing A p] in
theorem band_ker (v : T.lat y) :
    T.band x y v = 0 ↔ v.val ∈ T.lat x :=
  (Band.mk_eq _).trans (T.mem x ⟨_, T.upper _ v.2⟩).symm

theorem band_surj : Surjective (T.band x y) := by
  intro b; obtain ⟨⟨u, hu⟩, rfl⟩ := Band.surj_mk b
  obtain ⟨v, rfl⟩ := T.surj u
  exact ⟨⟨_, (T.mem y v).mpr hu⟩, rfl⟩

lemma one (x : Plan n (i + 1) A) (y : Plan n i A) :
    Step p A 1 (T.lat y) (T.lat x) ↔ x.kernel ≤ y.kernel :=
  ⟨fun h => (T.lat_le x y).mp h.le, fun h =>
    IsModification.of_surjective (leg_p p A) ((T.lat_le x y).mpr h) _
      (T.band_surj x y) (T.band_ker x y)
      (by simpa using Band.rank x.hasRank y.hasRank h)⟩

end Lat

end Frame

namespace Shift

open Algebra.Langlands

variable (h : Shift T S f)
include h

omit [CharP k p] in
lemma into (x) (hx : x ∈ T.top) : f x ∈ S.top :=
  h.span.le (mem_spanMap hx)

section
variable [PerfectRing B p]

lemma onTop : IsBC (f.restrict h.into) :=
  T.lattice.isBC_restrict h.bc (by rw [map_natCast]; exact (leg_p p B).regular) h.span

variable [PerfectRing A p]

/-- Base change for the dictionary. -/
theorem lat (x : Plan n i A) :
    spanMap f (T.lat x) = S.lat (send σ x) := by
  apply le_antisymm
  · rw [spanMap_le]
    rintro _ ⟨v, hv, rfl⟩
    refine (S.mem (send σ x) ⟨_, h.into _ v.2⟩).mpr ?_
    rw [h.coord v _ rfl]
    exact mem_spanMap hv
  · have m : Step p B i S.top (spanMap f (T.lat x)) :=
      (T.step x).baseChange (τ := σ) rfl (map_natCast _ _) _ h.onTop
    obtain ⟨y, e⟩ := S.range_lat.mpr m
    rw [← e, S.lat_le]
    change spanMap _ x.kernel ≤ y.kernel
    rw [spanMap_le]
    intro u hu
    obtain ⟨v, rfl⟩ := T.surj u
    change ρ n σ (T.red v) ∈ y.kernel
    rw [← h.coord v ⟨_, h.into _ v.2⟩ rfl, ← S.mem, e]
    exact mem_spanMap ((T.mem x v).mpr hu)

lemma intoLat (x : Plan n i A) (v) (hv : v ∈ T.lat x) : f v ∈ S.lat (send σ x) :=
  (h.lat x).le (mem_spanMap hv)

theorem onLat (x : Plan n i A) : IsBC (f.restrict (h.intoLat x)) :=
  (T.isLattice x).isBC_restrict h.bc
    (by rw [map_natCast]; exact (leg_p p B).regular) (h.lat x)

end

omit [CharP k p] in
/-- Compatibility of quotient identifications with the exact semilinear
maps used on band bundles. -/
theorem band {x : Plan n i A} {y : Plan n j A} {x' : Plan n i B} {y' : Plan n j B}
    (e : send σ x = x') (d : send σ y = y')
    (v : T.lat y) (w : S.lat y') (g : f v.val = w.val) :
    widen e d (T.band x y v) = S.band x' y' w := by
  change Band.mk _ _ _ = Band.mk _ _ _
  exact congrArg (Band.mk ..) (Subtype.ext
    (h.coord ⟨_, T.upper _ v.2⟩ ⟨_, S.upper _ w.2⟩ g).symm)

variable {τ : A →+* C} {υ : C →+* D} {g : Arrow p τ V X} {a : Arrow p υ X Y}

/-- Cocartesian property; also extends Frobenius. -/
theorem square [PerfectRing B p] (l : Shift T R g) (m : Shift R P a)
    (ω : B →+* D) (e : ω.comp σ = υ.comp τ) :
    ∃! b : Arrow p ω U Y, Shift S P b ∧ ∀ x, b (f x) = a (g x) := by
  have E : (WittVector.map (p := p) ω).comp (WittVector.map σ) =
      (WittVector.map υ).comp (WittVector.map τ) :=
    congrArg WittVector.map e
  obtain ⟨b, z⟩ := h.bc.exists_liftSquare _ g a E
  have span : spanMap b S.top = P.top := by
    rw [← h.span, spanMap_square z, l.span, m.span]
  refine ⟨b, ⟨⟨h.bc.square l.bc m.bc E z, span, ?_⟩, z⟩, ?_⟩
  · intro u
    let b' := b.restrict (fun _ hu => span.le (mem_spanMap hu))
    suffices P.red (b' u) = ρ n ω (S.red u) from fun y q =>
      (Subtype.ext q : b' u = y) ▸ this
    induction u using h.onTop.inductionOn with
    | mem x =>
      rw [h.coord x _ rfl, m.coord ⟨_, l.into _ x.2⟩ _ (z x.val).symm, l.coord x _ rfl]
      exact funext (fun _ => DFunLike.congr_fun e.symm _)
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | smul r x hx =>
      rw [map_smulₛₗ, map_smulₛₗ, hx, map_smulₛₗ, map_smulₛₗ]
      rfl

  · rintro b' ⟨_, z'⟩
    exact h.bc.ext (fun x => (z' x).trans (z x).symm)

end Shift

omit [CharP k p] in
lemma Shift.id (T : Frame p n A V) :
    Shift T T (σ := .id A) LinearMap.id :=
  ⟨IsBC.id, spanMap_id, fun x y e => by rw [← (Subtype.ext e : x = y)]; rfl⟩

theorem Shift.triangle [PerfectRing B p] (h : Shift T S f)
    {τ : A →+* C} {g : Arrow p τ V X} (l : Shift T R g)
    (ω : B →+* C) (e : ω.comp σ = τ) :
    ∃! b : Arrow p ω U X, Shift S R b ∧ ∀ x, b (f x) = g x :=
  h.square l (.id R) ω e

lemma frame_exists [PerfectRing B p] (T : Frame p n A V) (hf : IsBC f) :
    ∃ S, Shift T S f := by
  have hr : IsRegular (WittVector.map (p := p) σ p) := by
    rw [map_natCast]
    exact (leg_p p B).regular
  have lat := T.lattice.spanMap hf hr
  rw [map_natCast] at lat
  have b := T.lattice.isBC hf hr
  obtain ⟨red, z⟩ := b.exists_liftSquare (res p B) T.red (ρ n σ) rfl
  refine ⟨⟨_, lat, red, b.square T.basis (ρ_bc ..) rfl z⟩,
    hf, rfl, fun x y e => ?_⟩
  exact (Subtype.ext e : spanMapRestrict f T.top x = y) ▸ z x

/-- Thus every frame extends to each perfect test. -/
theorem push [PerfectRing B p] (T : Frame p n A V) (σ : A →+* B) :
    ∃ S : Frame p n B _, Shift T S (toChange (WittVector.map σ) V) :=
  frame_exists T (isBC_toChange ..)

/-- Over Frobenius, base change acts on planes by (relative)
Frobenius. -/
abbrev Fr (p : ℕ) [Fact p.Prime] [CharP k p] (A : CommAlgCat.{0} k)
    (V : Type) [AddCommGroup V] [Module (WittVector p A) V] :=
  Arrow p (power p A) V V

namespace Shift
variable {φ : Fr p A V} (h : Shift T T φ)
include h

theorem extend [PerfectRing B p] (j : Shift T S f) :
    ∃! ψ : Fr p B U, Shift S S ψ ∧ ∀ x, ψ (f x) = f (φ x) :=
  j.square h j (power p B) (RingHom.ext fun x => (map_pow σ x p).symm)

variable [PerfectRing A p]

theorem frob (x : Plan n i A) :
    spanMap φ (T.lat x) = T.lat ((F p).app x) :=
  h.lat x

theorem minus_iff (x : Plan n i A) (y : Plan n (i + 1) A) :
    (minus k p n i).mem (x, y) ↔
      Step p A 1 (T.lat x) (T.lat y) ∧ Step p A 1 (spanMap φ (T.lat x)) (T.lat y) := by
  erw [h.frob, T.one, T.one]
  rfl

theorem plus_iff (x : Plan n (i + 1) A) (s : Plan n i A) :
    (plus k p n (i + 1)).mem (x, s) ↔
      Step p A 1 (T.lat s) (T.lat x) ∧ Step p A 1 (T.lat s) (spanMap φ (T.lat x)) := by
  erw [h.frob, T.one, T.one]
  rfl

end Shift
end OAI.NumberTheory.Langlands.LatticeModifications.Two.Semi
