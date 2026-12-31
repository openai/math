module

public import OAI.NumberTheory.Langlands.LatticeModifications.CapsuleBook
public import OAI.NumberTheory.Langlands.LatticeModifications.Tier
public import OAI.NumberTheory.Langlands.LatticeModifications.Linked
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesBook

/-!
# Pressure for a link

Book valuation on the link domain, called here `reel`.
The station is fixed; take any sky support D (typically
all allowed and moored tiers, or one such tier)
and take literally linked poses over offset mask Ω.
As usual, work where the envelope is formed.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}

namespace Station
variable (r : Station I l y) (A : Badges)

/-- Internal domain restriction to linked poses, with raw depth. -/
def cables (x z : ℕ) (w : S.clock.Panel → ℝ) (d : I → ℝ)
    (Ω : Set (Offset S.n F)) : Set (Σ i, r.poses A i) :=
  {p | p.2.Linked x z w (d p.1) Ω}

variable {U : UFrame I} (v : Viewport U)
  (D : Set (U.Sky (r.poses A))) (x z : ℕ) (w : S.clock.Panel → ℝ)
  (t : ℝ) (Ω : Set (Offset S.n F))

/-- Cable domain in the sky at depth `t` relative to viewport width. -/
def inlet : Set (U.Sky (r.poses A)) :=
  D ∩ U.sees (r.cables A x z w (fun i => v.width i * t) Ω)

variable {r A x z w Ω} {Ω' : Set (Offset S.n F)} {d d' : I → ℝ}

lemma mem_cables {P} :
    P ∈ r.cables A x z w d Ω ↔ P.2.Linked x z w (d P.1) Ω := Iff.rfl

lemma cables_mono (h : Ω ⊆ Ω') :
    r.cables A x z w d Ω ⊆ r.cables A x z w d Ω' :=
  fun _ hp => (mem_cables.mp hp).mono h

lemma cables_down (hw : S.clock.Native p ((y x).order false) w) (h : d' ≤ d) :
    r.cables A x z w d Ω ⊆ r.cables A x z w d' Ω :=
  fun _ hp => (mem_cables.mp hp).down (h _) hw

@[simp]
lemma cables_empty : r.cables A x z w d ∅ = ∅ := by
  ext; simp [mem_cables, Venue.Pose.linked_empty]

lemma cables_union :
    r.cables A x z w d (Ω ∪ Ω') = r.cables A x z w d Ω ∪ r.cables A x z w d Ω' := by
  ext; simp [mem_cables, Venue.Pose.linked_union]

variable {v D t} {D' : Set (U.Sky (r.poses A))} {t' : ℝ}

lemma inlet_mono (h : D ⊆ D') (g : Ω ⊆ Ω') :
    r.inlet A v D x z w t Ω ⊆ r.inlet A v D' x z w t Ω' :=
  Set.inter_subset_inter h (U.sees_mono (cables_mono g))

lemma inlet_down (hw : S.clock.Native p ((y x).order false) w) (le : t' ≤ t) :
    r.inlet A v D x z w t Ω ⊆ r.inlet A v D x z w t' Ω :=
  Set.inter_subset_inter .rfl <| U.sees_mono <| cables_down hw
    (fun _ => mul_le_mul_of_nonneg_left le (v.width_pos _).le)

lemma isOpen_link_inlet (h : IsOpen D) : IsOpen (r.inlet A v D x z w t Ω) :=
  h.inter (U.isClopen_sees _).isOpen

lemma inlet_sub : r.inlet A v D x z w t Ω ⊆ D := Set.inter_subset_left

lemma inlet_union :
    r.inlet A v D x z w t (Ω ∪ Ω') =
    r.inlet A v D x z w t Ω ∪ r.inlet A v D x z w t Ω' := by
  simp only [inlet,cables_union,U.sees_union,Set.inter_union_distrib_left]

@[simp]
lemma inlet_empty : r.inlet A v D x z w t ∅ = ∅ := by
  simp [inlet]

end Station

namespace Capsule

variable [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [Serre.Available.{0}]
variable {r : Station I l y} {A : Badges} {U : UFrame I}
  (c : Capsule C (r.poses A)) (hc : c.Valid U) (v : Viewport U)
  (D : Set (U.Sky (r.poses A))) (x z : ℕ) (w : S.clock.Panel → ℝ)
  (t : ℝ) (Ω : Set (Offset S.n F)) (a : ℝ)

/-- Link envelope at relative cost a (use when formed).
For aperture j at depth t use a = j*t. -/
def reel :=
  (c.book hc v).book.surface.env (r.inlet A v D x z w t Ω) (fun _ => a)

/-- The link envelope is formed. -/
def HasReel : Prop :=
  (c.book hc v).book.surface.Forms (c.reel hc v D x z w t Ω a)
    (r.inlet A v D x z w t Ω) (fun _ => a)

variable {c hc v D x z w t Ω a}
  {D' : Set (U.Sky (r.poses A))} {Ω' : Set (Offset S.n F)} {a' : ℝ}

lemma hasReel (h : (c.book hc v).book.surface.Rich D) (o : IsOpen D) :
    c.HasReel hc v D x z w t Ω a :=
  h Station.inlet_sub (Soft.const (Station.isOpen_link_inlet o) _)

namespace HasReel

lemma forms (h : c.HasReel hc v D x z w t Ω a) :
    (c.book hc v).book.surface.Forms (c.reel hc v D x z w t Ω a)
      (r.inlet A v D x z w t Ω) (fun _ => a) := h

lemma down (h : c.HasReel hc v D x z w t Ω a) (le : a' ≤ a) :
    c.HasReel hc v D x z w t Ω a' := by
  have k := h.forms.lower (sub_nonneg.mpr le)
  rw [sub_sub_cancel] at k
  exact Surface.forms_env ⟨_,k⟩

lemma lower_reel (h : c.HasReel hc v D x z w t Ω a) {s : ℝ} (hs : 0 ≤ s) :
    lower s (c.reel hc v D x z w t Ω a) = c.reel hc v D x z w t Ω (a-s) :=
  (h.forms.lower hs).env.symm

lemma mono (h : c.HasReel hc v D x z w t Ω a) (k : c.HasReel hc v D' x z w t Ω' a')
    (sub : D ⊆ D') (sub' : Ω ⊆ Ω') (le : a ≤ a') :
    c.reel hc v D x z w t Ω a ≤ c.reel hc v D' x z w t Ω' a' :=
  h.forms.le ((k.forms.covers.subdomain (Station.inlet_mono sub sub')).down (fun _ _ => le))

lemma union (h : c.HasReel hc v D x z w t Ω a) (k : c.HasReel hc v D x z w t Ω' a) :
    c.HasReel hc v D x z w t (Ω ∪ Ω') a := by
  refine Surface.forms_env ?_
  rw [Station.inlet_union]
  exact ⟨_,h.forms.union k.forms⟩

lemma reel_union (h : c.HasReel hc v D x z w t Ω a) (k : c.HasReel hc v D x z w t Ω' a) :
    c.reel hc v D x z w t (Ω ∪ Ω') a =
      c.reel hc v D x z w t Ω a ⊔ c.reel hc v D x z w t Ω' a := by
  rw [reel,Station.inlet_union]
  exact (h.forms.union k.forms).env

end HasReel

end Capsule
end OAI.NumberTheory.Langlands.LatticeModifications
