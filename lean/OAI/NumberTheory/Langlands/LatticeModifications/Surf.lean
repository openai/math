module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Root
public import OAI.NumberTheory.Langlands.LatticeModifications.Rise
public import OAI.NumberTheory.Langlands.LatticeModifications.Linked

/-!
# Carrying the depth of an anchored tube along near poses and offsets
Contact through a given depth guarantees that the two strings have
exactly the same balls at that depth. For tube families assembled from
balls, this gives transfer of the clipped depth. The link label rule
then gives a one-sided comparison even with plaques shifted and enlarged.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Set

namespace Wall

open MulOpposite
variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}

/-- Hereditary tube membership. A positive-depth position guarantees membership
through all shallower positive depths for every string at that position. -/
def Scene.Mist (C : Scene S F) (W : ℝ → Set C.Strings) : Prop :=
  ∀ ⦃d e : ℝ⦄ ⦃x y : C.Strings⦄, 0 < d → d ≤ e →
    C.Near (.const d) x y → y ∈ W e → x ∈ W d

lemma Scene.Mist.anti {W} (h : C.Mist W) : AntitoneOn W (Ioi 0) :=
  fun _ hd _ _ le _ hx => h hd le (.refl _ _) hx

/-- Criterion when each level is covered by balls with centers valid at all
shallower positive depths. -/
lemma Scene.Mist.of {W}
    (cover : ∀ {e y}, 0 < e → y ∈ W e → ∃ z, C.Near (.const e) y z ∧
      ∀ d ∈ Ioc (0 : ℝ) e, ∀ x, C.Near (.const d) x z → x ∈ W d) :
    C.Mist W := by
  intro d e x y hd le n hy
  have he := hd.trans_le le
  obtain ⟨z, ny, Hz⟩ := cover he hy
  exact Hz d ⟨hd, le⟩ x (n.trans (ny.mono (fun _ _ => le)))

variable {L : Type*} [MulAction R.JAllᵐᵒᵖ L] (Z : Set L)

/-- Nearness through depth `d` guarantees transfer of the shallower
part of the lens reading. -/
lemma Scene.Mist.lens_ge {W} (h : C.Mist W) {d} {x y} (n : C.Near (.const d) x y) (D) (l) :
    min d (lens W Z D y l) ≤ lens W Z D x l := by
  by_contra! lt
  obtain ⟨hd, hy⟩ := lt_min_iff.mp lt
  obtain ⟨e, he, le, j, hz, hw⟩ := lens_lt_witness lens_nonneg hy
  let r := min d e
  have hr : lens W Z D x l < r := lt_min hd he
  have pos : 0 < r := lens_nonneg.trans_lt hr
  have hop : j⁻¹ • x ∈ W r :=
    h pos (min_le_right ..) ((n.smul j⁻¹).mono (fun _ _ => min_le_left ..)) hw
  exact hr.not_ge (le_lens pos ((min_le_right ..).trans le) j hz hop)

lemma Scene.Mist.lens_eq {W} (h : C.Mist W) {d} {x y} (n : C.Near (.const d) x y) (D) (l) :
    min d (lens W Z D x l) = min d (lens W Z D y l) :=
  le_antisymm (le_min (min_le_left ..) (h.lens_ge Z n.symm D l))
    (le_min (min_le_left ..) (h.lens_ge Z n D l))

end Wall

open Wall FieldSetup MGL

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

variable {g : Rise l Unit} {z : g.Tags} {s a : S.FanMap}
  {w : S.clock.Panel → ℝ} {θ : ℝ}

/-- Box speed condition entails nearness in the scene. -/
lemma Rise.near_of_contact
    (low : ∀ i, θ ≤ ((g.y ()).arr false).boxSpeed p w i)
    {x y : (g.quake z ()).String false} {t} (ht : 0 ≤ t)
    (h : (g.quake z ()).Contact w t x y) :
    (g.scene g.base z).Near (.const (θ * t)) (fun _ => x) (fun _ => y) :=
  fun _ => Tags.String.Box.mono h l.field.depth_anti fun i =>
    mul_le_mul_of_nonneg_right (low i) ht

/-- The toll transfers when the offset acts by sliding one fan map into the other.
No depth is lost up through the depth backed by contact. -/
lemma FieldSetup.FanMap.Slides.ferry [HaveLocale]
    {f} (h : s.Slides a f)
    {W} (m : (g.scene g.base z).Mist W)
    (low : ∀ i, θ ≤ ((g.y ()).arr false).boxSpeed p w i)
    {x y : (g.quake z ()).Pair} {t} (ht : 0 ≤ t) (link : x.Link y w t f) (D) :
    min (θ * t) (s.toll l W D (fun _ => x.string false) x.label) ≤
      a.toll l W D (fun _ => y.string false) y.label := by
  obtain ⟨e, n⟩ := Scope.Quake.Pair.link_iff.mp link
  rw [e]
  let := (l.setting Unit).action
  have near := Rise.near_of_contact low ht n
  exact (m.lens_ge (s.rootLabels l) near.symm D (fun _ => x.label)).trans
    (h.toll_le l W D _ _)

end OAI.NumberTheory.Langlands.LatticeModifications
