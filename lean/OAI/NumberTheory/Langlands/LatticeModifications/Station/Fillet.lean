module

public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Bowl
public import OAI.NumberTheory.Langlands.LatticeModifications.Vocalist.Notch
public import OAI.NumberTheory.Langlands.LatticeModifications.Drum.DrumRank

/-!
# Generic cube estimate without extras

The join over offsets achieves the predicted cost, through windows of
any thickness, while a single generic cut covers all offsets at once.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Station
open Filter Seed

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type u} {U : UFrame I} [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
variable {K : LabelKit} {R : RateAtlas K}
  {D : ∀ i, Vox R p (C i)}
  {f : Fleet R p} {r : Station I l y} {d : Drum S I} {A : Badges}
variable {δ : ℝ} (T : Settings U f r A δ)
local notation "Q" => f.gears S.chassis

omit [GenericKit] in
lemma facets_eq (q : Gears) (i) :
    r.facets q A i = ∏ b : A, r.bead q i b :=
  (Finset.prod_attach A (r.bead q i)).symm

omit [GenericKit] in
lemma bead_pos (q : Gears) (i b) : 0 < r.bead q i b :=
  ArchGrid.factor_pos _ _ _ (Chip.side_pos ..)

namespace Settings

open CategoryTheory.Langlands

variable (i : I)
open scoped Classical

abbrev Rows := ∀ b, ↥(T.ω i b)

abbrev read (z : T.Rows i) (b : Badge) :=
  if h : b ∈ A then (z ⟨b,h⟩).val else 1

def grid := Finset.univ.image (T.read i)

lemma mem : ∀ᶠ i in U.f, ∀ g ∈ T.grid i, ∀ b ∈ A,
    g b ∈ (S.chartAt (r.x b).style).cube (r.sideLen i b) := by
  filter_upwards [T.good 0] with i hi g hg b hb
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hg
  rw [read,dite_eq_left hb]
  exact (hi ⟨b,hb⟩).mem _ (z _).2

lemma count : ∃ k : ℝ, ∀ᶠ i in U.f, (T.grid i).card ≤ k * r.facets Q A i := by
  refine ⟨∏ b, T.k b,?_⟩
  filter_upwards [T.good 0] with i hi
  unfold grid
  refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
  simp only [Rows,Finset.card_univ,Fintype.card_pi,Fintype.card_coe,Nat.cast_prod]
  rw [facets_eq,← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun b _ => (hi b).size)

variable (P : Reserve)
local notation "cap" => r.capsule D Q P A

private lemma panel (x : r.poses A i) (g) :
    (cap).cut i {x with offset := g} =
      (D i).weave.weave (r.hooks R P A i)
        (fun b => r.prong A (D i) P i x b (g b)) :=
  r.cut_chip ..

private lemma mass : (cap).mass i = ∏ b : A, r.glint P i b :=
  (r.quota_eq ..).symm

private lemma cash (v : ℝ) :
    v ^ A.card * r.cashbox Q A (cap) i =
      ∏ b : A, v * r.bead Q i b * r.glint P i b := by
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_coe,
    cashbox,mass, facets_eq]
  ring

variable [VelocityKit.{0}] [BT.AptAPI.{0}]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]

lemma panel_cost (rig : f.Rigorous) (hD : ∀ i, f.has (D i)) (n : ℕ) :
    ∀ᶠ i in U.f, ∀ x : r.poses A i, x.Tier n →
      Fills (fun g : T.grid i => (cap).cut i {x with offset := g.1})
        ((1 - δ) * r.cashbox Q A (cap) i) ∧
      ∃ z, r.Sheen A Q (cap) i x δ z := by
  choose v hv eq using fun i => rig.member (hD i)
  let E := fun j => (v j).vox
  have eq' : E = D := funext eq
  subst D
  filter_upwards [T.good n] with i hi x hx
  let p := r.hooks R P A i
  let row := r.prong A (E i) P i x
  let := (hv i).scalar
  have hr := (hv i).toValid.rkFor
  let c := r.capsule E Q P A
  have hb b := (hi b).both _ (hD i) P x hx
  have h0 := (cashbox_pos r Q A c i).le
  constructor
  · let price (b : A) := (1 - T.ε) * r.bead Q i b * r.glint P i b
    have full : Fills (fun z : T.Rows i => (E i).weave.weave p
        (fun b => row b (z b).val)) (∏ b : A, price b) := by
      refine weave_fills (v i).rep ((hv i).vocal.length _) p
        (fun b (a : T.ω i b) => row b a.val) price (fun b => (hb b).1) ?_

      exact fun b => mul_pos (mul_pos (sub_pos.mpr T.lt) (bead_pos ..)) (TrimBits.quota_pos ..)
    have fibers : Fills (fun g : T.grid i => c.cut i {x with offset := g.1})
        ((1 - T.ε)^A.card * r.cashbox Q A c i) := by
      rw [cash]
      refine full.of_hits fun z => ?_
      refine ⟨⟨T.read i z,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,?_⟩
      refine (panel i P _ _).trans (congrArg ((E i).weave.weave p) (funext fun b => ?_))
      simp [read,b.property,row]
    intro H hH
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right T.under h0) hH.le).trans (fibers H hH)
  · choose z sz cz using fun b => (hb b).2
    refine ⟨(E i).weave.weave p z,?_,?_⟩
    · refine (hr.weave.weave p z).le.trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right T.over h0)
      rw [cash]
      exact Finset.prod_le_prod₀ (fun _ _ => rk_nonneg _) (fun b _ => sz b)
    · intro g hg
      refine le_trans ?_ (mul_le_mul_of_nonneg_right T.total (c.mass_pos i).le)
      rw [panel,mass,← Fintype.card_coe]
      exact (hv i).toValid.notch p T.pos.le
        (fun b => (hr.chip_le ..).trans (TrimBits.lot_le ..))
        (fun b => cz b _ (hg b b.2))

end Settings

end OAI.NumberTheory.Langlands.LatticeModifications.Station
