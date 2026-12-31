module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Garnish
import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Coverage

/-!
# Intrinsic saturation criterion at a unary appointment

A unary interface independent of banner explanations, even independent
of width rates (apart from a district, specifying what counts as a point).
This is the LUB criterion in asymptotic rank. It identifies the occupied
(year-glyphwise) portrait through all its point jobs.

Upon authenticity issuance, we use also *generation* by prescribed
finite stamp joins, see `Theatre.Horoscope`. There, more generally, one can express
the Saturates criterion on a shared Wire.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector


open Filter Supply KH Filigree
open scoped _root_.Topology Ac
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [Serre.Available.{0}] [VelocityKit.{0}] {B : Backdrop} {o : Outpost B}
  {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I} {g : Rise l Unit}

variable (d : Deck U) (t : Terrain l y) (j : ℕ) (a : District g)
    (z : ℚ) (w : I → Sigils)

def AtJob (k : ∀ i, o.Cuts S (w i)) : Prop :=
  ∃ s, Well a s ∧ WaxYears d (fun _ => t) (s.fleck (fun _ => t) j) z k

def AtOrBelow (_ : Deck U) (t : Terrain l y) (w : I → Sigils) (u v : ∀ i, o.Cuts S (w i)) : Prop :=
  Tendsto (fun i => gap (u i) (v i) / t.unit B.gears (w i)) U.f (𝓝 0)

structure StampSat (v : ∀ i, o.Cuts S (w i)) : Prop where
  upper : ∀ k, AtJob d t j a z w k → AtOrBelow d t w k v
  least : ∀ u, (∀ k, AtJob d t j a z w k → AtOrBelow d t w k u) → AtOrBelow d t w v u

variable {d t j a z w} {u v : ∀ i, o.Cuts S (w i)}

omit [Serre.Available] in
lemma StampSat.unique (h : StampSat d t j a z w u) (k : StampSat d t j a z w v) :
    Tendsto (fun i => rdist (u i) (v i) / t.unit B.gears (w i)) U.f (𝓝 0) := by
  simp only [rdist,add_div]
  rw [← add_zero 0]
  exact Tendsto.add (h.least _ k.upper) (k.least _ h.upper)

lemma Garnish.saturated {f : Face} {r : Ribbon o S} {q : ℚ} (h : Garnish d t f j a q r)
    {x A n} (tn : Tier d f 3 x A n) (live : XP.Live f q x z) (zp : 0 < z) :
    StampSat d t j a z (glyph d A) (fun i => r z (glyph d A i)) := by
  constructor
  · rintro k ⟨s,well,wax⟩
    exact (h.earns tn live zp).upper _ well k wax
  · intro u ok
    obtain ⟨v,s,esc⟩ := h.escort
    rw [←esc.visit]
    refine tendsto_order.2 ⟨fun _ neg => .of_forall fun _ =>
      neg.trans_le (div_nonneg (gap_nonneg ..) (Terrain.unit_pos ..).le), ?_⟩
    intro ε ep
    obtain ⟨L,hi⟩ := esc.cover live zp tn _ (half_pos (half_pos ep))
    have t' : AtOrBelow d t (glyph d A) (fun i => v.ink L z (glyph d A i)) u :=
      tended_by _ (fun _ => Terrain.unit_pos ..) (fun m =>
        ok (fun i => v.stamp m z (glyph d A i)) ⟨_,esc.lights m,esc.wax live zp tn m⟩)
    filter_upwards [hi,Tendsto.eventually_le_const (half_pos (half_pos ep)) t'] with i g gi
    refine lt_of_le_of_lt ?_ (half_lt_self ep)
    rw [div_le_iff₀ (Terrain.unit_pos ..)] at gi ⊢
    refine (gap_triangle ..).trans ((add_le_add g gi).trans ?_)
    rw [←add_mul,add_halves]

end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
