module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Shears
public import OAI.NumberTheory.Langlands.LatticeModifications.Crochet.Motet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Klavier

/-! # The study's horizontal target, dyed at a Crown and passed to the kitchen -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

open Filter _root_.Topology Wall FieldSetup Pie

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {I : Type} (s : Study l I)

open AG Crochet
variable {D : Diadem (g s)} (X : D.Rig)

def value : (S.clock.Panel → ℝ) →ₗ[ℝ] X.Chord :=
  X.farm.hrz.comp (deskPanel s).symm.toLinearMap

abbrev targetH : X.Chord := value s X (target s)

set_option backward.isDefEq.respectTransparency.types false in
def chunk : ((M s).Atom → ℝ) →ₗ[ℝ] X.Chord :=
  (value s X).comp (tally (chair s))

lemma chime_target (k : Crown D) {Y : D.Rig} (a : X.Arrow Y) :
    a.chime (targetH s X) = targetH s Y :=
  k.epoch.armed.pull_hrz a _

set_option backward.isDefEq.respectTransparency.types false in
lemma blend_eq {χ c ε} (h : Sewn s χ c ε) :
    ∑ b, c.m b • chunk s X (χ b) = value s X (notch s c.y) := by
  simp only [← map_smul, ← map_sum]
  rw [h.mix.blend]
  rfl

lemma width_valid :
    ((g s).shape (g s).base).ValidWidth ((deskPanel s).symm (target s)) :=
  fun _ => prism s

lemma touch (k : Crown D) : Nonempty X.Fingers := by
  have hh : 0 < (k.crop X).gross (X.farm.hrz (fun _ => 1)) := by
    rw [k.gross_hrz]
    exact Shape.volume_pos _ fun _ => zero_lt_one
  cases isEmpty_or_nonempty (k.crop X).ι with
  | inl _ => simp [Farm.Crop.gross] at hh
  | inr h =>
    obtain ⟨i⟩ := h
    exact ⟨(k.crop X).row i⟩

lemma ordinary_g : (g s).Ordinary := fun _ => s.ordinary

lemma dyed (k : Crown D) : k.on X := k.ordinary (ordinary_g s) X

variable (k : Crown D)

lemma ribbon_value (w) :
    k.price X (dyed s X k) ((g s).ribbon false () w) = value s X w := by
  rw [Crown.price, Rise.Dye.price_def, (k.valid X _).zero (ordinary_g s)]
  rw [LinearMap.zero_apply, map_zero, add_zero]
  apply congrArg
  funext j
  rw [Rise.width_apply, Rise.sumPair_apply, Pi.add_apply, Rise.ribbon_apply, Rise.ribbon_apply]
  simp only [and_true, Bool.false_eq_true, ↓reduceIte, add_zero]
  rfl

lemma target_cost : k.price X (dyed s X k) (scarlet s) = targetH s X :=
  ribbon_value s X k _

include k in
lemma value_weak {w} (h : (g s).Prism () false w) :
    value s X w ∈ X.farm.special.gd.weak := by
  rw [← ribbon_value s X k]
  exact (k.valid X _).weak_ribbon _ _ _ h

set_option backward.isDefEq.respectTransparency.types false in
include k in
lemma tilt_room {χ c ε} (h : Sewn s χ c ε) :
    let L := ∑ b, c.m b • chunk s X (χ b)
    targetH s X - L ∈ X.farm.special.gd.weak ∧
    L - (1-ε) • targetH s X ∈ X.farm.special.gd.weak := by
  rw [blend_eq s X h]
  dsimp only [targetH]
  constructor
  · rw [← map_sub]
    exact value_weak s X k h.loose
  · rw [← map_smul, ← map_sub]
    exact value_weak s X k h.warm

variable {s X k} {b D' : ℕ} {u : Album X.farm (M s) b}

lemma chair_eq (h : Motet k (dyed s X k) D' u) (m) :
    u.horiz m = value s X (chair s m) := by
  refine Marks.casesAtom _ m ?_ (by intro h; cases h)
  rintro ⟨d,hd⟩
  have e : d = false := Finset.mem_singleton.mp hd
  subst d
  intro i w
  rw [h.horiz]
  let w₀ := ((g s).shape (g s).base).deskMask () ((s.shape.profile false).seat w)
  change (k.dye X (dyed s X k)).strip (g s).base w₀ =
    X.farm.hrz ((deskPanel s).symm (deskPanel s w₀))
  rw [Rise.Dye.strip_base, LinearEquiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency.types false in
lemma tally_eq (h : Motet k (dyed s X k) D' u) (z) :
    tally u.horiz z = chunk s X z := by
  rw [chunk, LinearMap.comp_apply, tally_apply, tally_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, chair_eq h]

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff
