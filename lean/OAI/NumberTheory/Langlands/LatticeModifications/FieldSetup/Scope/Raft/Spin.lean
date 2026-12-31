module

public import OAI.NumberTheory.Langlands.LatticeModifications.SailGust
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.BeatLang

/-!
# Normalized two-block Lang equation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft

open Wall Gale _root_.OAI.NumberTheory.Langlands.Witt Escape
open Rig (WI WR dep iDep Band voice)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} (a : l.Raft) (z : S.Timbre p) (Q : Osc l.field)

open scoped AtSea

abbrev inwind (J : Rows l Q.MF) (r : l.Tack) :=
  gust Q r.twist (J r.aft)

/-- Right multiplier attached to a seam. -/
def right (G : Rows l Q.WB) (r : l.Tack) :=
  a.oak z Q r (a.lo r) * inc Q (G r) * (a.oak z Q r (a.lo r))⁻¹

def spun (G : Rows l Q.WB) (J : Rows l Q.MF) (r : l.Tack) :=
  inwind Q J r * a.right z Q G r

/-- J matches across the seams G. -/
def Spin (G : Rows l Q.WB) (J : Rows l Q.MF) :=
  ∀ r, J r = a.spun z Q G J r

lemma spent (G : Rows l Q.WB) (J : Rows l Q.MF) (r : l.Tack) :
    a.spun z Q G J r = inwind Q J r * a.oak z Q r (a.lo r) *
      inc Q (G r) * (a.oak z Q r (a.lo r))⁻¹ := by
  simp only [spun, right, mul_assoc]

variable {a z Q} {Q' : Osc l.field} {G : Rows l Q.WB} {J J' : Rows l Q.MF}

lemma Spin.seams (h : a.Spin z Q G J) :
    a.Seams (a.sea z Q) (a.seaPlank z Q) J G := by
  refine ⟨rfl, a.seaPlank_zero .., a.seaPlank_succ _ _, ?_⟩
  intro r
  rw [h r, spent, inv_mul_cancel_right, inwind, gust_twist a z]; rfl

lemma spun_map (f : Q.Hom Q') (r) :
    Gauge.map f.mf (a.spun z Q G J r) =
    a.spun z Q' (rows f.wb G) (rows f.mf J) r := by
  simp only [spun, right, inwind, map_mul, map_inv, oak_map, inc_map, gust_map]

lemma Spin.map (h : a.Spin z Q G J) (f : Q.Hom Q') :
    a.Spin z Q' (rows f.wb G) (rows f.mf J) :=
  fun r => (congrArg (Gauge.map f.mf) (h r)).trans (spun_map f r)

section

private def pack {B : Type} [CommRing B] (J : Rows l B) (i : Bool) :=
  Gauge.gatherParts (fun e => J ⟨e, i⟩)

private lemma pack_inj : Function.Injective (pack : Rows l Q.MF → _) := by
  intro x y h
  funext ⟨e, i⟩
  simpa [pack, Gauge.portion_gather] using congrArg (Gauge.portion e) (congrFun h i)

private lemma pack_pair (x y : S.MG Q.MF) :
    ∃ J : Rows l Q.MF, pack J true = x ∧ pack J false = y :=
  ⟨fun r => Gauge.portion r.e (if r.i then x else y), rfl, rfl⟩

private lemma pack_beat {s} :
    (∀ r, (J r).Beat (J' r) s) ↔ ∀ i, (pack J i).Beat (pack J' i) s := by
  simp only [Gauge.beat_portions (x := pack J _)]
  simp only [pack, Gauge.portion_gather]
  exact ⟨fun h _ _ => h _, fun h _ => h _ _⟩

local notation "φ" => Tags.F (a.sea z Q)
local notation "C" => pack (a.right z Q G)

private lemma pack_true :
    pack (a.spun z Q G J) true = φ (pack J false) * C true := by
  apply Gauge.portion_ext; intro e
  simp only [pack, Gauge.portion_gather, spun, inwind, map_mul]
  rw [gust_twist a z]
  rfl

private lemma pack_false :
    pack (a.spun z Q G J) false = pack J true * C false := by
  apply Gauge.portion_ext; intro e
  simp [pack, Gauge.portion_gather, spun, inwind, Tack.twist, gust_zero, Tack.aft]

private lemma pack_spin :
    a.Spin z Q G J ↔
    pack J true = φ (pack J false) * C true ∧
    pack J false = φ (pack J false) * (C true * C false) := by
  rw [Spin, ← funext_iff, ← pack_inj.eq_iff, funext_iff, Bool.forall_bool,
    pack_true, pack_false, ← mul_assoc]
  exact ⟨fun ⟨x, y⟩ => ⟨y, (by rwa [← y])⟩, fun ⟨y, x⟩ => ⟨(by rwa [y]), y⟩⟩

theorem spin_solve {s} (hs : 0 < s)
    (near : ∀ r, (J r).Beat (a.spun z Q G J r) s) :
    ∃ J' : Rows l Q.MF, a.Spin z Q G J' ∧ ∀ r, (J r).Beat (J' r) s := by
  have sn := pack_beat.mp near false
  have sp := pack_beat.mp near true
  rw [pack_false] at sn
  rw [pack_true] at sp
  have h : (pack J false).Beat (φ (pack J false) * (C true * C false)) s := by
    rw [← mul_assoc]; exact sn.trans (sp.mul_right _)
  obtain ⟨y, ⟨b, e⟩, _⟩ := (a.scene z).beat_solve () hs h
  obtain ⟨J', ep, en⟩ := pack_pair (φ y * C true) y
  refine ⟨J', pack_spin.mpr (by rw [ep, en]; exact ⟨rfl, e⟩), pack_beat.mpr ?_⟩
  rintro (_|_)
  · exact en.symm ▸ b
  · rw [ep]
    refine sp.trans (((a.scene z).beat_F () b hs).mono ?_ |>.mul_right _)
    exact le_mul_of_one_le_left hs.le (by exact_mod_cast p.prop.pos)

theorem Spin.rigid (h : a.Spin z Q G J) (h' : a.Spin z Q G J')
    {s} (hs : 0 < s) (near : ∀ r, (J r).Beat (J' r) s) :
    J = J' := by
  obtain ⟨ep, en⟩ := pack_spin.mp h
  obtain ⟨ep', en'⟩ := pack_spin.mp h'
  have b : (pack J false).Beat (φ (pack J false) * (C true * C false)) s := by
    rw [← en]; exact Gauge.Beat.refl ..
  have eq := ((a.scene z).beat_solve () hs b).unique ⟨Gauge.Beat.refl .., en⟩
    ⟨pack_beat.mp near _, en'⟩
  apply pack_inj
  funext i
  cases i
  · exact eq
  · rw [ep, ep', eq]

end
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft
