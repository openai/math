module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Roller
public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Chamber

/-! # Etching the switch stencil -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed

open Filter FieldSetup Pin Real
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}
    {s : Bool} {t : S.clock.Color} {m : Micro} {u : ℝ}

variable {x : Chip} {L : Lathe S.clock x m} {g δ : ℝ} {n : ℕ}
  {τ : Type} {P : τ → SeedPatch q s}
  {B : Roller L P u δ}

structure Stand (B : Roller L P u δ) (g : ℝ) (n : ℕ) : Prop where
  trim : Trim S m
  ok : S.OkLie
  api : q.Axis
  wg : m.Wrap g
  chamber : Chamber q s L.v u g
  snug i : (P i).Snug n n Set.univ

namespace Roller
open Scope.Quake
variable (B)
abbrev Y (i : B.Tile) := P i.1
abbrev seed (i : B.Tile) := (B.yard i.1).seed i.2
abbrev abs (i : B.Tile) (h) := B.seed i * h
def lens (i : B.Tile) : q.Loupe (fun _ => s) :=
  { (B.Y i).root with center := (B.Y i).root.center.offset (B.seed i) }

structure Mark (i : B.Tile) (h : Offset S.n F) (y : q.Pair)
    (d : S.clock.Osc → ℝ) : Prop where
  mem : h ∈ field S m
  label : y.label = (B.Y i).root.addr (B.abs i h)
  pitch : Pitched p d
  exact : (B.Y i).root.ExactDepth y d
  depth : u • L.v ≤ d

namespace Mark
variable {B} {i i' : B.Tile} {h h' : Offset S.n F} {y y' : q.Pair} {d d' : S.clock.Osc → ℝ}
  (H : B.Mark i h y d)
include H

lemma mask : B.abs i h ∈ (B.Y i).mask := (B.yard i.1).mem i.2 H.mem
lemma shell : y ∈ (B.Y i).root.shell (u • L.v) :=
  (B.Y i).root.antitone_shell H.depth H.exact.mem
lemma room : y ∈ (B.Y i).room u L.v := ⟨H.shell,_,H.mask,H.label.symm⟩

lemma sep (H' : B.Mark i' h' y' d') (e : i.1 = i'.1)
    (c : (B.abs i h)⁻¹ * B.abs i' h' ∈ S.chart.cube m.coldSide) : i = i' := by
  cases i; cases i'; cases e
  congr 1
  exact (B.yard _).sep H.mem H'.mem c

lemma drag (H' : B.Mark i' h' y' d') (trim : Trim S m) (e : i = i') :
    (B.abs i h)⁻¹ * B.abs i' h' ∈ S.chart.cube m.paintSide := by
  cases e
  simp only [abs,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  exact trim.drag (Set.mul_mem_mul (Set.inv_mem_inv.mpr H.mem) H'.mem)

lemma offset {w} (hw : h*w ∈ field S m) : B.Mark i (h*w) (y.offset w) d := by
  refine ⟨hw, ?_, H.pitch, ⟨H.exact.mem,H.exact.upper⟩, H.depth⟩
  change (Offset.adel w)⁻¹ • y.label = _
  simp [H.label,Loupe.addr,abs,mul_smul]

lemma pair (H' : B.Mark i h' y' d') : y.label = (y'.offset (h'⁻¹ * h)).label := by
  change _ = (Offset.adel _)⁻¹ • y'.label
  simp [H.label,H'.label,Loupe.addr,abs,mul_smul]

lemma close (trim : Trim S m) : Close S m (B.lens i).center.label y.label := by
  have e : y.label = (Offset.adel h)⁻¹ • (B.lens i).center.label := by
    simp [H.label,Loupe.addr,abs,mul_smul]
    rfl
  rw [e]
  exact trim.close _ H.mem

lemma tier (st : Stand B g n) : y.Tier n :=
  st.chamber.tier st.api (st.snug _) H.room

end Mark

variable {B}

lemma lens_tier (st : Stand B g n) (i : B.Tile) : (B.lens i).center.Tier n :=
  ⟨(st.snug _).addr _ ((B.yard i.1).center st.ok i.2), (st.snug _).center⟩

lemma focus_seats (wg : m.Wrap g) (a : B.Group) :
    u • B.table.focus a ∈ seats (u • L.v) (u*g) :=
  ⟨fun i => mul_le_mul_of_nonneg_left (L.focus_lo (B.table.mem a) i) B.hu.le,
   fun i => (mul_le_mul_of_nonneg_left (L.focus_hi (B.table.mem a) i) B.hu.le).trans (by
     rw [mul_add]
     exact add_le_add le_rfl (by growth [L.hm,B.hu,wg]))⟩

lemma seats_of_press (wg : m.Wrap g) {a : B.Group} {k d}
    (h : L.o.Press u (B.table.focus a) k d) :
    d ∈ seats (u • L.v) (u*g) := by
  refine ⟨fun i => (focus_seats wg a).1 i |>.trans (Organ.finger_near B.hu (h i)).1,fun i =>
    (Organ.finger_near B.hu (h i)).2.trans ?_⟩
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (L.focus_hi (B.table.mem a) i) B.hu.le) le_rfl).trans ?_
  rw [mul_add,add_assoc]
  exact add_le_add le_rfl (by growth [L.hm,B.hu,wg])


open Digit

lemma etch (st : Stand B g n) (a : B.Group) (k) {h} (mem : h ∈ field S m) :
    ∃ y d, B.Mark a.1 h y d ∧ L.o.Press u (B.table.focus a) k d := by
  have find (f j) : ∃ r : ℚ, logP p * r ∈ L.o.finger u f j := by
    let b := u*f + (8*j.val)*wobble m u
    obtain ⟨r,lo,hi⟩ := exists_rat_btwn (div_lt_div_of_pos_right
      (lt_add_of_pos_right b (wobble_pos (m := m) B.hu)) (logP_pos p))
    exact ⟨r, ((div_lt_iff₀' (logP_pos p)).mp lo).le,
      ((lt_div_iff₀' (logP_pos p)).mp hi).le⟩
  choose r hr using fun i => find (B.table.focus a i) (k i)
  let d i := logP p * r i
  have pitch : Pitched p d := fun _ => ⟨_,rfl⟩
  have pressed : L.o.Press u (B.table.focus a) k d := hr
  have hz := seats_of_press st.wg pressed
  let X := (B.Y a.1).root
  obtain ⟨y,hy⟩ := st.chamber.at_depth (X := X) st.api hz pitch
  exact ⟨{ y with label := X.addr (B.abs _ h) }, d,
    ⟨mem,rfl,pitch,⟨hy.mem,hy.upper⟩,hz.1⟩,pressed⟩

end Roller
end OAI.NumberTheory.Langlands.LatticeModifications.Seed
