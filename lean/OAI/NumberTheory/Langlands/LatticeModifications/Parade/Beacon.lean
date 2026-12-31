module

public import OAI.NumberTheory.Langlands.LatticeModifications.Parade.Square
public import OAI.NumberTheory.Langlands.LatticeModifications.Parade.Garland
public import OAI.NumberTheory.Langlands.LatticeModifications.Glimmer
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Volume
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Beacons

Panel widths at pose palettes. Chamber palettes for the measurements:
any `Dial.Valid`, including in particular with a rational ray and
including those after expansion framing any nonempty earlier palette.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade

open Supply FieldSetup Scope.Quake

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {q q' : l.Quake} {z : S.Leg}
  {a b : Col → S.clock.Color}
  {j : ℕ} {f g : Face}

open Wall _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

variable (h : q.SoundWave)

/-- The surface width in this chamber (or at bank). -/
abbrev surface (f : Face) (a : Col → S.clock.Color) :=
  q.dial h f ((score (left a)).paint f)

theorem width (x k) :
    (surface h f a).width x k =
      S.clock.span (S.clock.polar (fun i : f => a i) x) (q.ray h k) := by
  rw [dial_width, Schedule.paint, ClockData.bleed_tint]

theorem Mixed.brackets {m} (pa : Mixed q j f m) :
    q.Brackets f ((score m).paint f) :=
  q.brackets_paint _ _ pa.column

theorem Keeps.includes (e : Keeps f a g b) :
    (surface h f a).Includes (surface h g b) (f.extendTo g) :=
  Scope.Quake.includes _ _ h e.subset e.agree

variable (o : q.shape.Ordinary)
include o

theorem Palette.valide (pa : Palette q j f a) {x} (hx : 0 ≤ x) (h0 : x ≠ 0) :
    (q.form h).ValidWidth ((surface h f a).width x) := by
  let paint := (score (left a)).paint f
  apply Rise.Bright.valid (g := q.rise h) (x := q.dyer h f paint x) (fun _ => o)
  apply (q.rise h).bright_split (fun _ => paint x)
  exact fun _ => pa.mixed.brackets _ (hx.lt_of_ne h0.symm)


theorem Palette.valid_of_rational (pa : Palette q j f a) {x} (hx : 0 < x)
    (ray : ∀ i, ∃ r : ℚ, (r : ℝ) = S.clock.span (S.clock.polar (fun i : f => a i) x) i) :
    (surface h f a).Valid := by
  choose w e using ray
  refine ⟨pa.nonempty.coe_sort, pa.valide h o, fun k => w (q.ray h k), ?_⟩
  rw [show qr (fun k => w (q.ray h k)) = (surface h f a).width x by
    ext k; rw [width, qr_apply, e]]
  exact ⟨pa.valide h o hx.le hx.ne', x, rfl⟩

variable {h} in
theorem Keeps.valid (e : Keeps f a g b) (pb : Palette q j g b)
    (v : (surface h f a).Valid) : (surface h g b).Valid := by
  obtain ⟨_,good,x,eq⟩ := v.reaches
  exact ⟨pb.nonempty.coe_sort, pb.valide h o, _, good, _, ((e.includes h).equals x).trans eq⟩

omit o in
private theorem span {L : Type} {c : ClockData L} :
    Function.Surjective (c.span (R := ℝ)) := by
  intro y
  let x : c.Jump → ℝ := fun
    | ⟨.inl i,_⟩ => y (.inl i) / 2
    | ⟨.inr i,j⟩ => y (.inr i) * j.val
  refine ⟨x, ?_⟩
  ext k
  cases k with
  | inl i => rw [ClockData.span_inl]; exact add_halves _
  | inr i => simp [x]

omit o in
theorem Frames.surjective (r : Frames f a g b) (nf : f.Nonempty) :
    Function.Surjective (surface h g b).width := by
  intro w
  obtain ⟨_,hi⟩ := nf
  obtain ⟨y, eq⟩ := span (c := S.clock) (fun i => w ((q.ray h).symm i))
  obtain ⟨x, rfl⟩ := (r.reach hi).1 y
  exact ⟨x, funext fun k => by rw [width,eq]; simp⟩

theorem Frames.valid (r : Frames f a g b) (nf : f.Nonempty)
    (pb : Palette q j g b) : (surface h g b).Valid := by
  refine ⟨pb.nonempty.coe_sort, pb.valide h o, fun k => principalWidth k.2,
    ?_, r.surjective h nf _⟩
  convert (q.form h).valid_principal using 1
  ext k; simp [qr_apply, Shape.principal]

omit o in
theorem open_palette (q : l.Quake) (s) : IsOpen {x | Legal q s x} :=
  isOpen_iff_mem_nhds.mpr fun _ ha => ha.1.eventually.and ha.2.eventually

omit o in
theorem Palette.expand (pa : Palette q j f a) (avoid : Face) :
    ∃ g b, Palette q j g b ∧ Disjoint (g \ f) avoid ∧ Frames f a g b :=
  pa.grow avoid (open_palette ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Parade
