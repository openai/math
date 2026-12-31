module

public import OAI.NumberTheory.Langlands.LatticeModifications.Banquet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Leg
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.FaceLab

/-!
# Rebooking through a smaller palette

For a comparison asked on the wider palette, how to isolate a
same-palette payment comparison before the visibility change?

A quote leg into an active rig of the bigger palette factors through
that same rig on the smaller one with an exactly consistent job.
This uses (a) the chart price compatibility on restricting and (b)
activity of that particular rig on both palettes. For a *worthy
table* both hypotheses are available: on a fixed terrain (in
context), for any palette inclusion among the active settings.

Nothing in this argument changes the issuer call data. We only
factor the reading leg, not a geometric action.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Supply
namespace Wall.Ordnance.ChartBook

variable {R R' : Roster} {S : Shape R} {T : Shape R'} {A : Ordnance S} {B : Ordnance T}
variable {f g : Face} {b : B.ChartBook f} {c : B.ChartBook g} {Y : B.Rig}

/-- Matching chart price at a rig itself. -/
def Matches (b : B.ChartBook f) (c : B.ChartBook g) (Y : B.Rig) :=
  ∀ w, (c.q Y).L (f.extendTo g w) = (b.q Y).L w

theorem matches_widen (sub : f ⊆ g) (match' : b.Matches c Y)
    (left : b.shelf.Active Y) (right : c.shelf.Active Y) :
    ∃ k : (b.quote Y left).Leg (c.quote Y right) Eq (f.extendTo g),
      k.map.fee = LinearMap.id := by
  let wide : (b.q Y).Map (c.q Y) := ⟨f.extendTo g, LinearMap.id⟩
  have wd : wide.wd = f.extendTo g := Face.rx_extendTo f g
  have good : wide.Good := {
    nonneg := fun h => wd.symm ▸ Face.extendTo_nonneg h
    rational := fun h => h
    eff := fun h => h
    scalar := ⟨1, one_pos, (one_smul _ _).symm⟩
    apart := fun _ _ h => h
    triv := fun _ h => by rw [wd, match']; exact h
    weak := fun h => by rw [wd, match']; exact h
  }
  have lit : wide.Lit := by
    intro w _ ne eq
    apply ne
    rw [wd] at eq
    have z := Face.extend_extendTo sub w
    rw [eq, map_zero] at z
    rw [← Face.pack_extend f w, ← z, map_zero]
  exact ⟨⟨wide, rfl, good, lit, by rintro _ _ _ _ rfl _; rfl⟩, rfl⟩

theorem rebook_map
    (sub : f ⊆ g) (match' : b.Matches c Y)
    (left : b.shelf.Active Y) (right : c.shelf.Active Y)
    {x : A.Quote f} {r : A.Call → B.Call → Prop}
    (j : x.Leg (c.quote Y right) r (f.extendTo g)) :
    ∃ (i : x.Leg (b.quote Y left) r LinearMap.id)
      (k : (b.quote Y left).Leg (c.quote Y right) Eq (f.extendTo g)),
      k.map.comp i.map = j.map ∧ i.map.fee = j.map.fee ∧ k.map.fee = LinearMap.id := by
  obtain ⟨k, hk⟩ := matches_widen sub match' left right
  let down : x.q.Map (b.q Y) := ⟨LinearMap.id, j.map.fee⟩
  have wd (w) : down.wd w = w := Counter.Map.wd_id (P := x.q) w
  have same (w) : (b.q Y).L (down.wd w) = (c.q Y).L (j.map.wd w) := by
    rw [wd, Counter.Map.wd, j.base, Face.rx_extendTo]
    exact (match' _).symm
  have good : down.Good := {
    nonneg := fun h => by rw [wd]; exact h
    rational := j.good.rational
    eff := j.good.eff
    scalar := j.good.scalar
    apart := j.good.apart
    triv := fun a h => by rw [same]; exact j.good.triv a h
    weak := fun h => by rw [same]; exact j.good.weak h
  }
  have lit : down.Lit := fun _ _ n => by rw [wd]; exact n
  let i : x.Leg (b.quote Y left) r LinearMap.id :=
    ⟨down, rfl, good, lit, j.run⟩
  refine ⟨i, k, ?_, rfl, hk⟩
  have eq : k.map.comp i.map = j.map := by
    apply Counter.Map.ext
    · change k.map.base.comp i.map.base = _
      rw [i.base, k.base, j.base, LinearMap.comp_id]
    · change k.map.fee.comp i.map.fee = _
      rw [hk]
      exact LinearMap.id_comp _
  exact eq

theorem rebook
    (sub : f ⊆ g) (match' : b.Matches c Y)
    (left : b.shelf.Active Y) (right : c.shelf.Active Y)
    {x : A.Quote f} {r : A.Call → B.Call → Prop}
    (j : x.Leg (c.quote Y right) r (f.extendTo g)) :
    ∃ (i : x.Leg (b.quote Y left) r LinearMap.id)
      (k : (b.quote Y left).Leg (c.quote Y right) Eq (f.extendTo g)),
      j.hom = k.hom.comp i.hom := by
  obtain ⟨i,k,eq,_⟩ := rebook_map sub match' left right j
  refine ⟨i,k,?_⟩
  have h := k.good.deskHom_comp i.good left.healthy right.healthy
  have lift (m) (good : Counter.Map.Good m) (e : m = j.map) :
      j.hom = good.deskHom right.healthy := by subst m; rfl
  exact (lift _ _ eq).trans h

end Wall.Ordnance.ChartBook

namespace Schedule

variable {Leg : Type} {c : ClockData Leg}

private theorem paint_all (s : Schedule c) {f g : Face} (sub : f ⊆ g) (w : f → ℝ) :
    s.paint f w = s.paint g (f.extendTo g w) := by
  simp only [paint, ClockData.tint_apply]
  apply Fintype.sum_of_injective (Set.inclusion (show (f : Set Col) ⊆ g from sub))
    (Set.inclusion_injective _)
  · intro x hx
    have : x.val ∉ f := fun h => hx ⟨⟨_, h⟩, rfl⟩
    rw [Face.extendTo_apply, Face.extend_apply, dite_eq_right this, zero_smul]
  · intro x
    rw [Face.extendTo_apply]
    change _ = f.extend w (x : Col) • _
    rw [Face.extend_apply, dite_eq_left (show x.val ∈ f from x.2)]
    rfl

end Schedule

namespace FieldSetup.Scope.Quake.Table.Worthy
open Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {q : l.Quake} {h : q.SoundWave} {B : Ordnance (q.form h)} {t : q.Table h B}
  {R : Legend.Patch l} {f g : Face}

theorem matching (w : t.Worthy R) (s : Schedule S.clock)
    (sub : f ⊆ g) (Y : B.Rig) :
    (t.book f (s.paint f)).Matches (t.book g (s.paint g)) Y :=
  fun x => w.price _ _ _ _ _ _ _ (s.paint_all sub x).symm

end FieldSetup.Scope.Quake.Table.Worthy
end OAI.NumberTheory.Langlands.LatticeModifications
