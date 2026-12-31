module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Shuttle
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Cradle

/-!
# Rotation schedules for a prescribed alignment

One can **choose** the rig and alignment used by the exchange formula.
We take any chain of elementary rotations leading to the arrangement,
including e.g. the empty chain for a directly aligned slot.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slam

set_option autoImplicit false

open Anchor FieldSetup Scope

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}

abbrev Dayside (l : S.Scope p) (a : S.QuakeShape) (s : Bool) (z : S.Timbre p) :=
  (⟨a, z⟩ : l.Quake).String s

/-- Action of an itinerary by recuts (rotation only). -/
structure Orbit (l : S.Scope p) (a : S.QuakeShape) (s : Bool)
    (b : S.QuakeShape) (t : Bool) where
  n : ℕ
  k : S.Leg → ℤ
  go {z w} : w = turned k z → Dayside l a s z ≃ Dayside l b t w
  spin {z w} (h : w = turned k z) : Quake.Spin n (go h)
  shuttle {z w} (h : w = turned k z) : Quake.Shuttle k (go h)

namespace Orbit

variable {a b c : S.QuakeShape} {s t u : Bool}

def reflGo {z w : S.Timbre p} (e : w = z) : Dayside l a s z ≃ Dayside l a s w :=
  e ▸ Equiv.refl _

def refl (l : S.Scope p) (a : S.QuakeShape) (s : Bool) : Orbit l a s a s where
  n := 0
  k := 0
  go h := reflGo (h.trans (turned_zero _))
  spin {z w} h := by obtain rfl : w = z := h.trans (turned_zero _); exact .nil ..
  shuttle {z w} h := by obtain rfl : w = z := h.trans (turned_zero _); exact .refl ..

lemma via {i} (r : QuakeShape.Rotate l.perm i a s b t)
    {z w : S.Timbre p} (h : w = turned (Quake.notch i) z) :
    Quake.Rotate i (⟨a, z⟩ : l.Quake) s (⟨b, w⟩ : l.Quake) t := by
  subst w
  refine ⟨r, ?_, ?_, fun _ => rfl⟩
  · simp [turned, Quake.notch]
  · intro j ne; simp [turned, Quake.notch, ne]

def forward {i} (r : QuakeShape.Rotate l.perm i a s b t) : Orbit l a s b t where
  n := 1
  k := Quake.notch i
  go h := (via r h).equiv
  spin h := .forward (via r h)
  shuttle h := (via r h).shuttle

lemma back {k} {z w : S.Timbre p} (h : w = turned (-k) z) : z = turned k w := by
  rw [h, ← turned_add, neg_add_cancel, turned_zero]

def symm (f : Orbit l a s b t) : Orbit l b t a s where
  n := f.n
  k := -f.k
  go h := (f.go (back h)).symm
  spin h := (f.spin (back h)).symm
  shuttle h := (f.shuttle (back h)).symm

def trans (f : Orbit l a s b t) (g : Orbit l b t c u) : Orbit l a s c u where
  n := f.n + g.n
  k := f.k + g.k
  go h := (f.go rfl).trans (g.go (h.trans (turned_add ..)))
  spin _ := (f.spin _).trans (g.spin _)
  shuttle _ := (f.shuttle _).trans (g.shuttle _)

lemma refl_go (z : S.Timbre p) :
    (refl l a s).go (turned_zero z).symm = Equiv.refl _ := by rfl

private lemma reach {q r : l.Quake} {n} {e : q.String s ≃ r.String t}
    (h : Quake.Spin n e) : Quake.Reaches q s r t := by
  induction h with
  | nil => exact .refl ..
  | same d => exact .same d
  | forward d => exact .rotate d
  | backward d => exact .symm (.rotate d)
  | trans _ _ i j => exact i.trans j

end Orbit

structure Alignment (l : S.Scope p) (a : S.QuakeShape) where
  rig : l.Rig
  orbit : Orbit l a false rig.shape rig.side

namespace Alignment

variable {a : S.QuakeShape} (r : Alignment l a)

include r in
lemma resolved (z : S.Timbre p) : (⟨a, z⟩ : l.Quake).Resolved :=
  ⟨_, _, _, _, Orbit.reach (r.orbit.spin rfl), r.rig.aligned _⟩

lemma dawn_tag :
    Cradle.residual S p = turned r.orbit.k (Cradle.residual S p) := by
  funext i
  cases i with
  | inl _ => exact (Tag.F_residual _).symm
  | inr _ => rfl

def cradle : Cradle l a where
  active := r.rig.active
  D := 0 + Tori.disp r.rig.c l.perm (-r.orbit.k)
  ready := (r.orbit.shuttle r.dawn_tag).symm.fits r.rig.fits

lemma go_pose {z w} (h : w = turned r.orbit.k z) (B d) :
    r.orbit.go h ((r.cradle.nest.pose r.cradle.ready z B d).string false) =
      r.rig.cm B w := by
  rw [← Equiv.eq_symm_apply]
  exact ((r.orbit.shuttle h).symm.carry rfl r.rig.fits r.cradle.ready B d).symm

lemma spun : r.cradle.nest.Spun :=
  ⟨⟨r.cradle.ready, r.rig, r.orbit.k, r.orbit.n,
    fun _ => r.orbit.go rfl, fun _ => r.orbit.spin rfl, fun _ => r.go_pose rfl⟩⟩

lemma go_ref : r.orbit.go r.dawn_tag r.cradle.ref =
    r.rig.cm 1 (Cradle.residual S p) :=
  r.go_pose ..

end Alignment

section Node

open Tori

attribute [local instance] diagLaw

variable (r : l.Rig)

/-- Diagonal exponents in the apartment, formula after a set
of legs has been taken. -/
def powers (s : Finset S.Leg) : Cochar S.n S.Emb :=
  ∑ i ∈ s, r.c i

lemma powers_start : powers r ∅ = 0 := by simp [powers]

lemma powers_finish : powers r Finset.univ = 0 :=
  r.blocks.sum_eta

lemma powers_active :
    powers r (Finset.univ.filter fun i => r.active i = true) =
      Step.blockMu S.n r.copies :=
  r.blocks.active_sum

lemma mu_invariant :
    Tori.shift l.perm (Step.blockMu S.n r.copies) = Step.blockMu S.n r.copies :=
  Step.shift_blockMu _ _ _ r.invariant

private lemma rig_z (i) :
    ((r.cue (Cradle.residual S p)).tag i).z = pu := by
  apply Units.ext
  change (Tag.residual p _).z.val = _
  rw [Tag.z_val, Tag.residual_α, map_natCast, pu_val]

lemma cm_lat (j : r.profile.Vertex) :
    (r.cm 1 (Cradle.residual S p)).lat j =
      Coset.mk _ (dg (powv pu (powers r (passed r.arr j)))) := by
  classical
  have eq (s : Finset S.Leg) : color r.c 0 s = powers r s := by
    let : DecidableEq S.Leg := fun _ _ => Classical.propDecidable _
    rw [color, powers, sub_eq_iff_eq_add, Finset.sum_add_sum_compl,
      r.blocks.sum_eta, neg_zero]
  change Coset.mk _ (dg (column l.perm r.c (r.cue (Cradle.residual S p)).z 0 (passed r.arr j))) = _
  have z : (r.cue (Cradle.residual S p)).z = fun _ => pu := funext fun _ => rig_z r _
  rw [z, column_pu _ r.fits.degree, eq]

lemma cm_aux (i) :
    (r.cm 1 (Cradle.residual S p)).aux i =
      Coset.mk _ ((r.profile.step (.inr i)).diag pu) := by
  change Coset.mk _ ((r.cue (Cradle.residual S p)).diagAux 1 i) = _
  have h {R : Type} [CommRing R] : (castStave (1 : Stave S.aux ℤ) R i) = 1 :=
    map_one _
  simp only [Quake.diagAux, h, map_one, one_mul]
  rw [show (Cradle.residual S p (.inr i)).z = pu from rig_z r (.inr i)]
  rfl

end Node

end OAI.NumberTheory.Langlands.LatticeModifications.Slam
