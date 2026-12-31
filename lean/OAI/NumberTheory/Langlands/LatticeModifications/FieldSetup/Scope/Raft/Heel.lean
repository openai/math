module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft
public import OAI.NumberTheory.Langlands.LatticeModifications.Portion
public import OAI.NumberTheory.Langlands.LatticeModifications.MoveSeed
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittBox

/-!
# Frames and boxes at the root
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft

open Tori Escape Bands Tags.String
open Rig (K₀ WI WR iDep dep)
open Gauge (Congr)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} (a : l.Raft)

attribute [local instance] diagLaw diagApprox

lemma boxOK (z) : (a.tags z).BoxOK (dep p) p.val := Tags.ofTag_boxOK ..

section diag
variable {n : ℕ} {R T : Type} [CommRing R] [CommRing T]

/-- Single-factor diagonal. -/
def ballast (u : Rˣ) (d : Fin n → ℤ) : Gauge n Unit R :=
  dg (powv u (fun _ => d))

lemma map_ballast (f : R →+* T) (u : Rˣ) (d : Fin n → ℤ) :
    Gauge.map f (ballast u d) = ballast (Units.map f.toMonoidHom u) d := by
  rw [ballast, map_dg, vmap_powv, ballast]

lemma ballast_sub (u : Rˣ) (d c : Fin n → ℤ) :
    ballast u (d - c) = (ballast u c)⁻¹ * ballast u d := by
  rw [sub_eq_neg_add]
  unfold ballast
  show dg (powv u (-(fun _ => c) + fun _ => d)) = _
  rw [powv_add, powv_neg, map_mul, map_inv]

end diag

variable (z : S.Timbre p)

def plank (v : a.profile.Vertex) : S.MG (WR p) :=
  dg (column l.perm a.c (a.cue z).z a.D (passed a.arr v))

lemma plank_zero :
    a.plank z 0 = (a.tags z).F (a.plank z (Fin.last _)) := by
  rw [plank, plank, passed_zero, passed_final, column_final]
  exact ((a.cue z).fit_string a.fits a.side).start

abbrev chord (i : a.profile.Leg) :=
  (a.step i).chord (a.bank i) ((a.tags z).z (.inl i))

lemma plank_succ (i : a.profile.Leg) :
    a.plank z i.succ = a.plank z i.castSucc * a.chord z i := by
  rw [plank, column, vertex_succ, map_mul, chord, Step.chord, ← a.c_leg]
  rfl

def beam (r : l.Tack) (v) := Gauge.portion r.e (a.plank z v)

lemma beam_succ (r) (i : a.profile.Leg) :
    a.beam z r i.succ = a.beam z r i.castSucc * Gauge.portion r.e (a.chord z i) := by
  rw [beam, plank_succ, map_mul]; rfl

lemma root_lat (v) :
    (a.root z).lat v = Coset.mk _ (a.plank z v) := rfl

abbrev spare (i : a.profile.Aux) :=
  (a.profile.step (.inr i)).diag ((a.tags z).z (.inr i))

lemma root_aux (i : a.profile.Aux) :
    (a.root z).aux i = Coset.mk _ (a.spare z i) := by
  let I := a.profile.dim i + 1
  change Coset.mk _ (Gauge.map (algebraMap (WI p) (WR p))
    (Gauge.map (Int.castRingHom (WI p)) (1 : Gauge I Unit ℤ)) * a.spare z i) = _
  rw [map_one, map_one, one_mul]

abbrev Clear (s : ℝ) : Prop :=
  TagSynch s z (fun _ => Tag.residual ..)

lemma beam_congr {s} (h : Clear z s) (r : l.Tack) (v) :
    Congr (dep p s) (a.beam z r v) (ballast pu (a.spot v r.e)) := by
  change Congr _ (Gauge.portion _ (a.plank z v))
    (Gauge.portion r.e (dg (powv pu (a.spot v))))
  apply Congr.portion
  rw [Gauge.Congr, plank, map_dg, map_dg]
  have eq (i) : trim (s / Real.log p.val) ((a.cue z).z i) = trim (s / Real.log p.val) pu := by
    apply trim_iff.mpr
    have e := h (.inl i)
    rw [← Tags.comap_depth, Ideal.mem_comap, map_sub, Tag.residual_α, map_natCast] at e
    rw [pu_val]
    exact e
  exact congrArg dg (trim_column _ (a.cue z).clean a.degree eq)

variable {z} (x : a.String z)

/-- Require closeness along both closed blocks (both at cut). -/
structure Box (t : l.Tack → ℝ) (s : ℝ) : Prop where
  block (r) (v) (h : a.On r v) :
    Coset.Close (dep p (t r)) (Coset.mk _ (a.beam z r v)) (Coset.portion r.e (x.lat v))
  aux (i) : Coset.Close (dep p s) (Coset.mk _ (a.spare z i)) (x.aux i)

variable {x} {t : l.Tack → ℝ} {s : ℝ}

lemma box_uniform : a.Box x (fun _ => s) s ↔ Synch s (a.root z) x := by
  constructor
  · rintro ⟨b, y⟩
    constructor
    · intro v
      rw [a.root_lat, Coset.close_portions]
      intro e
      obtain ⟨i, h⟩ := a.on_cover v e
      rw [Coset.portion_mk]
      exact b ⟨e, i⟩ v h
    · intro i
      rw [a.root_aux]
      exact y i
  · rintro ⟨b, y⟩
    constructor
    · intro r v _
      have h := b v
      rw [a.root_lat, Coset.close_portions] at h
      specialize h r.e
      rw [Coset.portion_mk] at h
      exact h
    · intro i
      rw [← a.root_aux]
      exact y i

lemma Box.mono {a : l.Raft} {x : a.String z} (h : a.Box x t s) {t' s'}
    (le : t' ≤ t) (ls : s' ≤ s) : a.Box x t' s' where
  block r v hv := (h.block r v hv).mono (Tags.depth_antitone (le r))
  aux i := (h.aux i).mono (Tags.depth_antitone ls)

section
variable {B : Type} [CommRing B]

def breech (f : B →+* B) (r : l.Tack) :
    Gauge S.n Unit B →* Gauge S.n Unit B :=
  if r.i then Gauge.map f else MonoidHom.id _

def incoming (f : B →+* B) (J : l.Tack → Gauge S.n Unit B) (r) :=
  breech f r (J r.aft)

end

abbrev Jibs (a : l.Raft) (B : Type) :=
  (i : a.profile.Aux) → (a.profile.step (.inr i)).UpperIdx → B

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft
