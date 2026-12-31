module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Cradle
import OAI.NumberTheory.Langlands.LatticeModifications.Tack
import OAI.NumberTheory.Langlands.LatticeModifications.Cafe.Needle

/-!
# Stave interpolation

Given a prescribed stave near the banner root on the left and a fixed
real depth H, we want a common stave reaching depth H there, and still
near the root on the right.

Reduce to fixed limit tags by brightness. Being near just tests
positive-depth agreement in the residual string with standard stave
(thus independent of all the trajectory/camp data; the auxiliary
panels of the strings depend only on the tag, stave, and base prime).
So for the same prime on both sides, take the given stave.

For different primes it suffices to match the two prescribed staves
to high p-adic precision on the left (depending on H and the limit
tags) and to first order on the right, up to diagonal changes. This
is possible for integral staves by elementary approximation.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Anchor FieldSetup Tags.String Filter

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p q : Nat.Primes} {l : S.Scope p} {l' : S.Scope q}
  {a a' : S.QuakeShape} {n : Cradle l a} {n' : Cradle l' a'}
  {b : Banner l a} {b' : Banner l' a'}
  {I J : Type} {U : UFrame I} {U' : UFrame J}
  {v : I → Venue l (fun _ => a)} {v' : J → Venue l' (fun _ => a')}
  {A B : Cradle.auxShape S} {H : ℝ} {c : b.Centers v}

public theorem Anchor.Cradle.Reaches.trans (r : n.Reaches b U A H (n.center b v B))
    (s : n.Reaches b U B H c) : n.Reaches b U A H c := by
  filter_upwards [r,s] with i h k
  obtain ⟨_,eq,a⟩ := h
  cases Option.mem_some.mp eq
  obtain ⟨_,e,d⟩ := k
  exact ⟨_,e,a.trans d⟩

namespace Cafe
open Tori Fr

local notation "R" => FrameC p
local notation "O" => AinfC p

private def NearRef (n : Cradle l a) (A : Cradle.auxShape S) : Prop :=
  ∃ d > (0 : ℝ), Synch d n.ref (n.cm A (Cradle.residual S p))

private lemma near_iff (h : n.Supports b) (bright : n.Bright b U v) :
    b.Nears U (n.center b v A) ↔ NearRef n A := by
  obtain ⟨z,-,hz⟩ := bright
  obtain ⟨r,hr,e⟩ := TagSynch.residual z
  constructor
  · rintro ⟨d,hd,w⟩
    obtain ⟨i,⟨_,eq,f⟩,g⟩ := (w.and (hz r)).exists
    cases Option.mem_some.mp eq
    rw [h.root] at f
    exact ⟨_,lt_min hd hr,(f.mono (min_le_left ..)).trans
      ((n.synch (g.trans e) A).mono (min_le_right ..))⟩
  · rintro ⟨d,hd,w⟩
    refine ⟨_,lt_min hd hr, (hz r).mono fun i g => ⟨_,rfl,?_⟩⟩
    rw [h.root]
    exact (w.mono (min_le_left ..)).trans ((n.synch (g.trans e).symm A).mono (min_le_right ..))

private lemma share {l' : S.Scope p} (n' : Cradle l' a') (h : NearRef n A) :
    NearRef n' A := by
  obtain ⟨d,hd,e⟩ := h
  exact ⟨d,hd,fun _ => Coset.Close.refl _ _,fun i => e.aux i⟩

private def step (S : FieldSetup F) (i : S.clock.Aux) :
    Step (S.aux.dim i + 1) Unit := ⟨(), true, 1, by decide, Nat.succ_pos _⟩

private def spindle (z : S.Timbre p) (i : S.clock.Aux) : Fr p (Fin (S.aux.dim i + 1)) :=
  (step S i).diag (z (.inr i)).z ()

private lemma spindle_val (z : S.Timbre p) (i : S.clock.Aux) :
    (spindle z i).val = Matrix.diagonal (fun j => (if j.val < 1 then (z (.inr i)).z else 1).val) := by
  have e := (step S i).matrix_diag (z (.inr i)).z ()
  refine e.trans (congrArg _ ?_)
  funext j
  by_cases h : j.val < 1 <;> simp [step,h]

private lemma rootGap (H : ℝ) (i : S.clock.Aux) :
    Gap H p (spindle (Cradle.residual S p) i) := by
  let d := ((Cradle.residual S p) (.inr i)).z
  have e : d.val = (p.val : R) := by simp [d,Cradle.residual,Tag.z_val]
  have j : IsInt H d.val := e.symm ▸ isInt_natCast _
  refine ⟨_,spindle_val _ _,fun k l => ?_⟩
  rw [← e,← mul_assoc]
  refine IsInt.mul ?_ ?_
  · split
    · rw [← Units.val_mul,mul_inv_cancel, Units.val_one]
      exact isInt_one
    · simpa using j
  · split
    · exact j
    · exact isInt_one

private def spindleFrame (z : S.Timbre p) (A : Cradle.auxShape S) (i : S.clock.Aux) :
    Gauge (S.aux.dim i + 1) Unit R :=
  Gauge.map (algebraMap O R) (castStave A O i) * (step S i).diag (z (.inr i)).z

private lemma frame (z : S.Timbre p) (A : Cradle.auxShape S) (i : S.clock.Aux) :
    spindleFrame z A i () = over R (A i ()) * spindle z i := by
  refine congrArg (· * spindle z i) ?_
  apply Units.ext
  ext k j
  exact map_intCast (algebraMap O R) _

private lemma strung (n : Cradle l a) {z : S.Timbre p} (pos : 0 < H) {m : ℕ}
    (gap : ∀ i, Gap H m (spindle z i))
    (s : ∀ i, Slim m ((A i ())⁻¹ * B i ())) :
    Synch H (n.cm A z) (n.cm B z) := by
  refine ⟨fun _ => Coset.Close.refl _ _,fun i => ?_⟩
  refine (Coset.close_iff_mate pos (x := spindleFrame z A i) (y := spindleFrame z B i)).mpr ?_
  rintro ⟨⟩
  erw [frame,frame]
  exact (gap i).mate (s i)

private lemma joint (n : Cradle l a) (n' : Cradle l' a') (ne : p ≠ q)
    (z : S.Timbre p) (A : Cradle.auxShape S) (pos : 0 < H) :
    ∃ B, Synch H (n.cm A z) (n.cm B z) ∧ NearRef n' B := by
  obtain ⟨k,gap⟩ := (eventually_all.mpr fun i => gap_eventually H (spindle_val z i)).exists
  have c : Nat.Coprime (p.val^k) q :=
    ((Nat.coprime_primes p.property q.property).mpr
      (fun e => ne (Subtype.ext e))).pow_left k
  choose g u v using fun i => stitch c (A i ())
  exact ⟨fun i _ => g i,strung n pos gap u,H,pos,
    strung n' (A := 1) pos (rootGap _) fun i => by
      simpa using v i⟩

public theorem knit
    (h : n.Supports b) (h' : n'.Supports b')
    (bright : n.Bright b U v) (bright' : n'.Bright b' U' v')
    (near : b.Nears U (n.center b v A))
    (H : ℝ) :
    ∃ B,
      n.Reaches b U A H (n.center b v B) ∧
      b'.Nears U' (n'.center b' v' B) := by
  by_cases e : p = q
  · cases e
    exact ⟨A,n.reaches_center ..,
      (near_iff h' bright').mpr (share n' ((near_iff h bright).mp near))⟩
  obtain ⟨z,-,g⟩ := bright
  obtain ⟨B,u,x⟩ := joint n n' e z A (zero_lt_one.trans_le (le_max_left 1 H))
  exact ⟨B,(g H).mono fun i k => ⟨_,rfl,(n.synch k A).trans
    ((u.mono (le_max_right ..)).trans (n.synch k.symm B))⟩,(near_iff h' bright').mpr x⟩

end Cafe
end OAI.NumberTheory.Langlands.LatticeModifications
