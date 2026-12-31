module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chroma.Drift

/-!
# Rational displacements are ghosts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chroma

open Tori LatticeModifications.Escape Bands _root_.OAI.NumberTheory.Langlands.Witt Tags.String
open Gauge (Congr)
open Finset

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : l.Rig} (c : a.Chroma)

private lemma drift_synch {t : ℝ} (ht : 0 < t)
    (i : Bool) (j : l.J)
    {x y : a.String c.z} {d d' : a.Dress (WI p)}
    {B B' : Bool → S.MG (WR p)}
    (hx : d.Plays c.drum B x) (hy : d'.Plays c.drum B' y)
    (q : d.Q i = 1) (q' : d'.Q i = 1)
    (off : d.P (!i) = 1) (off' : d'.P (!i) = 1)
    (aux : ∀ k, d.aux k = d'.aux k)
    (focus : Drift t i
      (l.field.gauge j * d.line c.drum B i (a.hi i))
      (d'.line c.drum B' i (a.hi i))) :
    Synch t ((a.cue c.z).shift j x) y := by
  have h (k : Bool) (v) (hv : a.On k v) :
      Drift t i (l.field.gauge j * d.line c.drum B k v) (d'.line c.drum B' k v) := by
    rw [Dress.line,Dress.line, ← mul_assoc]
    rcases show k = i ∨ k = !i by cases i <;> cases k <;> simp with rfl | rfl
    · rw [Dress.line,Dress.line, ← mul_assoc] at focus
      exact focus.through c hv
    · have mid : Drift t i (l.field.gauge j * B i) (B' i) := by
        rwa [hx.eqn i,hy.eqn i,q,q',map_one,mul_one,mul_one]
      have next := mid.hop c ht (!i)
      rw [map_mul,hop_gauge] at next

      rw [off,off',map_one,mul_one,mul_one,enter,enter,Bool.not_not]
      exact next.across c v
  constructor
  · intro v
    change Coset.Close (dep p t) (l.field.gauge j • x.lat v) _
    rw [hx.lat (a.on_at v), hy.lat (a.on_at v), Coset.smul_mk]
    exact (h _ v (a.on_at v)).close
  · intro k
    change Coset.Close (dep p t) (x.aux k) _
    rw [hx.aux,hy.aux,Dress.extra,Dress.extra,aux]
    exact .refl ..

namespace Axis

variable (b : Axis a) {t : ℝ} {k : ℕ}

def melody (k : ℕ) (r : WI p) :=
  c.keyFrame k b.d * b.pip (embed p r) * strike p (a.mu b.d) (c.beat b.d)

lemma melody_line (ht : 0 < t) (hk : ready p t k) {r} (hr : r ∈ safe p t) (N) :
    Congr (dep p t)
      ((a.run N (b.shade r)).line c.drum
        (a.tip c.z N (b.shade r)) b.d (a.hi b.d))
      (b.melody c k r) := by
  rw [Dress.line,c.final_eq,b.run_key]
  have h := c.key_entry ht hk N _ _ (b.shade_key hr) (b.run_off _ _)
  exact (h.mul (.refl ..)).mul (.refl ..)


lemma melody_shift (n : ℕ) (r x v : WI p)
    (e : cut p t (c.displacement k b.d n b.w) =
      emit p t (x + c.base b.key ^ b.w * v)) :
    Congr (dep p t)
      (l.field.gauge (b.agent n) * b.melody c k r)
      (b.melody c k (r + x) * Gauge.map (embed p) (b.flick v).u) := by
  rw [agent_gauge, ← pip_embed]
  unfold melody
  rw [← mul_assoc, ← mul_assoc, accent,
    mul_assoc (c.keyFrame _ _), ← pip_add]
  conv => rhs; rw [mul_assoc, strike_pip, ← mul_assoc,
    mul_assoc (c.keyFrame _ _), ← pip_add]
  apply Congr.mul _ (.refl ..)
  apply Congr.mul (.refl ..)
  apply b.pip_cut
  rw [map_add, ← displacement, e, emit, RingHom.comp_apply,
    ← map_add, map_add (embed p), map_mul (embed p), map_pow, map_add (embed p),
    key, base_main, ← beat_val]
  apply congrArg
  ring

lemma relay (ht : 0 < t) (hk : ready p t k)
    (n : ℕ) (x v : WI p) (hx : x ∈ safe p t)
    (e : cut p t (c.displacement k b.d n b.w) =
      emit p t (x + c.base b.key ^ b.w * v)) :
    c.Ghost t b.key x := by
  refine ⟨hx, fun {r} hr B => ⟨B,b.agent n,b.agent_unit n,?_⟩⟩
  let N := a.bent B
  have hr' := add_mem hr hx
  have hs {s} (h : s ∈ safe p t) : a.Soft (b.shade s) :=
    ⟨_,safe_pos p ht,b.shade_key h⟩
  apply drift_synch c ht b.d (b.agent n)
    ((hs hr).isSeed c.z N).toPlays ((hs hr').isSeed c.z N).toPlays
    (a.run_Q ..) (a.run_Q ..) (b.run_off ..) (b.run_off ..)
    (fun _ => by rw [run_capo,run_capo])
  refine ⟨b.flick v,
    (Congr.mul (.refl ..) (b.melody_line c ht hk hr N)).trans ?_⟩
  exact (b.melody_shift c n r x v e).trans
    ((b.melody_line c ht hk hr' N).symm.mul (.refl ..))

end Axis

lemma gift : c.Gift := fun _ ht _ hk d ⟨r,e⟩ =>
  Axis.relay c ⟨d,r,e⟩ ht hk

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chroma
