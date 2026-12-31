module

public import OAI.NumberTheory.Langlands.LatticeModifications.Opera.Root

/-! Matching rotation cues, preserving precision across the last leg. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

namespace Opera

open FieldSetup Scope.Quake
open Supply

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p}


open Polynomial

private lemma inverse_poly (G : Ground) (r : G.k[X]) :
    ∃ x : G.k[X], r.comp (X ^ G.p) = x ^ G.p := by
  induction r using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨x,e⟩ := ha
    obtain ⟨y,f⟩ := hb
    exact ⟨x+y, by rw [add_pow_char, add_comp,e,f]⟩
  | monomial n a =>
    obtain ⟨b,e⟩ := IsAlgClosed.exists_pow_nat_eq a (Fact.out : G.p.Prime).pos
    refine ⟨C b * X ^ n,?_⟩
    rw [monomial_comp, mul_pow, ← map_pow, e, ← pow_mul, ← pow_mul, mul_comm n]

lemma Pin.of_spin {P : Pin l} {s : Sunset l} {z : StringTag p}
    (h : P.spin.Fits s (Tag.F 1 z)) : P.Fits s z := by
  obtain ⟨a,e⟩ := h
  have pre : ∃ b : unitBall l.field.K, b ^ p.val = a :=
    (frobeniusEquiv (unitBall l.field.K) p.val).surjective a
  obtain ⟨b,rfl⟩ := pre
  rw [Tag.F_α,zpow_one] at e
  refine ⟨b,Witt.frob.injective ?_⟩
  have pow : Precision.power s.t P.spin.N = (Precision.power s.t P.N) ^ p.val := by
    unfold spin
    generalize P.N = m
    cases m with
    | top => exact (zero_pow p.property.ne_zero).symm
    | coe n => exact pow_mul' s.t p.val n.val
  rw [map_sub,map_natCast,Witt.frob_teichmuller,e,add_pow_char,mul_pow,pow]
  unfold spin
  rw [map_pow]

variable {s s' : Sunset l}

lemma Pin.has_preimage (Q : Pin l) :
    ∃ P : Pin l, P.spin = Q.root (pinPrime p) := by
  obtain ⟨x,e⟩ := inverse_poly l.ground Q.q
  change (Q.root (pinPrime p)).q = x ^ p.val at e
  have v : x.eval 0 = 0 := by
    have h := (Q.root (pinPrime p)).vanish
    rw [e,eval_pow] at h
    by_contra hn
    exact pow_ne_zero _ hn h
  let P : Pin l := ⟨x,v,Q.N⟩
  refine ⟨P,?_⟩
  unfold spin Pin.root
  congr 1
  exact e.symm

namespace Cue

lemma Below.twirl {u v : Cue l} (a : u.Below v) (z) :
    (u.twirl z).Below (v.twirl z) := by
  refine ⟨a.sunset, fun i => ?_⟩
  rw [twirl_pin,twirl_pin]
  split
  · exact zoom_mono _ (a.le i)
  · exact a.le i

variable {q q' : l.Quake} {z : S.Leg}
  (r : Rotate z q false q' false)

include r

lemma twirl_zoom (a : Root s s' (pinPrime p))
    {v} (h : v ∈ Window s q') :
    ∃ u ∈ Window s' q, v.Zoom (u.twirl z) (pinPrime p) := by
  classical
  obtain ⟨rfl,h⟩ := h
  let w := v.focus s' (pinPrime p)
  have f : w.Fits q' := (fits_focus v a q').mpr h
  obtain ⟨P,sp⟩ := (v.pin (.inl z)).has_preimage
  change P.spin = w.pin (.inl z) at sp
  let u : Cue l := ⟨s', fun i => if i = .inl z then P else w.pin i⟩
  refine ⟨u, ⟨rfl,?_⟩, (focus_zoom v a).extend ⟨rfl, ?_⟩⟩
  · rw [fits_iff] at f ⊢
    intro i
    dsimp [u]; split
    · subst i
      apply Pin.of_spin
      rw [sp, ← r.tag_i]
      exact f _
    · rename_i ne; rw [← r.tag_same i ne]; exact f _
  · intro i
    rw [twirl_pin]
    dsimp [u]; split
    · subst i; rw [sp]
    · exact le_rfl

lemma paired (a : Root s s' (pinPrime p))
    {u v} (b : u ∈ Window s q) (d : v ∈ Window s q') :
    ∃ w ∈ Window s' q,
      u.Zoom w (pinPrime p) ∧ v.Zoom (w.twirl z) (pinPrime p) := by
  obtain ⟨j,jw,h⟩ := window_zoom a b
  obtain ⟨i,iw,g⟩ := twirl_zoom r a d
  obtain ⟨w,we,jb,ib⟩ := window_directed _ _ _ jw _ iw
  exact ⟨w,we,h.extend jb,g.extend (ib.twirl _)⟩

end Cue
end Opera
end OAI.NumberTheory.Langlands.LatticeModifications
