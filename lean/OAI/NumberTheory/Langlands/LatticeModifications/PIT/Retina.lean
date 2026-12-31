module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Office.Closeup
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.WideFeeHaze
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Relay.Aperture
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reckon
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FusingOffice

/-!
# Converting a telescope to its comparison in the quotient world
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


open Filter
open scoped Ac

variable {I D ι : Type} {M : Machine I} [Serre.Available.{0}]
  {s : Station I} {x : Qty} {p : Lamps M} {a : Batch M.N}

private lemma both_claim {S T : ∀ i, Sb (glow p a i)} (h : Both s S T) :
    (air s p).fuse.cut S = (air s p).fuse.cut T :=
  le_antisymm ((subtle_iff_air s p _ _).mp h.1)
    ((subtle_iff_air s p _ _).mp h.2)

lemma BiOrd.claim {P Q : Plate p} {v : Receipts M a} (h : BiOrd s x P Q)
    (b : Reckoning s p x v) :
    P.airClaim s v = Q.airClaim s v :=
  both_claim ⟨b.order h.1, b.order h.2⟩

abbrev airTurn (s : Station I) (c : Scalars p) (a : Batch M.N) : Mor (airObj s p a) (airObj s p a) :=
  (air s p).fuse.map (fun i => (c i).app _)


lemma Reckoning.air_push {v : Receipts M a} (b : Reckoning s p x v)
    (P : Plate p) {c : Scalars p} (h : Compat s c) :
    (P.push c).airClaim s v = (airTurn s c a).push (P.airClaim s v) :=
  (both_claim (b.push P h)).trans ((air s p).fuse.cut_push _ _)

lemma Reckoning.air_pull {v : Receipts M a} (b : Reckoning s p x v)
    (P : Plate p) {c : Scalars p} (h : Compat s c) :
    (P.pull c).airClaim s v = (airTurn s c a).pull (P.airClaim s v) :=
  (both_claim (b.pull P h)).trans ((air s p).fuse.cut_pull _ _)

lemma le_air_pull {v : Receipts M a} (P : Plate p) (c : Scalars p) :
    P.airClaim s v ≤ (airTurn s c a).pull (P.airClaim s v) := by
  rw [← Mor.push_le_iff]
  unfold airTurn Plate.airClaim
  rw [← Fuse.cut_push]
  refine Fog.cut_mono _ (.of_forall fun i => ?_)
  let S := P.claim v i
  change ((c i).app _).push S ≤ S
  rw [← Sb.range_incl S, ← Mor.range_seq]
  have e : S.incl ≫ₐ _ = _ ≫ₐ S.incl := (c i).natural _
  erw [e]
  exact Mor.range_seq_le _ _

lemma airTurn_comm (s : Station I) (c d : Scalars p) (a : Batch M.N) :
    airTurn s c a ≫ₐ airTurn s d a = airTurn s d a ≫ₐ airTurn s c a := by
  unfold airTurn
  rw [← Fuse.map_seq, ← Fuse.map_seq]
  congr 1
  funext i
  exact (d i).natural _

namespace Office

variable {h : Heading D ι} {A B : Office M D} {r K : ℝ}

lemma Cleat.Forms.air {k : B.Cleat} {f : MX M a a} (h : k.Forms s f) :
    B.airMap s f = airTurn s k.scalar a :=
  Fog.map_congr _ h

private lemma iris (mask : A.mask = B.mask)
    (L : PrefixLens s A.lamp B.lamp r K) (f g : B.Cleat)
    (m : ∀ p, A.AtAperture B s h p →
      let low := (L.reduction p.box).pull (L.porous.relay.af.sub (A.airRoom s p true))
      (L.reduction p.box).pull (L.porous.relay.af.sub (A.airRoom s p false)) =
        B.airRoom s p false ∧
      (airTurn s f.scalar p.box).push (B.airRoom s p false) = low ∧
      (airTurn s g.scalar p.box).pull (B.airRoom s p true) = low) :
    Nonempty (A.Closeup B s h r) := by
  classical
  have u p (hp : A.AtAperture B s h p) :
      L.porous.relay.Aperture hp.2.1.good.sq hp.2.2.good.sq (L.reduction p.box) := by
    refine ⟨L.epic _,?_,?_⟩
    · rw [hp.2.1.good.sq_hi,hp.2.2.good.sq_hi]
      exact (m p hp).1
    · rw [hp.2.1.good.sq_lo,hp.2.2.good.sq_lo]
      apply le_trans _ (m p hp).2.2.le
      exact le_air_pull (v := forms M p.box) (B.rate p true) g.scalar
  refine ⟨L.porous.relay.ray, L.porous.relay.step_scales _ _ L.porous.law,
    fun p => if hp : A.AtAperture B s h p then (u p hp).down else 0, f,g,?_,?_⟩
  · intro p q hp hq e l n
    simp only [hp,hq,dite_eq_left]
    apply (u p hp).natural (u q hq) _
      (hp.2.1.square hq.2.1 l) (hp.2.2.square hq.2.2 n)
    rw [← Viewer.tape_airMap, ← Viewer.tape_airMap, mask]
    exact L.natural _
  · intro p hp i j l n hf hg
    simp only [hp,dite_eq_left]
    apply (u p hp).cuffs (hp.2.2.square hp.2.2 l) (hp.2.2.square hp.2.2 n)
    · rw [hp.2.1.good.sq_lo,hp.2.2.good.sq_hi,hf.air]
      exact (m p hp).2.1
    · rw [hp.2.1.good.sq_lo,hp.2.2.good.sq_lo,hg.air]
      exact (m p hp).2.2
    · rw [hg.air,hf.air]
      exact airTurn_comm _ _ _ _

lemma Telescopes.closeup (u : A.Telescopes B s h r) (b : Reckons s B.lamp) :
    Nonempty (A.Closeup B s h r) := by
  classical
  obtain ⟨mask,r0,f,g,Q,K,ae,hf,hg,h⟩ := u
  obtain ⟨c,w⟩ : ∃ c : ∀ i, PrefixLens.Cell (A.lamp i) (B.lamp i), ∀ᶠ i in s.U.f,
      ∃ t : Lamp.Prefix (A.lamp i) (B.lamp i) r K,
        c i = t.cell ∧ ∀ d k X, t.dial.copy t.eq ((A.duo.cut d k).cut i X) = (Q d k).cut i X := by
    suffices ∀ (P : ∀ i, PrefixLens.Cell (A.lamp i) (B.lamp i) → Prop),
        (∀ᶠ i in s.U.f, ∃ x, P i x) →
          ∃ c : ∀ i, PrefixLens.Cell (A.lamp i) (B.lamp i), ∀ᶠ i in s.U.f, P i (c i) by
      refine this (fun i c => ∃ t : Lamp.Prefix (A.lamp i) (B.lamp i) r K,
        c = t.cell ∧ ∀ d k X, t.dial.copy t.eq ((A.duo.cut d k).cut i X) = (Q d k).cut i X) ?_
      filter_upwards [ae] with i yi
      obtain ⟨t,e⟩ := yi
      exact ⟨t.cell,t,rfl,e⟩
    intro P hP
    exact ⟨fun i => Classical.epsilon (P i), hP.mono fun i => Classical.epsilon_spec⟩
  let L : PrefixLens s A.lamp B.lamp r K := ⟨c,w.mono (by rintro i ⟨t,y,_⟩; exact ⟨t,y⟩),r0⟩
  refine iris mask L f g fun p hp => ?_
  let d := p.tag.yaw
  have R := b hp.1.swarm hp.2.2.auth
  obtain ⟨t,e,k⟩ := h _ d hp.1.live
  have eq (j : Bool) := L.claim (A.rate p j) (Q d j) (by
    filter_upwards [w] with i y
    obtain ⟨a,u,z⟩ := y
    exact ⟨a,u,z d j⟩) (forms M p.box)
  exact ⟨(eq false).trans (t.claim R),
    (((eq true).trans (e.claim R)).trans (R.air_push _ hf)).symm,
    (((eq true).trans (k.claim R)).trans (R.air_pull _ hg)).symm⟩

end Office

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
