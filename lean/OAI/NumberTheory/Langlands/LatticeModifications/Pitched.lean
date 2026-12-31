module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.AudibleMap
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.TileReg
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Center
import OAI.NumberTheory.Langlands.LatticeModifications.JetLift
import OAI.NumberTheory.Langlands.WittVector.Unit

/-!
# Centers at pitched hot legs

In a rattle, frame-invariant ideals attached to each active slot.
Also a condition on input spacing: any regular element c dividing both
inputs and associated to their difference yields a good tile.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG CategoryTheory
open _root_.WittVector (constantCoeff teichmuller)

namespace Exchange

variable {A B : Type} [CommRing A] [CommRing B]

structure Pitch (ql qr t : A) : Prop where
  reg : IsRegular t
  dvd_left : t ∣ ql
  dvd_right : t ∣ qr
  assoc : Associated t (qr - ql)

variable {ql qr t : A}

lemma Pitch.map (h : Pitch ql qr t) (f : A →+* B) (r : IsRegular (f t)) :
    Pitch (f ql) (f qr) (f t) :=
  ⟨r,map_dvd f h.dvd_left,map_dvd f h.dvd_right, by
    rw [← map_sub]
    exact h.assoc.map f⟩

lemma Pitch.tile (h : Pitch ql qr t)
    (p : ℕ) [Fact p.Prime] [ZeroCast A p] [PerfectRing A p] :
    ∃ T : Tile p A, T.t = t ∧ T.Good ∧
      T.γ = p - teichmuller p ql ∧ T.α = p - teichmuller p qr := by
  obtain ⟨l,rfl⟩ := h.dvd_left
  obtain ⟨r,rfl⟩ := h.dvd_right
  have hu : IsUnit (r - l) := by
    obtain ⟨u,e⟩ := h.assoc
    exact ⟨u,h.reg.left (by dsimp only; rw [e,mul_sub])⟩
  let T : Tile p A := ⟨t,teichmuller p l,teichmuller p r⟩
  have eg : T.γ = p - teichmuller p (t*l) := by rw [map_mul]; rfl

  have ea : T.α = p - teichmuller p (t*r) := by rw [map_mul]; rfl
  refine ⟨T,rfl,⟨h.reg, ?_, eg.symm ▸ standard_regular _,ea.symm ▸ standard_regular _⟩,
    eg,ea⟩
  apply (WittVector.isUnit_iff_coeff_zero _).mpr
  change IsUnit (constantCoeff (teichmuller p r - teichmuller p l))
  simpa only [map_sub,WittVector.constantCoeff_apply,WittVector.teichmuller_coeff_zero]

end Exchange

namespace Wall.Shape.Rattle

open Profile Exchange JetRing

variable {R : Roster} {S : Shape R} (r : S.Rattle)
  {i : R.I} {a : TipData R.n R.E}
  {A B : R.Alg} {q : S.inputs A} {t : R.Coord A}
  {l m : ℕ∞}

abbrev Pitched (h : (r.tip i).info = some a) (q : S.inputs A) (t : R.Coord A) :=
  Pitch (q (r.left h)) (q (r.right h)) t

def hotG (h : (r.tip i).info = some a) (x : S.atlas m A) :
    Gauge R.n R.E (R.Jet m A) :=
  (x i).before (.inl ((r.tip i).snd h))

def coreIdeal (h : (r.tip i).info = some a) (p : 0 < m) (t : R.Coord A)
    (x : S.atlas m A) : Ideal (R.Coord A) :=
  center a.x a.y t (Gauge.map (residue p) (r.hotG h x))

variable {r}

lemma spaced_of_pitched (hp : ∀ i a (h : (r.tip i).info = some a), ∃ t, r.Pitched h q t) :
    r.Spaced q := by
  intro i a h
  obtain ⟨_,p⟩ := hp i a h
  obtain ⟨T,-,g⟩ := p.tile R.p
  exact ⟨T,g⟩

variable (h : (r.tip i).info = some a) (p : 0 < m)

lemma pitched_map (hp : r.Pitched h q t) (f : A ⟶ B)
    (reg : IsRegular (core.map R.p f t)) :
    r.Pitched h (S.inputs.map f q) (core.map R.p f t) :=
  hp.map (core.map R.p f).hom.toRingHom reg

lemma pitched_symm {q' : r.dst.inputs A} (hp : r.Pitched h q t) (e : r.Matches q q') :
    r.symm.Pitched ((r.tip i).symm_some h) q' t := by
  rw [Pitched,← perm_left _ h,← perm_right _ h,← e,← e]
  exact ⟨hp.reg,hp.dvd_right,hp.dvd_left,hp.assoc.trans
    ⟨-1,by simp⟩⟩

variable (t) (x : S.atlas m A)

lemma map_coreIdeal (f : A ⟶ B) :
    (r.coreIdeal h p t x).map (core.map R.p f).hom.toRingHom =
      r.coreIdeal h p (core.map R.p f t) ((S.atlas m).map f x) := by
  rw [coreIdeal,map_center,coreIdeal]
  congr 1
  symm
  exact congrArg (fun φ => Gauge.map φ (r.hotG h x))
    (show (residue p).comp (R.jetMap _ f) =
      (core.map R.p f).hom.toRingHom.comp (residue p) from RingHom.ext
        (residue_map p (core.map R.p f).hom.toRingHom))

lemma coreIdeal_forget (le : l ≤ m) (pos : 0 < l) :
    r.coreIdeal h pos t ((S.forget le).app x) =
      r.coreIdeal h (pos.trans_le le) t x := by
  unfold coreIdeal
  congr 1
  exact congrArg (fun φ => Gauge.map φ (r.hotG h x))
    (show (residue pos).comp (lower le) = residue (pos.trans_le le) from
      RingHom.ext (residue_lower pos le))

lemma t_mem_coreIdeal : t ∈ r.coreIdeal h p t x :=
  Ideal.subset_span (Set.mem_insert ..)

private lemma residue_tag (z : R.Coord A) :
    residue p (R.tag m z) = -z := by
  rw [Ground.tag,residue_of]
  change constantCoeff ((R.p : WittVector R.p (R.Coord A)) - teichmuller R.p z) = _
  rw [map_sub,map_natCast,ZeroCast.eq_zero,zero_sub,WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero]

lemma coreIdeal_act {u : S.Actor m A} (hu : u.Fits q)
    (dl : t ∣ q (r.left h)) (dr : t ∣ q (r.right h)) :
    r.coreIdeal h p t (hu.act x) = r.coreIdeal h p t x := by
  let P := Tip.leftEdge h (Changes.Fit.actor hu i)
  let Q := Tip.rightEdge h (Changes.Fit.actor hu i)
  have e : P.dst * r.hotG h x = r.hotG h (hu.act x) * Q.src :=
    Tip.governs (twist R m A) h (u := Changes.Fit.actor hu i)
      (x := x i) (x' := hu.act x i) rfl 1 1
  symm
  unfold coreIdeal
  apply invariant a.ry (dvd_neg.mpr dl) (dvd_neg.mpr dr)
    (Step.Edge.map (residue p) (residue_tag p _) P)
    (Step.Edge.map (residue p) (residue_tag p _) Q)
  change Gauge.map (residue p) P.dst * _ = _ * Gauge.map (residue p) Q.src
  rw [← map_mul,← map_mul,e]

end Wall.Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications
