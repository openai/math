module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Radio.Station

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Profile Mosaic
variable {A B : R.Alg}
  {O : Layer S} {T : Trait S} {M : Model O T} {c : S.Center}
  {u : EStamp M.gd} {x : M.space A} {d : Dock R.p A} {k : ℕ}

open _root_.WittVector
abbrev Airwave (c : S.Center) (M : Model O T) (u : EStamp M.gd) (x : M.space A) :=
  Listening c M u x 0 constantCoeff (C := restrictAlg constantCoeff A)

namespace Radio
variable (ρ : Radio c M u k)

include ρ in
lemma pitch (q : Airwave c M u x) :
    ∃ p : (pier (0 : A)).Slip k →+* A, p.comp ((pier 0).print k) = constantCoeff :=
  ρ.medium.listening (d := pier 0) q

lemma has (q : Airwave c M u x) :
    letI := q.perfect
    ∃ s, ∀ p : (pier (0 : A)).Slip k →+* A,
      p.comp ((pier 0).print k) = constantCoeff →
      s = ρ.note (d := pier 0) q.divides p := by
  have := q.perfect
  obtain ⟨z,hz⟩ := ρ.medium.listening (d := pier 0) q
  refine ⟨ρ.note (d := pier 0) q.divides z, fun p hp => congrArg (ρ.note (d := pier 0) _)
    ((RingHom.cancel_right ((pier 0).print_surj k)).mp (hz.trans hp.symm))⟩

def riff (q : Airwave c M u x) : Stave c.profile c.a A :=
  (has ρ q).choose

lemma riff_eq [PerfectRing A R.p] (q : Airwave c M u x)
    (p : (pier (0 : A)).Slip k →+* A) (hp : p.comp ((pier 0).print k) = constantCoeff) :
    ρ.riff q = ρ.note (d := pier 0) q.divides p :=
  (has ρ q).choose_spec _ hp

lemma riff_decode (q : Airwave c M u x) :
    Decode (ρ.riff q) (ρ.through.point q) := by
  obtain ⟨p,hp⟩ := ρ.medium.listening (d := pier 0) q
  have := q.perfect
  rw [ρ.riff_eq q p hp]
  exact ρ.decoded_broadcast q p hp

lemma riff_nat (f : A ⟶ B) {y} (e : M.space.map f x = y)
    (q : Airwave c M u x) (r : Airwave c M u y) :
    (ρ.riff q).map f.hom.toRingHom = ρ.riff r := by
  obtain ⟨p,hp⟩ := ρ.pitch q
  obtain ⟨z,hz⟩ := ρ.pitch r
  have := q.perfect
  have := r.perfect
  rw [ρ.riff_eq q p hp, ρ.riff_eq r z hz, ρ.map_note]
  refine ρ.move_note _ _ _ _ f e (show (0:B) ∣ f 0 by rw [map_zero]) (fun w => ?_)
  rw [RingHom.comp_apply, ← RingHom.comp_apply p, ← RingHom.comp_apply z,hp,hz]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Radio
