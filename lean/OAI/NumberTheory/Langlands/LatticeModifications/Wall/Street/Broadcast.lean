module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Note
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Decode
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Cleared.Decoded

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

lemma Radio.decoded (ρ : Radio c M u k) [PerfectRing A R.p]
    (hr : u.ideal.val x ≤ Ideal.span {d.r})
    {C : Type} [CommRing C] (p : d.Slip k →+* C)
    (hp : p ((d.token k).pay (d.bar (frequency c M x))) = 0) :
    ∃ v, Decode (ρ.note hr p) v := by
  obtain ⟨y, hy⟩ := ρ.medium.sound x
  obtain ⟨g, _, he⟩ := ρ.spark hr p hy
  rw [←he]
  exact Cleared.decoded _ (p.comp (d.token k).pay) hp _

abbrev pier (r : A) : Dock R.p A := ⟨r, coin _⟩

open Clip (Probe Tank Through)
variable {C D : Tank R} {r : A} {ψ : WittVector R.p A →+* C}

abbrev Listening (c : S.Center) (M : Model O T) (u : EStamp M.gd)
    (x : M.space A) (r : A) (ψ : WittVector R.p A →+* C) :=
  Probe T c.peg M.param u x r ψ

lemma Medium.listening (m : Medium c M u k)
    (q : Listening c M u x d.r ψ) :
    ∃ p : d.Slip k →+* C, p.comp (d.print k) = ψ := by
  let g := d.fund.lift ψ q.kill
  have hz : g (d.bar (frequency c M x)) = 0 :=
    (d.fund.lift_pay ψ q.kill _).trans q.tag
  have hp := map_dvd g (m.dvd q.divides)
  rw [hz, zero_dvd_iff] at hp
  refine ⟨(d.token k).lift g hp, RingHom.ext fun w => ?_⟩
  exact ((d.token k).lift_pay g hp _).trans (d.fund.lift_pay ψ q.kill w)

lemma switch_off (q : Listening c M u x d.r ψ)
    (p : d.Slip k →+* C) (hp : p.comp (d.print k) = ψ) :
    p ((d.token k).pay (d.bar (frequency c M x))) = 0 :=
  (RingHom.congr_fun hp _).trans q.tag

namespace Radio

variable (ρ : Radio c M u k)

lemma exists_broadcast (q : Listening c M u x r ψ) :
    letI := q.perfect
    ∃ v, ∀ p : (pier r).Slip k →+* C, p.comp ((pier r).print k) = ψ →
      Decode (ρ.note (d := pier r) q.divides p) v := by
  let := q.perfect
  obtain ⟨p,hp⟩ := ρ.medium.listening (d := pier r) q
  obtain ⟨v,hv⟩ := ρ.decoded (d := pier r) q.divides p (switch_off (d := pier r) q p hp)
  refine ⟨v, fun p' hp' => ?_⟩
  have : p = p' := RingHom.ext ((pier r).print_surj k |>.forall.mpr
    (RingHom.congr_fun (hp.trans hp'.symm)))
  subst p'; exact hv

def broadcast (q : Listening c M u x r ψ) : c.profile.Cast c.a C :=
  (ρ.exists_broadcast q).choose

lemma decoded_broadcast [PerfectRing A R.p] (q : Listening c M u x d.r ψ)
    (p : d.Slip k →+* C) (hp : p.comp (d.print k) = ψ) :
    Decode (ρ.note q.divides p) (ρ.broadcast q) := by
  obtain ⟨p',hp'⟩ := ρ.medium.listening (d := pier d.r) q
  rw [ρ.move_note (e := pier d.r) q.divides p q.divides p' (𝟙 _) (M.space.map_id x) dvd_rfl]
  · exact (ρ.exists_broadcast q).choose_spec p' hp'
  intro w
  rw [show (𝟙 A : A ⟶ A).hom.toRingHom = .id _ from rfl, WittVector.map_id, RingHom.id_apply]
  exact RingHom.congr_fun (hp.trans hp'.symm) w

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Radio
