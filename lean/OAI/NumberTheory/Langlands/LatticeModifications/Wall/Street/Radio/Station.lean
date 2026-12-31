module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Broadcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Theatre
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Radio.Score

/-!
# Through depth laid out
-/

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
open Clip (Probe Tank Through)
variable {C D : Tank R} {r : A} {ψ : WittVector R.p A →+* C}

namespace Radio

variable (ρ : Radio c M u k)

lemma invariant {x' : M.space A} {a} (edge : M.gd.Edge a x x')
    (q : Listening c M u x r ψ) (q' : Listening c M u x' r ψ) :
    ρ.broadcast q = ρ.broadcast q' := by
  let := q.perfect
  rcases edge with ⟨rfl,rfl⟩
  let d := pier r
  obtain ⟨p,hp⟩ := ρ.medium.listening (d := d) q
  have h := ρ.encore_note (d := d) a q.divides q'.divides p (switch_off (d := d) q p hp)
  exact ((ρ.decoded_broadcast (d := d) q p hp).encore h).unique
    (ρ.decoded_broadcast (d := d) q' p hp)

lemma natural {x' : M.space B} {r' : B} {ψ' : WittVector R.p B →+* D}
    (f : A ⟶ B) (g : C ⟶ D)
    (q : Listening c M u x r ψ) (q' : Listening c M u x' r' ψ')
    (hx : M.space.map f x = x') (hr : r' ∣ f r)
    (comm : ∀ w, g (ψ w) = ψ' (WittVector.map f.hom.toRingHom w)) :
    Cast.map g.hom.toRingHom (ρ.broadcast q) = ρ.broadcast q' := by
  let := q.perfect; let := q'.perfect
  let d := pier r; let e := pier r'
  obtain ⟨p,hp⟩ := ρ.medium.listening (d := d) q
  obtain ⟨p',hp'⟩ := ρ.medium.listening (d := e) q'
  have he := (ρ.decoded_broadcast (d := d) q p hp).map g.hom.toRingHom
  rw [ρ.map_note, ρ.move_note (d := d) (e := e) q.divides _ q'.divides p' f hx hr] at he
  · exact he.unique (ρ.decoded_broadcast (d := e) q' p' hp')
  rw [←hp, ←hp'] at comm
  exact comm

def through : Through T c.peg M.param u (theatre c) where
  point := ρ.broadcast
  naturality f g := ρ.natural f g
  inv := ρ.invariant

lemma same {O' : Layer S} {M' : Model O' T} {u' : EStamp M'.gd}
    (ρ' : Radio c M' u' k) {x' : M'.space A}
    (q : Listening c M u x r ψ) (q' : Listening c M' u' x' r ψ)
    (hp : M.param.val x = M'.param.val x')
    {y} (hy : Sound M x y) (hy' : Sound M' x' y)
    (he : ∀ {B : R.Alg} [PerfectRing B R.p] (f : A ⟶ B), f r = 0 →
      ∀ h h', ρ.send (M.space.map f x) h = ρ'.send (M'.space.map f x') h') :
    ρ.through.point q = ρ'.through.point q' := by
  let := q.perfect
  let d := pier r
  obtain ⟨p,h⟩ := ρ.medium.listening (d := d) q
  have hu := ρ.decoded_broadcast (d := d) q p h
  rw [ρ.same_note (d := d) q.divides p ρ' q'.divides hp hy hy' he] at hu
  exact hu.unique (ρ'.decoded_broadcast (d := d) q' p h)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Radio
