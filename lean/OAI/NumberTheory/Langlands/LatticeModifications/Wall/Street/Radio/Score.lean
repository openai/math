module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Baton
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Note
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.TuneAct
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Truncate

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

namespace Radio

variable (ρ : Radio c M u k)

lemma post_eq [PerfectRing A R.p] {a : M.gd.arr A} {x' : M.space A} (e : M.gd.Edge a x x')
    (h h') :
    ρ.send x' h' * post c.i ρ.medium.le a.actor = ρ.send x h := by
  rcases e with ⟨rfl,rfl⟩
  exact ρ.postLaw ..

variable [PerfectRing A R.p] (a : M.gd.arr A)
    {m : S.Actor ⊤ A} (hm : m.Fits (M.input.app a.src)) (h : Actor.lower le_top m = a.actor)
    (hr : u.ideal.val a.src ≤ Ideal.span {d.r})
    (hr' : u.ideal.val (M.gd.tgt.app a) ≤ Ideal.span {d.r})

omit [PerfectRing A R.p] in
include h in
lemma glow_act [PerfectRing B R.p] (f : A ⟶ B) (hf : f d.r = 0) :
    ρ.glow hr' f hf *
        Gauge.map (JetRing.of.comp (d.special f.hom.toRingHom hf)) (d.bat c.i hm).close =
      ρ.glow hr f hf := by
  rw [post_bat c.i ρ.medium.le, h]
  exact ρ.post_eq (a := M.gd.arr.map f a) ⟨rfl, M.gd.tgt.naturality f a⟩ _ _

variable {C : Type} [CommRing C] (p : d.Slip k →+* C)
    (hp : p ((d.token k).pay (d.bar (frequency c M a.src))) = 0)

include hp
include h in
lemma act_note :
    (ρ.note hr p).Encore (ρ.note hr' p) ∧ ∀ b, (ρ.note hr' p).brow b *
      Mosaic.send (p.comp (d.token k).pay)
        (Actors.left (d.pulse R.σ) (b.val.vertex 0) (d.bat c.i hm) b.val.factor)
      = (ρ.note hr p).brow b := by
  obtain ⟨y, hy⟩ := ρ.medium.sound a.src
  have hz : frequency c M (M.gd.tgt.app a) = frequency c M a.src :=
    congrArg (fun t => T.eval t _) (M.param.inv (a := a) ⟨rfl,rfl⟩).symm
  have hy' := Sound.act a hm h hy
  have hc := ρ.medium.clear _ d hr' _ hy'
  rw [hz] at hc
  exact Spark.act (d.bat c.i hm) (fun j => key_frequency ρ.medium.solid _)
    (Dock.part_act hm y) (ρ.glow_act a hm h hr hr') (ρ.spark hr p hy)
    ((ρ.spark hr' p hy').replace (h' := hc) (congrArg _ hz) rfl) hp

lemma encore_note :
    (ρ.note hr p).Encore (ρ.note hr' p) := by
  obtain ⟨m, hm, h⟩ := liftActor ρ.medium.lt le_top a.fits
  exact (ρ.act_note a hm h hr hr' p hp).1

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Radio
