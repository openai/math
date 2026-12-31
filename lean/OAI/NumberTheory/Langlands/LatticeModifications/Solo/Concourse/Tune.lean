module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Concourse.Clamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Consensus
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Bias
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Dart
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome

/-!
# A short way from earlier to rich

Given a spot on an earlier palette:
one can enlarge the deck there compatibly and admit both
the given reading and a reading at a pad that also
works for the rich one. Both inclusions are even
isomorphisms on the bare categories.

Thus to actually reach a rich reading we need just this
joint deck (still on the earlier palette), then entry
at that pad.

Also orientation criterion on every weave; reduces the
price comparison to `Oriented.shows`.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Concourse
open ArithmeticIntersections Arith Supply Emission Rush _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.CategoryTheory
set_option autoImplicit false

open scoped Classical

private lemma broadenDeck {I : Type} {U : UFrame I} {d : Deck U} {G F : Face}
    (w : d.Under F) (z : d.Covers G) :
    ∃ e, d ⊆ e ∧ e.Under F ∧ e.Covers G ∧
      e.last.tempo ≤ d.last.tempo ∧ F ⊆ e.last.shape := by
  obtain ⟨k,h⟩ := Infinite.exists_notMem_finset (d.image Card.name)
  let b : Card U := ⟨d.last.tempo,F,k⟩
  have name {a : Card U} (m : a ∈ d) : a.name ≠ b.name :=
    fun t => h (Finset.mem_image.mpr ⟨a,m,t⟩)
  have le {a} (m : a ∈ d) : a ≤ b := ⟨(w.valid.le_last m).1, w.sub a m⟩
  have m := w.valid.last_mem w.nonempty
  let e : Deck U := insert b d
  have v : e.Valid := by
    constructor
    · intro i x j y h
      rcases Finset.mem_insert.mp x with rfl | x <;>
        rcases Finset.mem_insert.mp y with rfl | y
      · rfl
      · exact (name y h.symm).elim
      · exact (name x h).elim
      · exact w.valid.names x y h
    · unfold e; rw [Finset.forall_mem_insert]; exact ⟨w.valid.tempo d.last m,w.valid.tempo⟩
    · intro i x j y
      rcases Finset.mem_insert.mp x with rfl | x <;>
        rcases Finset.mem_insert.mp y with rfl | y
      · exact .inl le_rfl
      · exact .inr (le y)
      · exact .inl (le x)
      · exact w.valid.chain _ x _ y
    · intro i x j y
      rcases Finset.mem_insert.mp x with rfl | x <;>
        rcases Finset.mem_insert.mp y with rfl | y
      · exact w.valid.sep d.last m d.last m
      · exact w.valid.sep d.last m _ y
      · exact w.valid.sep _ x d.last m
      · exact w.valid.sep _ x _ y
  have t : b ∈ e := Finset.mem_insert_self ..
  have n : e.Nonempty := ⟨_,t⟩
  refine ⟨e, Finset.subset_insert _ _, ⟨v,n, ?_, ?_⟩, ?_, ?_, (v.le_last t).2⟩
  · unfold e; rw [Finset.forall_mem_insert]; exact ⟨(w.shape _ m).mono (le m).2,w.shape⟩
  · unfold e; rw [Finset.forall_mem_insert]; exact ⟨le_rfl,w.sub⟩
  · unfold Deck.Covers e; rw [Finset.forall_mem_insert]; exact ⟨w.covered z,z⟩
  · rcases Finset.mem_insert.mp (v.last_mem n) with eq | mem
    · rw [eq]
    · exact (le mem).1

private lemma more [Theme.GrowLaw] {I : Type} {S : Theme I} {U : UFrame I}
    {d e : Deck U} {F} {P : S.Patch} {m : S.Records}
    (s : d ⊆ e) (t : d.Nonempty) (w : e.Under F) (c : Agenda.Can P.agenda e)
    (a : P.OK d m) :
    ∃ n, P.OK e n ∧ Theme.Agree d m n := by
  obtain ⟨n,g,h⟩ := Theme.GrowLaw.extend
    (A := P) w.valid w.nonempty c {(d,m)}
    (by simpa using And.intro s (And.intro t a.toOK))
    (by intro x hx y hy
        obtain rfl := Finset.mem_singleton.mp hx
        obtain rfl := Finset.mem_singleton.mp hy
        exact fun _ => (Theme.agree_equivalence _).refl _)
  exact ⟨_,g,h (d,m) (Finset.mem_singleton_self _)⟩

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Serre.Available.{0}]
  {W : Palace S} [W.Installed] {x : Concourse W} {G : Face}

lemma Open.covered [Theme.GrowLaw] (p : x.Open) (A : x.Spot G) :
    ∃ B : x.Spot G, A.Weaves B ∧ B.tempo ≤ A.tempo ∧
      ∃ i, B.Last i ∧ x.Fits x.ambient i := by
  obtain ⟨e,s,w,z,t,l⟩ := broadenDeck A.act.under A.act.covers
  obtain ⟨m,g,h⟩ := more s A.act.under.nonempty w (p.dawn.can w) A.act.ok
  let B : x.Spot G := ⟨e,m,A.thin, ⟨A.act.ne,w,z⟩,g,A.act.wide⟩
  obtain ⟨i,r⟩ := B.has_last
  have pal : x.ambient ⊆ i.card.shape := by rw [r.top]; exact x.sub.trans l
  refine ⟨B, ⟨.self ..,s,h⟩, t,i,r, ?_⟩
  have f := r.fit
  refine ⟨⟨⟨pal,f.pal.2⟩, f.valid, f.time, ?_, f.top⟩, f.works⟩
  intro a ha
  obtain rfl := Finset.mem_singleton.mp ha
  exact ⟨i.pal,⟨pal,f.pal.2⟩,le_rfl,rfl⟩

lemma Program.oriented [Reamp.{0}] [Payroll W] [BookLaw] [SealLaw] [DayLaw]
    {g : Rise x.P.l Unit} {z : g.Tags} {d : Diadem g} {k : Crown d} {u : ℕ} {c : Census}
    (p : x.Program z u k c) (bias : Bias W c)
    {K : Face} {A : x.Spot G} {B : x.Spot K} (w : A.Weaves B) :
    x.P.Oriented A.venue B.venue (A.next B) :=
  let a := p.admission w
  let b := (bias.cut (B.thin.brief p.brief) w.thin).width x.mode x.high B.act
  ⟨a.source.staffed,a.target.staffed,a.points.toPassport,a.admits,b.nominal⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Concourse
