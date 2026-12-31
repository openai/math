module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal.Playbill
public import OAI.NumberTheory.Langlands.LatticeModifications.SkySample.SampleTour
public import OAI.NumberTheory.Langlands.LatticeModifications.Festival.Motions
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.TicketBooth
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tour.TourBooth
import OAI.NumberTheory.Langlands.JensenMarks

/-!
# Stages jointly hosting arithmetic motions at a sample
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Festival

open CategoryTheory.Langlands

open ArithmeticShtukas ArithmeticIntersections EN Arith Meters Reel Jensen

variable {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
    [HaveSys] [Full B.R] (f : Festival B T R) {p : Nat.Primes}
    [GenericKit.{0}] [SlopeTensor B.R] [(B.prime p).Central]
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    (s : SkySample (B.prime p) C)
    [f.lift.Sound]

lemma motions_raw {m : Marking B}
    (h : ∀ i, f.sky.reg (f.screen.sample (p := p) i))
    (hm : f.mark ≤ m) (ht : (s.tour m).Valid)
    {S U} (d : Study.Domain S U) :
    (f.soloist s).vocal.Motions (f.choir s.e) S U ((s.tour m).raw S U) :=
  f.motions s h S U _ fun A _ hx =>
    (ht.on d).markOn (mem_graphed s.emb (hm p _ _ _ A hx))

omit [f.lift.Sound] in
private lemma motions_sup {S U g j} (h : (f.soloist s).vocal.Motions (f.choir s.e) S U g)
    (le : g ≤ j) :
    (f.soloist s).vocal.Motions (f.choir s.e) S U j :=
  fun w D _ u d a => (h w D u d a).of_le le

lemma stages [LoomAPI] {m : Marking B}
    (h : ∀ i, f.sky.reg (f.screen.sample (p := p) i))
    (hm : f.mark ≤ m) (ht : (s.tour m).Valid)
    (b : ∃ d, TicketBooth m s.h s.e s.k d) :
    (f.soloist s).vocal.Runs (f.choir s.e) ∧
    (f.soloist s).vocal.Playbill (f.choir s.e) (s.tour m).mixer := by
  obtain ⟨d,b⟩ := b
  constructor
  · intro S U adm o i
    have dom : S.Domain U := ⟨adm,o,i⟩
    exact ⟨_,⟨b.valid dom, b.filmed dom,
      motions_sup f s (motions_raw f s h hm ht dom) le_sup_right⟩,rfl,rfl⟩
  · intro U o i
    obtain ⟨S, gl⟩ := ht.global
    have g := gl.mono o i
    have tie := (s.tour m).tie_sat d (fun _ h => b.tie h) g
    have v := tie.valid b.conv g.adm o g.sub
    have mot := motions_sup f s (motions_raw f s h hm ht g.toDomain) (ht.le_sat g)
    exact ⟨_,⟨v,LoomAPI.filmed b.ready v,motions_sup f s mot le_sup_right⟩,
      rfl,g.adm,g.sub,g.coord, _, le_sup_right, ⟨S,g,rfl⟩, mot⟩

lemma voucher [GraphedAPI] [PaintAPI] [CarryingAPI] [LoomAPI]
    (line : Study.LineFacts (Cyc.K p)) (conv : (FB.system C).Convolution)
    (h : ∀ i, f.sky.reg (f.screen.sample (p := p) i))
    {a : Archive B} {m : Marking B}
    (ar : a.Valid) (hm : f.mark ≤ m) (sound : m.Sound) (joint : m.Joint)
    (hj : Marking.Joint (a.marking ⊔ m)) :
    (s.tour m).Valid ∧
    (∀ ⦃S U⦄, Guitar S U →
      (f.soloist s).vocal.Motions (f.choir s.e) S U ((s.tour m).raw S U)) ∧
    (f.soloist s).vocal.Runs (f.choir s.e) ∧
    (f.soloist s).vocal.Playbill (f.choir s.e) (s.tour m).mixer := by
  have t := s.valid_tour m line conv (sound p) (joint p)
  exact ⟨t, fun _ _ d => f.motions_raw s h hm t d.toDomain,
    f.stages s h hm t (ar.admission m s.h s.e s.k conv (sound p) (hj p))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Festival
