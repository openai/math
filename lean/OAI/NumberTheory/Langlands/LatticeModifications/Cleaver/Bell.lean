module
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Watch
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Links

/-! # Diagonal incidence through a roll frame -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open PIT _root_.CategoryTheory DG

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
variable {B : Playbill M D ι} {i j : B.seeds.Obj} {p q : B.edict.Packet}

def zigzag (e : B.seeds.edge i j) (p q : B.edict.Packet) (f : MX M p.val.box q.val.box) :=
  (B.edgeMX e p).seq (B.packetMX j p q f)

theorem read_zigzag {b} [CastLaw] (s : B.Stocked b)
    {a : Passage M D} (k : a.Admits B.edict) (r : a.Reads B.reader B.edict.st B.edict.head)
    (e : B.seeds.edge i j) {f} (g : B.edict.program.Go false p.val q.val f)
    (h : B.roll.live i p) (k' : B.roll.live j p) (l : B.roll.live j q) :
    a.pass false (B.plate i p.val) (B.plate j q.val) (zigzag e p q f) ∧
    B.reader.map (B.plate i p.val) (B.plate j q.val) (zigzag e p q f) =
      B.roll.stroke e p ≫ B.roll.map j (B.edict.program.arrow p q f) := by
  rw [s.cast.map _ g k' l]
  exact r.seq (s.lit h) (s.lit k') (s.lit l)
    (s.cast.pass k e p h k') (s.toSetup.pass_packet k k' l g)

theorem bell {G : Graph} {T A C E : Type} [SmallCategory T] [SmallCategory A]
    [SmallCategory C] [SmallCategory E] (H : A ⥤ C)
    (R : Roll G T A) (x : G.Rep E) (V : E ⥤ T ⥤ C)
    (F : (R.post H).Frame (x.post V))
    {a b} (e : G.edge a b) {t u} (g : t ⟶ u)
    (h : R.live a t) (k : R.live b t) (l : R.live b u) :
    Links ((F.vertex _).iso _ h) ((F.vertex _).iso _ l)
      (doubleStep V (x.map e) g) (H.map (R.stroke e t ≫ R.map b g)) := by
  let i := (F.vertex _).iso _ k
  rw [H.map_comp]
  exact Links.comp (b := i) (F.naturality e t h k) ((F.vertex _).naturality g k l)

variable {A : Mint B.reader.heart}

abbrev Reel (A : Mint B.reader.heart)
    (ρ : B.seeds.Rep (B.test.Rep A.metal.C).Obj) :=
  (B.roll.post A.up).Frame (ρ.post (B.test.observe A.metal.C))

variable {ρ : B.seeds.Rep (B.test.Rep A.metal.C).Obj}

abbrev Reel.coin (F : Reel A ρ) (h : B.roll.live i p) :
    ((B.test.curtain.view A.metal.C).obj (ρ.obj i)).obj p ≅
      A.up.obj (B.reader.obj (B.plate i p.val)) :=
  (F.vertex i).iso p h
theorem Reel.chime {b} [CastLaw] (s : B.Stocked b)
    (F : Reel A ρ) (e : B.seeds.edge i j) {f}
    (g : B.edict.program.Go false p.val q.val f)
    (h : B.roll.live i p) (k : B.roll.live j p) (l : B.roll.live j q) :
    Links (F.coin h) (F.coin l)
      (doubleStep (B.test.curtain.view A.metal.C) (ρ.map e) (B.edict.program.arrow p q f))
      (A.up.map (B.reader.map (B.plate i p.val) (B.plate j q.val) (zigzag e p q f))) := by
  obtain ⟨a, v, r⟩ := s.verified.via
  exact ((bell A.up B.roll ρ _ F e _ h k l).from_eq (watch ..)).into
    (congrArg A.up.map (read_zigzag s v.toAdmits r e g h k l).2)

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
