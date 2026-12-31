module

public import OAI.NumberTheory.Langlands.LatticeModifications.FrameRange
public import OAI.NumberTheory.Langlands.LatticeModifications.View

/-! # Approximation API for lattice space -/

@[expose] public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space


variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type) [Finite E]
  [BM (Space k)] [Biv (Space k)]

/-- Restriction at each universal window. -/
class Panorama : Prop where
  rich (l : ℕ) (hl : 0 < l) (N : ℤ) :
    ∃ D : View p k n E, D.l = l ∧ D.r.High N
  lift (D : View p k n E) : ∃ t, D.Lifts t
  duality (D : View p k n E) :
    ∃ (_ : Good D.S) (x : CH D.S), Duality x D.m
  view (D : View p k n E) {N : ℤ} (hi : D.r.High N) {t} (h : D.Lifts t) : Window t N
  bij {S Y U : Space k} {t : S ⟶ latSpace p k n E} {N : ℤ} :
    Window t N → ∀ {f : Y ⟶ latSpace p k n E} {b} (_ : Framed f b)
      {i}, i + b < N →
      ∀ {v : U ⟶ Y} {q : U ⟶ S} (s : IsPullback v q f t), Op.BijBase s {i}


variable [Panorama p k n E]

variable {p k n E} in
lemma Framed.reading {Y : Space k} {f : Y ⟶ latSpace p k n E} {b}
    (hf : Framed f b) (D : View p k n E) {N : ℤ} (hi : D.r.High N)
    {t} (h : D.Lifts t) : D.Reading N t f b := by
  obtain ⟨_,-⟩ := Panorama.duality D
  have s := pb.isPullback f t
  have := hf.rep s
  refine ⟨this,?_⟩
  intro _ x d i e
  have he : Set.BijOn (fun α => α.eval x) (Op.piece (pb.snd f t) {i}) (grade (pb f t) (D.m-i)) := by
    refine ⟨fun _ ha => (ha i rfl).eval d.degree,fun _ _ _ _ h => d.ext h,fun y hy => ?_⟩
    obtain ⟨α,rfl,hα⟩ := d.graded_surj (pb.snd f t) hy
    exact ⟨α,Op.mem_piece_singleton.mpr (by simpa using hα),rfl⟩
  rw [show {α : Op f | α.HasDegree i} = Op.piece f {i} from
    Set.ext (fun _ => Op.mem_piece_singleton.symm)]
  exact (he.comp (Panorama.bij (Panorama.view D hi h) hf e s)).congr fun α _ =>
    DFunLike.congr_fun (Op.base_eval α s) x


lemma Panorama.theorem [Framing p k n E] [Panorama p k 1 (E × Fin n)] :
    ViewTheorem p k n E where
  rich := Panorama.rich
  lift := Panorama.lift
  duality := Panorama.duality
  read D _ hi _ h := ⟨Framing.unit.reading D hi h,
    fun u => (Framing.chain u).reading D hi h, fun u v => (Framing.pair u v).reading D hi h⟩
  split D _ hi _ h := ⟨fun u => (Framing.chain u).split.reading D hi h,
    fun u v => (Framing.pair u v).split.reading D hi h⟩

end OAI.NumberTheory.Langlands.LatticeModifications
