module

public import OAI.NumberTheory.Langlands.LatticeModifications.SizeBasic

/-!
# Base change for meromorphic tail frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open AlgebraicGeometry.Langlands

open _root_.OAI.NumberTheory.Langlands.Witt Shape Profile

section

variable {n : ℕ} {E : Type} {P : Profile n E}
  {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  {B S : Type} [CommRing B] [CommRing S] [Algebra B S]
  {D : Tags P A R} {D' : Tags P B S}

-- Direct computation to keep dependencies low.
private lemma natural (x : D.Framed) (f : Tags.Hom D D') (i : P.Panel) :
    (x.map f).prev i * Gauge.map (algebraMap B S) ((x.map f).data.before i) =
      Gauge.map f.ambient (x.prev i * Gauge.map (algebraMap A R) (x.data.before i)) := by
  rw [map_mul]
  congr 1
  · cases i
    · exact Tags.Framed.map_latFrame ..
    · exact (map_one (Gauge.map _)).symm
  · ext; exact (f.square _).symm

end

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F} {Q : Osc F} {Q' : Osc F}

namespace MerTune

lemma tail_map (u : C.MerTune Q) (f : Osc.Hom Q Q') (i) :
    (u.map f).tail i = Gauge.map f.mf (u.tail i) :=
  natural (u i.1) (C.merTagsHom f i.1) i.2

variable {C' : Scene S F} {u : C.MerTune Q} {v : C'.MerTune Q} {δ : ℝ} {N : ℕ}

lemma Agrees.map (h : u.Agrees v δ) (f : Osc.Hom Q Q') :
    (u.map f).Agrees (v.map f) δ :=
  ⟨h.tag,
    fun i j => (h.before i j).map _ f.wb_bound,
    fun i => (h.last i).map _ f.wb_bound,
    fun i => (h.close i).map _ f.mf_bound,
    fun i => by rw [tail_map, tail_map]; exact (h.tail i).map _ f.mf_bound⟩

lemma Size.map (h : u.Size δ) (f : Osc.Hom Q Q') : (u.map f).Size δ :=
  ⟨h.nonneg,
    ⟨fun i j => (h.data.before i j).map _ f.wb_bound,
      fun i => (h.data.last i).map _ f.wb_bound⟩,
    fun i => (h.close i).map _ f.mf_bound,
    fun i => by rw [tail_map]; exact (h.tail i).map _ f.mf_bound⟩

lemma Attached.map {i} {d : Dock R.n R.E Q} (h : u.Attached i d) (f : Osc.Hom Q Q') :
    (u.map f).Attached i (d.map f) :=
  congrArg (Coset.map f.wb f.mf f.mf_algebraMap) h

lemma Harbor.map (h : u.Harbor δ N) (f : Osc.Hom Q Q') : (u.map f).Harbor δ N :=
  ⟨h.nonneg,
    fun i => by rw [tail_map]; exact (h.balanced i).map _ f.mf_bound,
    fun i => by rw [tail_map]; exact (h.pole i).map _ f.mf_bound,
    fun i => by
      obtain ⟨d,hd,pd,ld⟩ := h.dock i
      exact ⟨d.map f, hd.map f, pd.map f, ld⟩⟩

end MerTune

namespace Tune

lemma tail_mer (x : C.Tune Q) (i) :
    x.mer.tail i = Gauge.map MF.of ((x i.1).prev i.2 *
      Gauge.map (algebraMap Q.W Q.Frame) ((x i.1).data.before i.2)) :=
  natural (x i.1) (C.toMer Q i.1) i.2

lemma size_mer (x : C.Tune Q) : x.mer.Size 0 :=
  ⟨le_rfl,
    ⟨fun i j => (Gauge.wb_pole_zero_iff _).mpr ⟨(x i).data.before j,rfl⟩,
      fun i => (Gauge.wb_pole_zero_iff _).mpr ⟨(x i).data.last,rfl⟩⟩,
    fun _ => Gauge.pole_mf_of _,
    fun _ => by rw [tail_mer]; exact Gauge.pole_mf_of _⟩

lemma harbor_mer (x : C.Tune Q) : x.mer.Harbor 0 0 :=
  ⟨le_rfl, fun i => (x.size_mer.tail i).zero_balanced, x.size_mer.tail,
    fun i => ⟨Dock.nil (x.close i), rfl, Dock.pole_nil _, le_refl 0⟩⟩

end Tune

variable {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

lemma FlatArc.harbor (x : C.FlatArc A) : x.path.Harbor 0 0 :=
  x.tune.harbor_mer

variable {B : Type} [NormedCommRing B] [NormedAlgebra F.K B] [IsUltrametricDist B]
  [CompleteSpace B] [Affinoid F.K B] [Nontrivial B]

lemma Path.Harbor.pull {x : C.Path A} {δ N} (h : x.Harbor δ N) (f : A →ₐ[F.K] B) :
    (x.map f).Harbor δ N :=
  h.map _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
