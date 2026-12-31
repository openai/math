module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair
public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.LocalSystem
public import OAI.NumberTheory.Langlands.AG.SpacePoint

/-! # Hasse signature in families with groupoid symmetry -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse
open _root_.OAI.NumberTheory.Langlands.Witt CategoryTheory AG Space

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
    {k : Type} [CommRing k] [ZeroCast k p]
    {X Y : Space k} {G : GD X} {H : GD Y}
    {A B : CommAlgCat.{0} k}

/-- Negative Frobenius gauge (so the strict, not the residual,
equivariance relation). -/
structure Action (s : GhostSystem p G n) (D : ℕ) where
  T {A : CommAlgCat.{0} k} [PerfectRing A p] : X A → MatUnit n (Ghost p A)
  map {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    (φ : A ⟶ B) (x : X A) :
    MatUnit.map (Ghost.map φ.hom.toRingHom) (T x) = T (X.map φ x)
  act {A : CommAlgCat.{0} k} [PerfectRing A p] (a : G.arr A) :
    s.mat a * T (G.src.app a) =
      T (G.tgt.app a) * MatUnit.map (Ghost.map (pfrobPow A p (-(D:ℤ)))) (s.mat a)

namespace Action
variable {s : GhostSystem p G n} {D : ℕ} (F : Action s D)
    (L : s.Lat) [PerfectRing A p] [PerfectRing B p]

def pull {f : Y ⟶ X} (u : H.Map G f) : Action (s.pull u) D where
  T y := F.T (f.app y)
  map _ _ := by rw [F.map,f.naturality]
  act a := by
    rw [← u.src,← u.tgt]
    exact F.act _

def pair (x : X A) : Pair p D n A := ⟨L.atPt x,F.T x⟩

lemma pair_map (φ : A ⟶ B) (x : X A) :
    (F.pair L x).map φ.hom.toRingHom = F.pair L (X.map φ x) :=
  Pair.ext (L.map φ x) (F.map φ x)

def back : s.Lat where
  atPt x := (F.pair L x).N
  map _ _ := by rw [Pair.map_N,pair_map]
  act a := by
    change Lat.gauge _ (Lat.gauge (F.T _) ((L.atPt _).map _)) =
      Lat.gauge (F.T _) ((L.atPt _).map _)
    rw [← Lat.gauge_mul,F.act,Lat.gauge_mul,← Lat.map_gauge,L.act]

lemma pair_act (a : G.arr A) :
    (F.pair L (G.src.app a)).Arrow (F.pair L (G.tgt.app a)) (s.mat a) := by
  refine ⟨L.act a,(F.back L).act a,fun _ _ => ?_⟩
  rw [Pair.backGauge]
  simp [pair, ← F.act]

lemma back_pull {f : Y ⟶ X} (u : H.Map G f) :
    (F.back L).pull u = (F.pull u).back (L.pull u) := rfl

lemma back_shrink (i : ℤ) :
    F.back (L.shrink i) = (F.back L).shrink i :=
  GhostSystem.Lat.ext fun _ _ x => (F.pair L x).back_shrink ..

lemma back_mono : Monotone F.back :=
  fun _ _ h _ _ _ => (Lat.shrinkHom_gauge _).mono (Lat.map_mono _ (h _))

lemma back_down {L M : s.Lat} {r} (h : L.Down r M) :
    (F.back L).Down r (F.back M) :=
  fun _ _ x => ((h x).map _).gauge _

lemma back_within {L M : s.Lat} (x : X A) {i}
    (h : Within i (L.atPt x) (M.atPt x)) :
    Within i ((F.back L).atPt x) ((F.back M).atPt x) :=
  (h.map (Lat.shrinkHom_map _)).map (Lat.shrinkHom_gauge _)

lemma back_near {L M : s.Lat} : L.Near M → (F.back L).Near (F.back M)
  | ⟨d,h⟩ => ⟨d,fun _ _ x => F.back_within x (h x)⟩

/-- Family margins. -/
structure Margin (b : ℕ) : Prop where
  pos : 0 < b
  point {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) : (F.pair L x).Margin b

/-- Signature stratum: image of perfect field points with this signature. -/
def locus {b : ℕ} (σ : Sig b n) : Set X.Pt :=
  {t | ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : ZeroCast K p) (_ : PerfectRing K p)
    (x : X (CommAlgCat.of k K)), (F.pair L x).HasSig σ ∧ point x ⊥ = t}

variable {F L} {b : ℕ}

lemma Margin.pull {f : Y ⟶ X} (u : H.Map G f) (h : F.Margin L b) :
    (F.pull u).Margin (L.pull u) b :=
  ⟨h.pos,fun y => h.point (f.app y)⟩

lemma Margin.near (h : F.Margin L b) : L.Near (F.back L) := by
  refine ⟨b,fun _ _ x => ?_⟩
  let z := F.pair L x
  change Within _ z.M z.N
  refine ⟨(shrinkBy_le_iff ..).mpr ?_,?_⟩
  · exact (h.point x).first.trans (shrinkBy_anti z.N (by omega : -(b:ℤ) ≤ 1-b))
  · exact (shrinkBy_anti z.N (by omega : (b:ℤ)-1 ≤ b)).trans
      ((h.point x).last.trans (shrinkBy_one_le _))

end Action
end OAI.NumberTheory.Langlands.LatticeModifications.Hasse
