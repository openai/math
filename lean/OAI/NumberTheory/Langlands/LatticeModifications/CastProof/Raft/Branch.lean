module

public import OAI.NumberTheory.Langlands.LatticeModifications.CastProof.Board
public import OAI.NumberTheory.Langlands.AG.ChowSupport
public import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.TotalAffine
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.RedCore

/-!
# The new board on the cell
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.CastProof
open _root_.CategoryTheory AG Space Fix Comb _root_.OAI.NumberTheory.Langlands.Witt
variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {X Y : Space k}
  {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
  {a : X ⟶ torus p k n E} {D F : E → Fin n → ℤ} {u v : List (Step n E)} {s : Step n E}
  {f : Y ⟶ X}

variable [PerfectLocal p X]

namespace Raft

open Langlands

variable (a D F s)

abbrev deck (I : s.Idx) := (velvet a D F s I).total.perfection p

abbrev w (I : s.Idx) : deck a D F s I ⟶ door a D s :=
  perfection.proj p _ ≫ cell a D F s I

abbrev tide (I : s.Idx) : deck a D F s I ⟶ X :=
  w a D F s I ≫ Grass.π ..

abbrev pier (I : s.Idx) : Set (door a D s).Pt :=
  (rib a D s).patch (key D F s) s.grRank (s.grSet I)

variable {a D F s} {I : s.Idx}

lemma affine (h : IsAffine X) : IsAffine (deck a D F s I) :=
  (((rib a D s).velvet_rank (key D F s) (s.grSet I)).isBundle.affine.isAffine h).perfection p

lemma inj : Function.Injective ((w a D F s I).app : deck a D F s I A → _) :=
  (app_injective (cell ..)).comp (perfection.proj_bijective p).injective

lemma range (x : door a D s A) :
    x ∈ Set.range (w a D F s I).app ↔ ∀ p, point x p ∈ pier a D F s I := by
  have : IsReduced A := isReduced_of_pfrob_bij p A
  refine Iff.trans ?_ (Splitting.range_chart (key D F s) (s.grSet_card I))
  exact ⟨fun ⟨_, e⟩ => ⟨_, e⟩, fun ⟨y, e⟩ => by
    obtain ⟨z, rfl⟩ := (perfection.proj_bijective p).surjective y
    exact ⟨z, e⟩⟩

theorem sail (h : IsAffine X) : Nonempty (Sail (updated D s I) F (w a D F s I)) := by
  let T := deck a D F s I
  obtain ⟨R, ⟨e⟩⟩ := (affine h : IsAffine T)
  have : PerfectRing R p := (isPerfect_spec p R).mp ((OpenImm.of_isIso e.hom).isPerfect p)
  let x₀ := e.hom.app (𝟙 R)
  let φ {A} (x : T A) : R ⟶ A := e.inv.app x
  have xeq {A} (x : T A) : T.map (φ x) x₀ = x := by
    erw [← e.hom.naturality]
    change e.hom.app (𝟙 R ≫ φ x) = _
    rw [Category.id_comp]
    exact hom_inv_app e x
  have weq {A} (x : T A) :
      (door a D s).map (φ x) ((w a D F s I).app x₀) = (w a D F s I).app x := by
    rw [← (w ..).naturality, xeq]
  have beq {A} (x : T A) := congrArg Grass.Point.base (weq x)
  change ∀ {A} (x : T A), X.map _ _ = _ at beq
  obtain ⟨c, g, op, reset, keep⟩ := swing ((perfection.proj ..).app x₀)
  change Opens ((w a D F s I).app x₀) c at op
  change _ = seed _ _ ((w a D F s I).app x₀).base at reset
  change _ = seed _ _ ((w a D F s I).app x₀).base at keep
  refine ⟨{
    c := fun x => c.baseChange (φ x).hom.toRingHom
    op := fun x => (weq x) ▸ op.map (φ x)
    g := fun x => Gauge.map (Ghost.map (φ x).hom.toRingHom) g
    gmap := fun ψ x => by
      have eq : φ (T.map ψ x) = φ x ≫ ψ := e.inv.naturality ψ x
      rw [eq, ← Gauge.map_comp_apply, ← Ghost.map_comp]
      rfl
    reset := fun x => by
      rw [← beq, seed_map, ← reset, Lats.map_gauge]
      rfl
    keep := fun x => by
      rw [← beq, seed_map, ← Lats.map_gauge]
      exact congrArg (Lats.map _) keep
  }⟩

abbrev stratum (F : E → Fin n → ℤ) (q : Y ⟶ door a D s) (I : s.Idx) : Set Y.Pt :=
  ptMap q ⁻¹' pier a D F s I

variable (b : Board a D F ([s] ++ u) v f)
    (q : Y ⟶ door a D s) (qb : q ≫ Grass.π .. = f)
    (qo : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (y : Y A), Opens (q.app y) (b.lead y))

include qb qo in
lemma branch (h : IsAffine X) {Z : Space k} [PerfectLocal p Z]
    (m : Z ⟶ locus (stratum F q I)) (hm : PerfectEquiv p m) :
    ∃ l : Z ⟶ deck a D F s I,
      l ≫ tide a D F s I = m ≫ locus.incl _ ≫ f ∧
      Nonempty (Board (tide a D F s I ≫ a) (updated D s I) F u v l) := by
  let d := m ≫ locus.incl _
  let w' := w a D F s I
  choose t ht using fun (A : CommAlgCat.{0} k) (_ : PerfectRing A p) (z : Z A) =>
    (range (I := I) (F := F) ((d ≫ q).app z)).mpr (fun p => (m.app z).property p)
  let : IsScheme (deck a D F s I) := (affine h).scheme
  let l := PerfectLocal.lift p (fun z => t _ inferInstance z)
    (fun φ z => inj (by rw [ht, w'.naturality, ht, (d ≫ q).naturality]))
  have lw {A : CommAlgCat.{0} k} [PerfectRing A p] (z : Z A) :
      w'.app (l.app z) = q.app (d.app z) := by rw [PerfectLocal.lift_app, ht]; rfl
  suffices j : b.Fork w' d l by
    exact ⟨l, j.fac.symm, ⟨j.next (sail h).some⟩⟩
  refine ⟨?_, fun z => by rw [lw]; exact qo .., fun {_ _} _ _ e => (hm _).1 (Subtype.ext e), ?_⟩
  · let := h.scheme
    apply PerfectLocal.hom_ext p
    intro A _ z
    rw [← qb]
    exact congrArg Grass.Point.base (lw z).symm
  intro A _ x y e g
  rw [← qb] at e
  have qy : q.app y = w'.app x :=
    (Grass.isPullback ..).app_ext ((qo _ y).symm.trans g) e
  obtain ⟨z, hz⟩ := (hm A).2 ⟨y, (range (q.app y)).mp ⟨x, qy.symm⟩⟩
  have ed : d.app z = y := congrArg Subtype.val hz
  exact ⟨z, inj (by rw [lw, ed, qy]), ed⟩

end Raft
end OAI.NumberTheory.Langlands.LatticeModifications.CastProof
