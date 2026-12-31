module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drop.Roots.Seed
public import OAI.NumberTheory.Langlands.AG.ProjSpace.Frame
public import OAI.NumberTheory.Langlands.AG.ProjSpaceOpen
public import OAI.NumberTheory.Langlands.AG.Space.PointValues
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-!
# A projective solution screen
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Drop.Roots

open Langlands

open Langlands.AG Function
variable {p : ℕ} [Fact p.Prime]
variable {n : ℕ}
variable {d : ℕ}
variable {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
open _root_.CategoryTheory Space Langlands.Witt Witness
local notation "CC" => CommAlgCat.of k
variable {X Y : Space k}

open ProjSpace QC
local notation "I" => Index n d
local notation "P" => ProjSpace X I
local notation "O" => O1 X I
variable (F : Family p n d X Y)
variable (s : Seed p n d k)
variable {A : CommAlgCat.{0} k}
variable {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]

/-- A solution screen, defined by its property on compatible field-points. -/
def Screen (S : Set (P).Pt) : Prop :=
  IsClosed S ∧
  ∀ {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
    (y : Y (CC K)) (x : P (CC K)), F.f.app y = (π _ _).app x →
    ∀ e : (O).Frame x, point x ⊥ ∈ S ↔ Sol F s y (coords e)

private def solved [PerfectRing A p] (y : Y A) (x : P A) : Prop :=
  ∀ e : (O).Frame x, Sol F s y (coords e)

private lemma solved_iff [PerfectRing A p] (y : Y A) (x : P A) (e : (O).Frame x) :
    solved F s y x ↔ Sol F s y (coords e) := by
  refine ⟨fun h => h e,fun h e' => ?_⟩
  have co : coords e' = (((e.ratio e')⁻¹ : Aˣ) : A) • coords e := by
    simpa only [Line.Frame.scale_ratio] using! funext (coords_scale e (e.ratio e'))
  rwa [co,sol_scale]

omit [ZeroCast K p] in
private lemma solved_field
    (y : Y (CC K)) (x : P (CC K))
    {B : CommAlgCat.{0} k} [PerfectRing B p] (φ : CC K ⟶ B) [Nontrivial B] :
    solved F s (Y.map φ y) ((P).map φ x) ↔ solved F s y x := by
  obtain ⟨e⟩ := Line.Frame.nonempty O x
  rw [solved_iff _ _ _ _ (e.map φ rfl), solved_iff _ _ _ _ e,
    funext (coords_map e φ rfl),sol_field _ _ _ _ _ φ.hom.toRingHom.injective]

private def Records {Z : Space k} (a : Z ⟶ Y) (b : Z ⟶ P) (S : Set Z.Pt) : Prop :=
  ∀ {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p] (z : Z (CC K)),
    point z ⊥ ∈ S ↔ solved F s (a.app z) (b.app z)

variable {Z : Space k}

private lemma records (a : Z ⟶ Y) (b : Z ⟶ P) :
    ∃ S, Records F s a b S := by
  obtain ⟨S,h⟩ := valuesPerfect p
    (fun _ _ _ _ _ z => solved F s (a.app z) (b.app z)) (by
      intros
      rw [a.naturality,b.naturality]
      exact propext (solved_field ..))
  exact ⟨S,fun z => Iff.of_eq (h _ z)⟩

private lemma chart_closed {a : Z ⟶ Y} {b : Z ⟶ P} {S : Set Z.Pt}
    (h : Records F s a b S) {U : Space k} (j : U ⟶ Z) (i : I)
    (l : U ⟶ ProjSpace.Chart X i) (e : j ≫ b = l ≫ chart X i) :
    IsClosed (ptMap j ⁻¹' S) := by
  refine isOpen_compl_iff.mp (pt_isOpen_perfect p _ (fun A _ x => ?_))
  have eq : b.app (j.app x) = (chart X i).app (l.app x) := congrArg (·.app x) e
  obtain ⟨w⟩ : Nonempty ((O).Frame (b.app (j.app x))) := by
    rw [eq]; exact ⟨ProjSpace.Chart.frame _⟩
  obtain ⟨J,hJ⟩ := sol_ideal F s (a.app (j.app x)) (coords w)
  have sub : point x ⁻¹' ptMap j ⁻¹' S = PrimeSpectrum.zeroLocus (J : Set A) := by
    ext t
    obtain ⟨K,_,_,_,_,φ,rfl⟩ := residuePerfect p t
    rw [Set.mem_preimage,← point_map,Set.mem_preimage,ptMap_point,h,j.naturality,
      a.naturality,b.naturality, solved_iff _ _ _ _ (w.map φ rfl),
      funext (coords_map w φ rfl), hJ φ]; rfl
  rw [Set.preimage_compl,sub]
  exact (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl

private lemma closed {a : Z ⟶ Y} {b : Z ⟶ P} {S : Set Z.Pt}
    (h : Records F s a b S) : IsClosed S := by
  refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr (fun x hx => ?_))
  obtain ⟨i,hi⟩ := cover_chart X (ptMap b x)
  have t := pb.isPullback b (chart X i)
  have hit : x ∈ Set.range (ptMap (pb.fst b (chart X i))) := by rw [t.range_ptMap]; exact hi
  refine ⟨_, ?_, ((openImm_chart X i).base t.flip).isOpenMap _
    (chart_closed F s h _ i _ t.w).isOpen_compl, ?_⟩
  · rintro _ ⟨y,hy,rfl⟩; exact hy
  · obtain ⟨y,rfl⟩ := hit; exact ⟨_,hx,rfl⟩

private lemma saturate {a : Z ⟶ Y} {b : Z ⟶ P} {S : Set Z.Pt}
    (eq : a ≫ F.f = b ≫ π _ _) (h : Records F s a b S) {x y : Z.Pt}
    (e : ptMap b x = ptMap b y) (hx : x ∈ S) : y ∈ S := by
  obtain ⟨z,rfl,rfl⟩ := (pb.isPullback b b).exists_pt x y e
  obtain ⟨K,_,_,_,_,⟨⟨x,y⟩,w⟩,rfl⟩ := pointPerfect p z
  erw [ptMap_point,h] at hx ⊢
  change b.app x = b.app y at w
  change solved F s (a.app x) (b.app x) at hx
  change solved F s (a.app y) (b.app y)
  have ax := congrArg (·.app x) eq
  have ay := congrArg (·.app y) eq
  simp only [Space.comp_app,w] at ax ay
  unfold solved Sol at *
  rwa [w,seen_eq F _ _ (ax.trans ay.symm)] at hx

lemma screen : ∃ S, Screen F s S := by
  let π := ProjSpace.π X I
  have t := pb.isPullback F.f π
  obtain ⟨S,h⟩ := records F s (pb.fst F.f π) (pb.snd ..)
  refine ⟨_,(F.uc.base t).isClosedMap _ (closed F s h),?_⟩
  intro K _ _ _ _ y x w e
  let z := point (X := pb F.f π) ⟨(y,x), w⟩ ⊥
  have b : z ∈ S ↔ Sol F s y (coords e) := (h _).trans (solved_iff F s y x e)
  rw [← b, ← show ptMap (pb.snd ..) z = point x ⊥ from ptMap_point ..]
  exact ⟨fun ⟨_,hq,e⟩ => saturate F s t.w h e hq,fun h => ⟨_,h,rfl⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Drop.Roots
