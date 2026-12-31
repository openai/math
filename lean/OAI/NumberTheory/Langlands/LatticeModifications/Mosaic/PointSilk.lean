module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Silk
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Thread
public import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf

/-!
# Silk with pointwise lattice alignment

A supplement for reading the literal flags in marker comparisons.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

open AG _root_.CategoryTheory Space Rialto

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} (a : Mosaic w)

/-- Silk with an inverse on the perfection, aligned with standard coordinates.
At any perfect test point of Moss, the associated path is assembled from
the very flags displayed in Velvet. Membership is given on *all* Witt columns:
we reduce in the standard lattice, or take zeroth Witt component and test in Velvet. -/
structure PointSilk [Finite E] [ChowBM k] [Biv (Space k)] [Orientation k]
    [TileOrientation p k n E]
    (g : a.moss p k ⟶ a.velvet k) : Prop extends a.Silk p k g where
  lift : ∃ i : (a.velvet k).perfection p ≅ a.moss p k, i.hom ≫ g = perfection.proj p _
  flags {A : CommAlgCat.{0} k} [PerfectRing A p] (x : a.moss p k A) :
    ∃ (C : Chain p w A) (F : a.LFlags (Lats.std p n E A)),
      C.pt = (a.mossTile p k ≫ a.tileChain p k).app x ∧
      Assembled (Lat.inverts_p ..) F C.placements ∧
      ∀ (b : a.Block) i (v : Fin n → WittVector p A),
        (Lat.std p n A).red (Lat.stdEquiv p n A v) ∈ (F b).F i ↔
        WittVector.constantCoeff ∘ v ∈ FlagPoint.F (g.app x b) i

namespace PointSilk

open Langlands

open _root_.WittVector

variable (n E) in
abbrev base (e : E) : QC (pt k) :=
  (QC.pull (latSpace.stdHom p k n E)).obj (latSpace.red p k n e)

/-- The reduction frame, as an isomorphism of bundles. -/
private lemma frame (e : E) :
    ∃ d : warpBundle k n ≅ base p k n E e,
      ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (v : Fin n → WittVector p A),
        QC.appEquiv d () (constantCoeff ∘ v) =
          lat.residue Lat.pt_std (Lat.stdEquiv p n A v) := by
  let f {A : CommAlgCat.{0} k} [PerfectRing A p] (x : pt k A) :
      (warpBundle k n).obj x ≃ₗ[A] (base p k n E e).obj x :=
    (isBC_latEntry _ constantCoeff).compare
      ((lat.isBC_residue Lat.pt_std).comp (IsBC.equiv (Lat.stdEquiv ..)))
  have h {A : CommAlgCat.{0} k} [PerfectRing A p] (v : Fin n → WittVector p A) :
      f () (constantCoeff ∘ v) =
        lat.residue Lat.pt_std (Lat.stdEquiv p n A v) :=
    IsBC.compare_apply ..
  have : PerfectLocal p (pt k) :=
    inferInstanceAs (PerfectLocal p ((pt k).onCore p))
  obtain ⟨g,hg⟩ := QC.exists_perfectHom p (fun x => (f x).toLinearMap) (by
    intro A B _ _ x y φ eq m
    obtain ⟨v,rfl⟩ : ∃ v : Fin n → WittVector p A, m = constantCoeff ∘ v :=
      ⟨fun i => teichmuller p (m i), funext fun i => by simp⟩
    let w : Fin n → WittVector p B := WittVector.map φ.hom.toRingHom ∘ v
    change f () (constantCoeff ∘ w) = (base p k n E e).map φ eq (f () (constantCoeff ∘ v))
    rw [h,h]
    exact (lat.map_residue φ Lat.pt_std Lat.pt_std (lat.map_std φ)
      _ _ (fun i => (Ghost.map_witt ..).symm)).symm)
  have : IsIso g := QC.isIso_of_perfect p _ fun _ _ x =>
    (show g.app x = f x from funext (hg x)) ▸ (f x).bijective
  exact ⟨asIso g, fun v => (hg () _).trans (h v)⟩

variable [Finite E] [Grass.API]

/-- On the perfection the map used by `silk_legit` already identifies
Moss with the perfect Velvet. -/
private lemma liftDress
    {f : a.velvet k ⟶ a.Carpet (base p k n E)} [IsIso f]
    {g : a.moss p k ⟶ a.velvet k}
    (hg : g ≫ f ≫ a.spool _ _ = a.mossTile p k ≫ a.thread p k) :
    ∃ i : (a.velvet k).perfection p ≅ a.moss p k, i.hom ≫ g = perfection.proj p _ := by
  have Q : IsPullback (f ≫ a.spool _ _) (toPt _) (a.loom _) (latSpace.stdHom p k n E) :=
    (a.spool_square _ _).of_iso (asIso f).symm
      (.refl _) (.refl _) (.refl _) (by simp) (Subsingleton.elim ..) (by simp) (by simp)
  have P := IsPullback.of_bot (by rw [thread_base]; exact a.moss_pb p k) hg.symm Q
  have : IsPerfect p (pt k) := ⟨fun _ => Function.bijective_id⟩
  have : IsPerfect p (a.moss p k) := (a.moss_pb p k).isPerfect p
  have : IsIso ((a.thread p k).perfection p) := by
    rw [show (a.thread p k).perfection p =
      perfection.proj p _ ≫ perfection.homLift p (a.thread p k) from perfection.hom_ext p rfl]
    have := a.thread_iso p k
    infer_instance
  have := (P.perfection p).isIso_snd_of_isIso
  refine ⟨(asIso (g.perfection p)).symm ≪≫ asIso (perfection.proj p _), ?_⟩
  simp [Hom.perfection_proj]

variable [ChowBM k] [Biv (Space k)] [Orientation k] [TileOrientation p k n E]

/-- Input: in any frame there is a Silk given on the fiber by `thread`,
expressing the flags in the chosen frame. (`silk_legit` with `dressVelvet`.) -/
lemma of_dress
    (H : ∀ d : ∀ e, warpBundle k n ≅ base p k n E e,
      ∃ (f : a.velvet k ⟶ a.Carpet (base p k n E)) (g : a.moss p k ⟶ a.velvet k),
        IsIso f ∧ a.Silk p k g ∧
        g ≫ f ≫ a.spool _ _ = a.mossTile p k ≫ a.thread p k ∧
        ∀ {A} (t : a.velvet k A), f.app t =
          ⟨(),fun b => FlagPoint.map (IsBC.equiv (QC.appEquiv (d b.val.factor) ())) (t b)⟩) :
    ∃ g, a.PointSilk p k g := by
  choose d hd using frame p k (n := n) (E := E)
  obtain ⟨f,g,hf,hs,h,happ⟩ := H d
  refine ⟨g,hs,liftDress p k a h, ?_⟩
  intro A _ x
  obtain ⟨F,hF⟩ := exists_flags ((a.mossTile p k).app x)
    ((a.moss_pb p k).w_app x |>.trans Lats.pt_std.symm)
  refine ⟨_, F, ?_, assembled_toChain F, ?_⟩
  · rw [comp_app, ← hF]
    rfl
  have hx := congrArg (·.app x) h
  dsimp only [comp_app] at hx
  rw [happ, ← hF, thread_app _ _ Lats.pt_std] at hx
  intro b i v
  have hb := congrFun (sigma_mk_injective hx) b
  refine (latSpace.mem_flags b.val.factor Lats.pt_std (F b) _ i).symm.trans ?_
  erw [lat.redEquiv_red, ← hb, ← hd b.val.factor]
  exact latSpace.flag_mem (QC.appEquiv (d b.val.factor) ()) (g.app x b) _ i

end PointSilk

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
