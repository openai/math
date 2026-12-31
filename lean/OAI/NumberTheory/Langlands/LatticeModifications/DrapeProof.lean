module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drape.Drape
public import OAI.NumberTheory.Langlands.LatticeModifications.Dome.Detect
import OAI.NumberTheory.Langlands.LatticeModifications.Grades
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetFrob
import OAI.NumberTheory.Langlands.AG.QC.LocalFree
import OAI.NumberTheory.Langlands.AG.SpaceBase
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf

/-! # Freeing the residue bundles via framed detection -/


open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {w : List (Step n E)}
  {X Y : Space k}

private lemma along {G : GD Y} {a b : X ⟶ Y} (f : X ⟶ G.arr)
    (hs : f ≫ G.src = a) (ht : f ≫ G.tgt = b) (M : EQC G) :
    Nonempty ((QC.pull a).obj M.val ≅ (QC.pull b).obj M.val) := by
  have h {R} (x : X R) : G.Edge (f.app x) (a.app x) (b.app x) :=
    ⟨congrArg (·.app x) hs, congrArg (·.app x) ht⟩
  let g : (QC.pull a).obj M.val ⟶ (QC.pull b).obj M.val := {
    app x := M.act (h x)
    app_add _ := map_add _
    app_smul _ := map_smul _
    naturality {A B x y} φ e v := (M.map_act φ (h x) (h y) _ _
      (by rw [← f.naturality, e]) v).symm
  }
  have := QC.isIso_of_app_bijective g (fun _ x => M.act_bij (h x))
  exact ⟨asIso g⟩

private lemma freePt {M : QC (pt k)} (h : M.HasRank n) :
    Nonempty (M ≅ QC.free _ (Fin n)) := by
  have : IsLocalRing (baseAlg k) := inferInstanceAs (IsLocalRing k)
  have b : Nonempty ((QC.pull (ptIso k).inv).obj M ≅ QC.free _ (Fin n)) := by
    let x := (ptIso k).inv.app (𝟙 _)
    obtain ⟨e⟩ := (h.local_free x).localRing
    rw [Subsingleton.elim (ptIso k).inv (ofPoint ((pt k).map (𝟙 _) x))]
    exact ⟨e⟩
  have g : Nonempty ((QC.pull ((ptIso k).hom ≫ (ptIso k).inv)).obj M ≅ QC.free _ (Fin n)) :=
    ⟨(QC.pull (ptIso k).hom).mapIso b.some⟩
  rw [Iso.hom_inv_id] at g; exact g

private lemma freeVia (j : X ⟶ isoJet p k n E 1)
    (hs : j ≫ isoJet.src .. = X.toPt ≫ latSpace.stdHom ..)
    {b} (ht : j ≫ isoJet.tgt .. = b) (e : E) :
    Nonempty ((QC.pull b).obj (latSpace.red p k n e) ≅ QC.free _ (Fin n)) := by
  obtain ⟨g⟩ := along (G := isoJet.gd p k n E 1) j hs ht (isoJet.eqQ p k n e)
  obtain ⟨u⟩ := freePt ((latSpace.hasRank_red p k n e).pull (latSpace.stdHom ..))
  exact ⟨g.symm ≪≫ (QC.pull X.toPt).mapIso u⟩

variable (p k n E)

public lemma drape [BM (Space k)] [Biv (Space k)] [Dome p k n E] :
    Drape p k n E where
  free {σ w X l} hl f := by
    let a := prod.lift (isoJet.src p k n E 1) (isoJet.tgt ..)
    let b := prod.lift (X.toPt ≫ latSpace.stdHom p k n E) (f ≫ returnLeg.base ..)
    have e := (pb.isPullback a b).w
    have s := congrArg (· ≫ prod.fst) e
    have t := congrArg (· ≫ prod.snd) e
    simp [a,b] at s t
    refine ⟨_,pb.snd a b, ?_, freeVia _ s t,
      freeVia (pb.fst a b ≫ isoJet.F _ _ _ _ 1 σ) ?_ ?_⟩
    · intro α β h
      refine Dome.detect hl f 1 ?_
      intro R _ y j hs ht
      have r : j ≫ a = y ≫ b := by
        apply prod.hom_ext <;> simp [a,b,hs,ht]
        rfl
      rw [← pb.lift_snd j y r, A.pull_comp, h, ← A.pull_comp]
    · rw [Category.assoc,isoJet.F_src,← Category.assoc,s,Category.assoc]
      exact Space.hom_ext fun _ _ => latSpace.F_std 1 σ
    · rw [Category.assoc,isoJet.F_tgt,← Category.assoc,t]
      simp [a,b]

end OAI.NumberTheory.Langlands.LatticeModifications
