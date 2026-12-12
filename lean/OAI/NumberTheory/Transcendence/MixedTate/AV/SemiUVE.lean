module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.AVUVE
import OAI.NumberTheory.Transcendence.MixedTate.AV.ExtLift
import OAI.NumberTheory.Transcendence.MixedTate.AV.Push
import OAI.NumberTheory.Transcendence.MixedTate.AV.TorusAverage

/-!
# Reduction of semiabelian vector extensions to abelian ones
-/

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {T G A : AGp S}
  {i : T ⟶ G} {p : G ⟶ A}

private lemma ext_preimage (h : Extension i p) (E : G.VecExt) :
    Extension (E.fromPull i) (E.p ≫ p) where
  inj s x y e :=
    (ptPullback (E.pull_isPullback i)).ext
      (h.inj s <| (congr_pt (E.pull_isPullback i).w x).trans <|
        (congrArg (E.p.pt s) e).trans <| (congr_pt (E.pull_isPullback i).w y).symm) e
  exact s x := by
    constructor
    · intro hx
      obtain ⟨y,e⟩ := (h.exact s (E.p.pt s x)).mp hx
      exact ⟨pbPt (E.pull_isPullback i) y x e, snd_pbPt ..⟩
    · rintro ⟨y,rfl⟩
      exact congr_pt (show E.fromPull i ≫ E.p ≫ p = 0 by
        rw [E.fromPull_p_assoc,h.zero,Limits.comp_zero]) y
  surj s := (h.surj s).comp (E.seq.surj s)

public lemma VecExt.exists_descent [IsAffine S] [IsLocallyNoetherian S]
    (E : G.VecExt) (h : Extension i p) (hT : T.IsTorus) :
    ∃ (F : A.VecExt) (g : E.total ⟶ F.total), IsPullback g E.p F.p p := by
  obtain ⟨r,hr⟩ := (E.pull i).split_torus hT
  obtain ⟨H,j,q,g,hj,e,w⟩ := (ext_preimage h E).exists_push (G' := E.ker) r
  refine ⟨⟨H,E.ker,j,q,E.vector,hj⟩,g,?_⟩
  exact (E.seq.isPullback_of_iso hj (a := 𝟙 _) (by
    rw [← E.i_fromPull i, Category.assoc, e, ← Category.assoc, hr]; rfl) w.symm).flip

public lemma SemiData.exists_weak [ExpTheory] [AVUVETheory] {k : Type} [Field k]
    {G : AGp (Sp k)} (d : G.SemiData) (s : (Sp k).pt ℂ) :
    ∃ E : G.VecExt, E.total.Balanced s ∧
      ∀ F : G.VecExt, ∃ f : E.total ⟶ F.total, f ≫ F.p = E.p := by
  obtain ⟨U,hU,hb⟩ := AVUVETheory.exists_balanced d.av s
  refine ⟨U.pull d.p, ?_, ?_⟩
  · let pb := (U.pull_isPullback d.p).flip
    have h := d.seq.of_isPullback pb _ (pb.lift_fst 0 d.i (by simp [d.seq.zero]))
      (pb.lift_snd ..)
    exact h.balanced (d.torus.exp_surjective s) (d.torus.balanced s) hb
  · intro F
    obtain ⟨W,g,pb⟩ := F.exists_descent d.seq d.torus
    obtain ⟨f,hf⟩ := (hU W).exists
    exact ⟨_, pb.lift_snd (U.fromPull d.p ≫ f) _ (by rw [Category.assoc,hf,U.fromPull_p])⟩

end OAI.NumberTheory.Transcendence.AGp
