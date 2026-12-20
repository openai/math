module

public import OAI.NumberTheory.ShaAV.MX.Assembly.API
public import OAI.NumberTheory.ShaAV.Line.Shift
import OAI.NumberTheory.ShaAV.MX.Path.Chain
import OAI.NumberTheory.ShaAV.MX.Path.Compare
import OAI.NumberTheory.ShaAV.MX.Path.Overlap


public section

open OAI.NumberTheory.ShaFiniteness Jets.Raw Filter

namespace SAV.MX.Path

variable [NNData] [NNTheory] [ArchTorusKit] [PathKit] [ShiftLaw]
variable {X : AV} [X.Algebraic] [X.Standard] {A : DynData X} {l : ℕ} (W : Draw A l)

private lemma single_step (hl : 2^l = A.u.D) {z : X} (hz : z ∈ A.Z)
    (a b : A.Path) (i : Fin A.u.dim) (c : Change A.K)
    (h : b.1 = a.1 + (A.axis i).1.subst c.var) :
    ∃ p, ∀ᶠ j in atTop, Step (W.pack j) z a b i j p := by
  let y := X.lift z + a.1.subst c.symm.var
  have hy : y.Adm A.K := (PV.Inf.adm_lift (A.rat _ hz)).add
    (a.2.2.subst c.symm.hs c.symm.adm) A.defined
  refine compare W hz (fun d => cond d (A.axis i) A.still) (fun d => cond d b a)
    c.symm hy ?_ hl i rfl rfl
  rintro (_ | _)
  · exact (zero_add y).symm
  simp only [cond_true, y]
  rw [h, PV.Inf.add_subst, PV.Inf.subst_subst _ c.hs c.symm.hs,
    funext c.symm_subst_var, PV.Inf.subst_X, ← add_assoc, add_comm]

lemma solution [SmoothKit] : SolPath W.pack where
  walk hl z hz a := by
    change A.Path at a
    obtain ⟨b,h₀,h₁,hs⟩ := exists_chain X.param A.defined
      (X.param_defined A.defined) a.2.1 a.2.2
    rw [← A.dim] at h₁
    refine ⟨b, Subtype.ext h₀, Subtype.ext h₁, fun t ht => ?_⟩
    rw [A.dim] at ht
    obtain ⟨i,c,h⟩ := hs t ht
    right
    refine ⟨i.cast A.dim.symm, single_step W hl hz _ _ _ c ?_⟩
    simpa [DynData.axis] using h
  overlap _ z _ a := by
    obtain ⟨p,hp⟩ := overlap W z a
    exact ⟨p, Eventually.of_forall hp⟩

theorem walkKit [SmoothKit] : WalkKit where
  step _ := Eventually.of_forall fun _ _ W _ => solution W

end SAV.MX.Path
