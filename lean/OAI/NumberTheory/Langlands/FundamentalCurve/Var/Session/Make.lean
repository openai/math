module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Session.Twin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Fresh
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Book.Expand
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Plus

/-!
# Producing a twin session
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F : N} {A B : Shape} {ι κ τ : Type}

namespace Session

open CategoryTheory.Langlands

variable {g : Gallery D}

lemma stage_twin [SurfaceTheorem] (vary : ∀ r, 0 < r → ∃ E : N, len N E = r)
    {S : Set (g.Site Unit)} (h : S.Finite) :
    ∃ s : Session g Unit, ∃ T : s.Twin, S ⊆ T.openAir := by
  obtain ⟨m,b,rfl⟩ := Book.cover h
  let A := tAll.shape Bool
  let k : A.pos → Unit := fun _ => ()
  let q := (tAll.index Bool).symm
  obtain ⟨r, hr⟩ := (b.legal.eventually_plus (A := A) (b.aim.submatrix id k)).exists
  obtain ⟨d,e,_,hp,hX,hF⟩ := b.extend k hr (fun _ _ hn => False.elim (hn rfl))
    (M.split_zero _ _) rfl
  let s := d.fresh vary
  have fresh (i) : d.p (.inr i) = false := by rw [hp]; rfl
  have cross (i p j) (h : j ≠ Sum.inr p) : d.X j (.inr p) = d.aim j i := by
    rw [hX, hF]
    cases j with
    | inl j => rfl
    | inr j =>
      change (r • M.eye _) j p = 0
      classical
      have : j ≠ p := fun e => h (congrArg Sum.inr e)
      simp [M.eye_apply, this]
  let T : s.Twin := ⟨fun _ p => .inr (q p), fun _ _ => rfl,
    fun _ => Sum.inr_injective.comp q.injective, fun _ _ => fresh _, fun i p => cross i (q p)⟩
  refine ⟨s,T,?_⟩
  rintro _ ⟨a,rfl⟩ p
  rw [← e]
  exact ⟨⟨_,rfl⟩, fun i hn => by cases s.b.site.injective hn⟩

end Session
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
