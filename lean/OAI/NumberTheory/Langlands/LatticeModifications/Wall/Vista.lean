module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.EigerLand
public import OAI.NumberTheory.Langlands.AG.ValEnv
public import OAI.NumberTheory.Langlands.AG.NormalDefs
public import OAI.NumberTheory.Langlands.AG.ChartedDefs
public import OAI.NumberTheory.Langlands.AG.DimensionDefs
public import OAI.NumberTheory.Langlands.AG.AmpleDefs
import OAI.NumberTheory.Langlands.AG.WP.Representatives

/-!
# The underlying land: geometry interface and local chart tools
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

namespace Fan
variable (f : Fan S)

structure Vista : Prop where
  perfectQP : PerfectQP f.land
  charted : Charted f.land
  normal : NormalP f.land
  irreducible : IrreducibleSpace f.land.Pt
  proper : PQPProper f.land.toPt
  ample : RelAmple f.land.toPt f.line
  pure : PureDim f.land S.dim
  dense : Dense f.boundary.nonvanishing

lemma env_root (A : ValEnv R.k)
    (n : ℕ) (hn : 0 < n) (x : A.K) (a : A.R) (e : x ^ n = A.ι a) : ∃ b, A.ι b = x := by
  by_cases hx : x = 0
  · exact ⟨0, (A.ι.hom.map_zero).trans hx.symm⟩
  refine (A.mem hx).mp ?_
  by_contra! h
  have p (m : ℕ) : A.val (x^(m+1)) < 0 := by
    induction m with
    | zero => simpa
    | succ m ih =>
      rw [pow_succ, A.val_mul (pow_ne_zero _ hx) hx]
      exact add_neg ih h
  rcases n with _ | n
  · omega
  exact (p n).not_ge ((A.mem (pow_ne_zero _ hx)).mpr ⟨a,e.symm⟩)

lemma exists_represents (A : ValEnv R.k) [IsAlgClosed A.K] (x : f.land A.R) :
    ∃ z, f.Represents z x := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty (WP.line ..) (f.γ.app x)
  obtain ⟨z,h⟩ := WP.descend e A.ι A.inj (env_root A) (WP.lift_field (K := A.K) _)
  exact ⟨z, h.regular, h.pt⟩

end Fan

class VistaAPI (S : Shape R) : Prop where
  vista (f : Fan S) : f.Vista
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
