module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Narrow.Space
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ReadAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.StructuralAPI
import OAI.NumberTheory.Langlands.FinLaw.Map
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Scaled
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Folding by an independent pad
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Narrow
open Real Filter Compression EN ArithmeticIntersections.Meters
set_option autoImplicit false

namespace Regime

variable {ι : Type} [Fintype ι] (q : Regime ι)

abbrev normalize {M : Lab finiteKit} (z : Msg ι Unit M) : M → V ι :=
  fun i => q.m.bandwidth⁻¹ • (z.m i).1

lemma src_sample : q.W.Fine (q.normalize q.src) (exp (-q.Z)) := by
  have h := q.W.equiv (q.W.pad (q.t.sample_spec _ _ q.fits).1 Bool)
    (Equiv.prodComm Bool q.m.sampleLab)
  have he : q.normalize q.src = fun i => q.t.sample q.m ι i.2 :=
    funext fun _ => inv_smul_smul₀ q.m.bandwidth_pos.ne' _
  rw [he]
  exact q.W.mono h (by growth unfold [Z] [q.brash])

lemma slim_small (i) : q.W.C * ‖q.normalize q.slim i‖ ≤ 1 := by
  change _ * ‖q.m.bandwidth⁻¹ • q.R • Ink.Sample.vector q.t ι q.Z i‖ ≤ _
  rw [norm_smul, norm_smul, Real.norm_of_nonneg q.Rpos.le,
    Real.norm_of_nonneg (inv_nonneg.mpr q.m.bandwidth_pos.le)]
  growth unfold [Z,Micro.bandwidth]
    [q.brash,q.big,q.tiny,q.Rpos,q.Rhi,q.compact,q.W.C_pos,
      (Ink.Sample.spec q.t ι _ q.Zbig).2 i]

lemma sample_pad {P : Lab finiteKit} (hp : exp (q.W.C * q.Z) ≤ Nat.card P) :
    ∃ u, q.W.Fine (q.normalize (q.slim.pad P u)) (exp (-q.Z)) := by
  obtain ⟨ρ,hρ⟩ := q.W.peel q.W.base _ (by simp) q.slim_small
  obtain ⟨v,hv,_⟩ := q.W.exists_sample ρ _ q.Zbig hp
  let u : P → G ι Unit := fun j => (q.m.bandwidth • v j, ())
  have he : q.normalize (q.slim.pad P u) =
      fun i => q.normalize q.slim i.1 + v i.2 := by
    funext i
    change q.m.bandwidth⁻¹ • ((q.slim.m i.1).1 + q.m.bandwidth • v i.2) = _
    rw [smul_add,inv_smul_smul₀ q.m.bandwidth_pos.ne']
  exact ⟨u, by rw [he]; exact hρ hv⟩

abbrev Fold (P : Lab finiteKit) := Lab.Gate q.FinLab (q.N.prod P)

def grit := exp (-(q.m.lg ^ 10))

structure Fit {P : Lab finiteKit} (e : q.Fold P) (u : P → G ι Unit) : Prop where
  space : bits P ≤ q.m.lg ^ 201
  mean : (FinLaw.unif (q.N.prod P)).expect
    (fun i => ‖scaled q.src.σ (((q.slim.pad P u).m i).1 - (q.src.m (e.symm i)).1)‖)
    ≤ q.grit

lemma fold : ∃ P, ∃ e : q.Fold P, ∃ u, q.Fit e u := by
  obtain ⟨P,hcard,hp,hb⟩ := q.room
  obtain ⟨u,hu⟩ := q.sample_pad hp
  let := Fintype.ofFinite (q.N.prod P)
  obtain ⟨e,he⟩ := q.W.perm hu q.src_sample hcard
  refine ⟨P,⟨e.symm, True.intro⟩,u,hb,?_⟩
  let c := q.m.bandwidth / q.σ₀
  have hc : 0 ≤ c := by unfold c; positivity
  have hunif {α : Type} [Nonempty α] [Fintype α] (f : α → ℝ) :
      (FinLaw.unif α).expect f = Finset.univ.expect f := by
    simp [FinLaw.expect_unif, Finset.expect_eq_sum_div_card, div_eq_inv_mul,
      Nat.card_eq_fintype_card]
  rw [hunif]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left he hc).trans ?_)
  · rw [Finset.mul_expect]
    refine Finset.expect_congr rfl (fun i _ => ?_)
    let v := ((q.slim.pad P u).m i).1
    let w := (q.src.m (e i)).1
    change ‖scaled (fun _ => q.σ₀) (v-w)‖ =
      c * ‖q.m.bandwidth⁻¹ • v - q.m.bandwidth⁻¹ • w‖
    rw [scaled_const q.σ₀pos,← smul_sub,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr q.m.bandwidth_pos.le)]
    unfold c
    field_simp
  · growth unfold [grit,Z,Micro.bandwidth] [q.brash,q.σ₀lo,q.σ₀pos]

def hush := (q.m.M ^ 100)⁻¹

lemma hush_pos : 0 < q.hush := by unfold hush; positivity

positivity_by hush _ using hush_pos

variable {q}

lemma Fit.metric [ReadAPI] [RealAPI] [StructuralAPI] {P} {e : q.Fold P} {u}
    (fit : q.Fit e u) (hr : realC ≤ q.m.lg)
    {H : Geo finiteKit} {w : ℝ} {D : ALab finiteKit} {J : Mark ι Unit D}
    {d : ℝ} {x : State H D.lab}
    (ok : OK w q.src J d x) :
    dist (push e (compress q.src J d x)) (compress (q.slim.pad P u) J d x) ≤
      q.hush * d * √w := by
  obtain ⟨ok',eq',_⟩ := ok.structural.relabel e
  rw [← eq']
  refine (ok'.y.message (q.slim.pad P u) rfl rfl (fun _ => rfl) fit.mean).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ ok.nonneg
  have h : 1000 * q.m.lg ≤ q.m.lg ^ 10 := by growth [q.brash]
  growth unfold [hush,grit,dimCost] [q.big,q.brash,q.tiny,q.dim,hr,one_le_realC,h]

end Regime

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Narrow
