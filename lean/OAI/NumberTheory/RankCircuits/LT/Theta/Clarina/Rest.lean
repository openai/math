module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Clarina.Quiet
import OAI.NumberTheory.RankCircuits.LT.Amp.Fubini

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Filter Topology XL.Auto GL2
open scoped Real ComplexConjugate ComplexOrder
namespace Theta.Clarina

lemma Quiet.tone_zero {D : Amp (GL2 ℂ)} (h : Quiet D)
    (g : GL2 ℂ) (x y : ℂ) :
    D (fun k => tone (g*k) ((det k : ℂ)*x,y)) = 0 := by
  let F k b := tone (g*k) ((det k : ℂ)*x,b)
  have fc : Continuous (fun z : GL2 ℂ × ℂ => F z.1 z.2) := by unfold F; fun_prop
  have hd (s : ℂ) : Amp.Dominated volume (fun k b => e (s*b) * F k b) := by
    refine ⟨(by fun_prop : Continuous (fun z : GL2 ℂ × ℂ => e (s*z.2))).mul fc,
      fun K hK => ?_⟩
    obtain ⟨C,hC,bound⟩ := envelope (hK.image (continuous_const (y:=g) |>.mul continuous_id))
    refine ⟨_, (oval_integrable hC).mul_const C, .of_forall (fun b k hk => ?_)⟩
    rw [norm_mul,norm_e,one_mul]
    apply (bound (g*k) ⟨k,hk,rfl⟩ _).trans
    refine mul_le_mul_of_nonneg_right (G_antitone ?_) hC.le
    rw [Prod.norm_def]
    gcongr
    exact le_max_right ..
  have cf (b) : Continuous (fun k => F k b) :=
    by unfold F; fun_prop
  have c : Continuous (fun b => D (fun k => F k b)) := by unfold F; fun_prop
  have i : Integrable (fun b => D (fun k => F k b)) := by
    simpa using ((hd 0).fubini D).1
  refine congrFun (wave_zero c i ?_) y
  intro s
  simp only [← D.eval_left _ (cf _)]
  rw [← D.integral_swap (hd s)]
  let v := row (x / (det g : ℂ), s) g
  calc
    _ = D (fun k => G (size (row v k))) * 2⁻¹ := by
      rw [← D.eval_right _ (show Continuous (fun k => (G (size (row v k)) : ℂ)) by fun_prop)]
      refine congrArg _ (funext fun k => ?_)
      have e : (det k : ℂ)*x / (det (g*k) : ℂ) = x / (det g : ℂ) := by
        rw [map_mul,Units.val_mul]; field_simp
      unfold F
      rw [tone_wave, e,row_mul]
      rfl
    _ = 0 := by rw [h v,zero_mul]

end Theta.Clarina
end OAI.NumberTheory.RankCircuits.LT
