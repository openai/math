module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Lands
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.StableWire
import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.SingleTheory
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Pres

/-!
# Stable value and height under placement
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Forms

namespace Meter

variable {k L L' : Type} [Field k] [Ring L] [Ring L'] [Algebra k L] [Algebra k L']
variable {m : Meter k L} {m' : Meter k L'} {f : L →ₐ[k] L'}
variable [Points k] [Points.HeightAPI k] [m'.Regular] [m'.Carries m'.height]

public lemma Embeds.q_comp (h : m.Embeds m' f) {R : CommAlgCat.{0} k}
    {ρ : R →ₐ[k] L} (hr : m.Rational ρ) (p : Phi R) :
    m'.q (f.comp ρ) p = m.q ρ p := by
  have := h.regular
  have := h.carries (fun _ hx => h.height hx)
  have t : m.Through m' 1 f :=
    ⟨zero_le_one,map_one _,fun {_ _} _ _ => map_mul _ _ _,h.rat.mpr,
      0, fun x hx => by rw [h.height hx,one_mul,sub_self,abs_zero]⟩
  exact (t.q hr (fun _ => rfl) p).trans (one_mul _)

end Meter

namespace Wires.Frame

open Shadow
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable {W : Wires A k} [W.Laws] {P : Pool W.Live} {d : Model k P}
variable {F : W.Frame d} {s : Scores A d.R}
variable {X Y : W.C}

variable [Points k] {f : W.End X →ₐ[k] d.R} {m : Meter k d.R}
variable {R : CommAlgCat.{0} k} {ρ : R →ₐ[k] W.End X}

public lemma Lands.v_eq (h : F.Lands f) (g : F.Sound) (st : F.WireStable m)
    (hr : (W.meter X).Rational ρ) (p : Phi R) :
    m.v d (f.comp ρ) p = F.vWire m X ρ p := by
  have px := h.pos
  obtain ⟨w,Y,i,py,hi,hf⟩ := h
  let σ := (KEnd.left W.scalar X Y).comp ρ
  let τ := (KEnd.conj W.scalar i).toAlgHom.comp σ
  have e : f.comp ρ = (g.place w).comp τ := by
    apply AlgHom.ext
    intro x
    exact hf _
  have hs : (W.meter (X ⊗ₒ Y)).Rational σ :=
    fun x => (W.whisker Y py).rat (hr x)
  have pu : 0 < W.size (X ⊗ₒ Y) := by rw [W.size_tensor]; exact mul_pos px py
  have ht : (W.meter w.obj).Rational τ :=
    fun x => (W.transport hi hi).rat (hs x)
  rw [e,st.place g w ht,st.conj pu i hi.rat hs]
  exact st.left px py hr p

end Wires.Frame
end OAI.NumberTheory.Langlands.FundamentalCurve
