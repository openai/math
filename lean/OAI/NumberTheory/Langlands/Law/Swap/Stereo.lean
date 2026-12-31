module

public import OAI.NumberTheory.Langlands.Law.Swap.TwoColor
public import OAI.NumberTheory.Langlands.Law.Swap.Through
public import OAI.NumberTheory.Langlands.Law.Swap.API
import OAI.NumberTheory.Langlands.Ctx.PositionLaws

/-! # PP exchange pair on box product -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Swap

open CategoryTheory.Langlands

open scoped Ac
open Ctx

variable {A : Ac.{0}} [Tensor A]

abbrev desk (H l r : A) := packet (H ⊗ₒ l) (H ⊗ₒ r)

variable {ι : Type} {H : A}

def dial (l r : A) (g : Mor H H) : Bool → Mor (desk H l r) (desk H l r)
  | false => (BoxAc.box A A).map (g ▷ₐ l) (aid _)
  | true => (BoxAc.box A A).map (aid _) (g ▷ₐ r)

variable [Abel A] [Measured A] [TensorMeasured A] [QLinear A]

theorem stereo [Fintype ι] [API] (hs : HasSeed A) (hp : 0 < len A H)
    (q : ι → Mor H H) {ε} (he : 0 < ε) :
    ∃ l r : A, 0 < len A l ∧ 0 < len A r ∧ ∃ V,
      pairFee (boxTensor A) V (fun i => dial l r (q i))
        (ε * (len A H * len A l * (len A H * len A r))) := by
  obtain ⟨_,hs⟩ := hs
  obtain ⟨K,T,-,pos,p,J,hj,full,fee⟩ := homogeneous hs hp q ε he
  obtain ⟨L,R,b,u,v⟩ := Part.fronts Kit.color (p false) (p true)
    (fun _ => rfl) (fun _ => rfl)
  let l := K.obj L
  let r := K.obj R
  let e : IsoA (boxTensor A (desk H l r)) (K.obj T) := K.tint b
  obtain ⟨V,w⟩ := K.read_color b hj
  have c (i) (s) : (boxTensor A).Carries e e (dial l r (q i) s)
      ((K.seat (p s)).insert (q i)) := by
    cases s
    · have t := K.red b (.inl ..) (q i)
      rw [u,Kit.seat,Emb.port_inl,Port.insert_inl] at t
      exact t
    · have t := K.blue b (.inl ..) (q i)
      rw [v,Kit.seat,Emb.port_inl,Port.insert_inl] at t
      exact t
  have size : len A H * len A l * (len A H * len A r) = len A (K.obj T) := by
    rw [← len_tObj,← len_tObj,← len_tObj]
    exact (len A).iso e
  have f : 0 < len A l := by
    apply lt_of_le_of_ne ((len A).nonneg _)
    intro h
    rw [← size,← h,mul_zero,zero_mul] at pos
    exact (lt_irrefl _ pos)
  have g : 0 < len A r := by
    apply lt_of_le_of_ne ((len A).nonneg _)
    intro h
    rw [← size,← h,mul_zero,mul_zero] at pos
    exact (lt_irrefl _ pos)
  exact ⟨l,r,f,g,V,by rw [size]; exact (pairFee.frame e w c).mpr ⟨full,fee⟩⟩

end OAI.NumberTheory.Langlands.Law.Swap

