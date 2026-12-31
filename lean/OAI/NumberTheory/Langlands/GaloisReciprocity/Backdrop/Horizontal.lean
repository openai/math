module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.Piece
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.AxisRead
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.Sb.SbPairTensor
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic

/-!
# Product-horizontal reading of leak rank
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop

open scoped Ac
open ArithmeticIntersections FundamentalCurve WireSys

private theorem swell {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    (D p q : L) (h : D ⊓ p = ⊥) :
    gap q (D ⊔ p) + rk p = rk (D ⊔ p ⊔ q) - rk D := by
  have hr := rk_sup_add_rk_inf D p
  rw [h, rk_bot] at hr
  rw [gap_eq, sup_comm q]
  linarith only [hr]

variable {B : Base} {T : Tower B}

private theorem read_swell [B.R.NeutralTensor] {J : Type} [Finite J] (i : J)
    {X Y : B.R.N} (D : T.unary.pred (X ⊗ₒ Y))
    (a a' : T.unary.pred X) (b b' : T.unary.pred Y) :
    rk (T.axis i D ⊔ (T.prod J).ten.rect (T.axis i a) (T.axis i b) ⊔
      (T.prod J).ten.rect (T.axis i a') (T.axis i b')) - rk (T.axis i D) =
      rk (D.val ⊔ Sb.tensor a.val b.val ⊔ Sb.tensor a'.val b'.val) - rk D.val := by
  rw [← Emb.app_rect, ← Emb.app_rect, ← RawPP.Hom.app_sup, ← RawPP.Hom.app_sup,
    Emb.rk_app, Emb.rk_app]

  rw [← T.D.sub.incl.rk_app, RawPP.Hom.app_sup, RawPP.Hom.app_sup, Emb.app_rect,
    Emb.app_rect, Arith.wires_rect, Arith.wires_rect]
  rfl

variable [B.Valid] [B.R.Ambient] [T.Valid] [SecondCountableTopology T.K] [LevelSourceAPI]

theorem kiln_rk (c : Backdrop T) (A : T.Atlas) [A.Valid] [A.Unit]
    (w : ℝ) {F : Profile c.sky.G} (hf : F.mass ≤ w) :
    rk ((c.seat A).l.kernel w F) = w - F.mass := by
  have h := A.rk_kernel true (F.mass_nonneg.trans hf) (F.pull c.q.proj)
  rw [A.kernel_axis, Emb.rk_app, A.mult, one_mul,
    F.mass_pull _ c.q.proj_surjective, max_eq_left (sub_nonneg.mpr hf)] at h
  rw [c.kiln_post A]
  exact h

namespace Spark

variable {c : Backdrop T} {d e : ℝ} (s : c.Spark e)
    (A : T.Atlas) [A.Valid] [A.Unit] (h : e ≤ d)

omit [B.Valid] [B.R.Ambient] [T.Valid] [SecondCountableTopology T.K] [LevelSourceAPI] in
theorem mass_le : s.g.mass ≤ e := s.mass.trans_le (sub_le_self _ s.pos.le)

variable [KernelAPI] [RakeAPI] [c.Valid]

open Seat.Seam

private theorem swell_seam (F H : Profile c.sky.G) (hf : (F + H).mass ≤ d) :
    let M := s.seam A h
    let k := (c.seat A).l
    M.leak F H * s.m + (d - (F + H).mass) * s.m =
      rk (M.D ⊔ (k.kernel d (F + H)).tensor M.N ⊔
        (M.multiplier F).tensor (k.kernel e H)) - rk M.D := by
  intro M k
  have ht := (s.valid A h).big.generic
  rw [← swell _ _ _ (bot_unique ((inf_le_inf le_rfl
    (Sb.tensor_mono le_top le_rfl)).trans_eq ht)), Sb.rk_tensor]
  have hr : rk M.N = s.m := (c.kiln_rk A e s.mass_le).trans (by rw [s.mass, sub_sub_cancel])
  have hr' : rk (k.kernel d (F + H)) = d - (F + H).mass := c.kiln_rk A d hf
  rw [hr, hr', leak, show M.m = s.m from rfl, div_mul_cancel₀ _ s.pos.ne']

variable [T.ProductLaws]

/-- Reading the leakage term in the two-axis product. -/
theorem read_leak {J : Type} [Finite J] (i y : J)
    (F H : Profile c.sky.G) (hf : (F + H).mass ≤ d) :
    let he := s.width.le
    let hd := he.trans h
    let D := A.Γ y hd (A.kernel y he s.f)
    (s.seam A h).leak F H * s.m + (d - (F + H).mass) * s.m =
      rk (D ⊔ (T.prod J).ten.rect
            (A.kernel i hd ((F + H).pull c.q.proj))
            (A.kernel i he (s.g.pull c.q.proj)) ⊔
          (T.prod J).ten.rect
            (A.kernel i hd ((s.g + F).pull c.q.proj))
            (A.kernel i he (H.pull c.q.proj))) - rk D := by
  dsimp only
  rw [s.swell_seam A h F H hf, Tower.Atlas.Γ,
    A.braid_sections_kernel _ _ y i s.lsc,
    A.kernel_axis, A.kernel_axis, A.kernel_axis, A.kernel_axis,
    read_swell]
  rw [N, multiplier, c.kiln_post, c.kiln_post, c.kiln_post, c.kiln_post]
  rfl

end Spark
end OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop
