module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.VerticalBook
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.SoundBook
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.ArcCov
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.Capsule
import OAI.NumberTheory.Langlands.FundamentalCurve.Ledger.PageArc
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Crossing from a tangency

Assume a diagonal tangent and unary-axis matching; derive the
existence of the cross arc by rendering the vertical book through
this tangent. Later this arc will compute the entire window.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal

variable [ActiveWindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

namespace Atlas
variable {A : T.Atlas} [A.Valid]
    {w u : NNReal} {f : Profile T.K} {i : J}
open Ledger WireSys


/-- Data sufficient to construct the crossed arc. -/
structure Touch (A : T.Atlas) [A.Valid] (y i : J) (z : T.Z)
    (p : ℝ → WinRead (T.prod J)) (r : ∀ {X}, (T.prod J).pred X → (T.prod J).pred X) :
    Prop extends WinRead.Tangent p (T.const y) r where
  axis {X : _} (x : T.unary.pred X) : r (T.axis y x) = T.axis i (T.D.action.act z x)
  sound (d) : SoundBook (A.page y y) (p d).sp

namespace Touch

variable {z : T.Z} {p : ℝ → WinRead (T.prod J)}
    {r : ∀ {X}, (T.prod J).pred X → (T.prod J).pred X} (h : A.Touch y i z p r)
include h

theorem kernel (f : Profile T.K) (w : NNReal) :
    r (A.kernel y w.property f) = A.kernel i w.property (f.right z) := by
  rw [← A.axis_kernel_tape y w, h.axis, ← T.actAt_axis,
    A.axis_kernel_tape i w, A.actAt_kernel]

omit [ActiveWindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K] in
theorem sound_res : SoundBook (A.page y y) r :=
  SoundBook.tangent h.toTangent h.sound

theorem book : Book i (fun f => (A.page y y (f.right z⁻¹)).post r) where
  holds f := by
    rw [← f.mass_right z⁻¹]
    exact ((A.vertical_book y).holds _).post h.toTangent (fun d => (h.sound d).renders _)
  travels f q := by
    rw [← f.mass_right z⁻¹]
    exact Page.travels_post h.toTangent (fun d => (h.sound d).travels _ q)
  kernel f w := by
    change r ((A.page y y _).K _) = _
    rw [(A.vertical_book y).kernel,h.kernel,← Profile.right_mul,inv_mul_cancel,Profile.right_one]
  restrict {w f g} hg hf X x := by
    rw [← Page.den_post h.toTangent]
    rw [← f.mass_right z⁻¹] at hf
    exact h.sound_res.restrict h.toTangent.obs (A.vertical_book y) (Profile.right_mono _ hg) hf x

theorem valid : A.JetArc y i (A.arc y i) := h.book.valid

theorem mem_cross (hf : f.mass ≤ w) (x : (T.prod J).pred X) :
    (T.const y).mem ((A.arc y i).wCut w f x) := by
  rw [h.book.eq hf x]
  exact h.toTangent.mem _

theorem clear (f) : (A.page y i f).Clear f.mass := by
  intro w hw
  refine ⟨?_, fun x => h.mem_cross hw x⟩
  rw [h.valid.book.kernel, ← h.book.kernel]
  exact h.toTangent.mem _

theorem cross_jet (hf : f.mass ≤ w) (x : (T.prod J).pred X) :
    r (A.jet y w f x) = (A.arc y i).wCut w (f.right z) x := by
  rw [h.book.eq ((f.mass_right z).trans_le hf) x,
    ← Profile.right_mul,mul_inv_cancel,Profile.right_one]
  rfl

theorem cross_den (w) (f : Profile T.K) (X) :
    r ((A.vertical y).den w f X) = (A.arc y i).den w (f.right z) X := by
  rw [Arc.den,Arc.den,h.toTangent.lcyl,(A.vertical_valid y).kernel,h.kernel,h.valid.kernel]

theorem cross_gCut {a b : Profile T.K} (hab : a ≤ b) (hb : b.mass ≤ w)
    (x : (T.prod J).pred X) :
    r ((A.vertical y).gCut w a b x) = (A.arc y i).gCut w (a.right z) (b.right z) x := by
  rw [Arc.gCut,Arc.gCut,← h.cross_den,← h.cross_jet hb]
  exact h.sound_res.grade h.toTangent.obs (A.vertical_book y) hab hb x

theorem cross_capsule {a b : Profile T.K} (hab : a ≤ b) (hb : b.mass ≤ w)
    (x : (T.prod J).pred X) :
    r ((A.vertical y).capsule w a b x) =
      (A.arc y i).capsule w (a.right z) (b.right z) (r x) := by
  have t := h.toTangent
  refine (eq_of_le_of_rk_ge ?_ ?_).symm
  · rw [Arc.capsule,Arc.capsule,← h.cross_den,← h.cross_den]
    have eq (x y) : r ((T.prod J).ten.rect x y) =
        (T.prod J).ten.rect (X := X) (Y := A.tapeWire w) (r x) (r y) := by
      apply eq_of_le_of_rk_ge
      · rw [TensorPP.rect,TensorPP.rect, ← t.cyl, ← t.lcyl]
        exact t.obs.sp_inf_le ..
      rw [(T.prod J).rk_rect,t.rank,t.rank,t.rank,(T.prod J).rk_rect]
    refine sup_le ?_ (t.obs.mono le_sup_right)
    rw [Arc.den,t.lcyl,← TensorPP.rect,← eq]
    exact t.obs.mono le_sup_left
  · rw [t.rank,
      ((A.vertical_valid y).ready hb).rk_capsule (earlier_profile hab) x,
      (h.valid.ready ((b.mass_right z).trans_le hb)).rk_capsule
        (earlier_profile (Profile.right_mono _ hab)),
      (A.vertical_valid y).mult,h.valid.mult,t.rank,← h.cross_den,t.rank]
    change _ ≤ _ * ((b.right z).mass - (a.right z).mass) * _ + _
    rw [b.mass_right,a.mass_right]
    exact le_rfl

end Touch
end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
