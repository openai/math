/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ink.Edge
public import OAI.NumberTheory.RankCircuits.Torque.Toll.GatePrice

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096


lemma HX.Obj.Flag.undo_scale {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} (F : V.Flag)
    {a : ℝˢ} (ha : 0 < a) (n m) :
    (F.scale a⁻¹ n).scale a m = F := by
  ext1 t
  rw [cut_scale ha,cut_scale (by trop),
    show t/a/a⁻¹=t by field_simp]

namespace Pas

lemma Board.Striped.shrink {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
    {S : NSA.Obj.{0}} [HIdx S] {b : Board S V}
    {f : Paint S} {F} (h : b.Striped f F) {a : ℝˢ} (ha : 0 < a) (m) :
    b.Striped (a • f) (F.scale a m) := by
  intro t
  rw [Flag.cut_scale ha, h]
  congr 2
  standardize with ha; funext i
  simp [div_le_iff₀' ha]

end Pas

namespace Ink
open scoped Square.CastFees

variable [PlaceAPI]
variable {z : Archive} {s : Slot} {m : ℕˢ} {D : Rotor z.Spect m}
  {X Y H : (z.main.X s).Flag}


section
omit [PlaceAPI]
lemma Ready.mod (a : Ready s) : s.Mod z.main.u := by trop only [a.1]
lemma Ready.free (_ : Ready s) : 0 ≺ s.a * hsqrt packetLog := by trop only
lemma Ready.live (a : Ready s) : z.main.Live s := by trop only [a.1]
end

omit [PlaceAPI] in
lemma unruffled_test (h : z.main.Unruffled s H) {f} (t : Test z s false f) :
    H.leak f H = 0 := by
  rcases t with rfl|⟨p,i,fee,_,rfl⟩
  · exact Flag.Via.leak (fun _ => by
      intro _ _ l; obtain ⟨x,hx,rfl⟩ := Hom.mem_image.mp l; simpa using hx)
  · have c : z.main.Cheap (z.main.powMat p i) := by trop only [fee]
    exact (h.scalar _ c).leak

lemma voucher_paid {r} (v : z.fixture.Voucher s H r) (a : Ready s)
    (l : r ≺ s.a * hsqrt packetLog) : Paid z s H := by
  refine ⟨⟨⟨_,by trop only,v.box⟩,?_⟩,fun _ t => ?_⟩
  · have p := v.price
    rtrop only [a,l,p]
  · rw [unruffled_test v.unruffled t]; rtrop only

lemma paid_ramp (a : Ready s) : Paid z s (z.main.rampX s) :=
  voucher_paid (z.fixture.voucher_rampX a.mod) a a.free

lemma paid_stripe {f : Paint z.Spect} (pf : Printable z.main.G f) (a : Ready s)
    {k : ℝˢ} (hf : ∀ i, |f i| ≤ k) (hk : k ≼ 1) :
    Paid z s ((z.helm s).stripe f) := by
  have c := z.hawser.cold_covers (s := s) a.live
  obtain ⟨t,te⟩ : ∃ t, t = max k 1 := ⟨_,rfl⟩
  have v := z.fixture.voucher_striped a.mod z.hawser
    (s := s) (by
      exact (((c.stripe pf).box c hf).scale t⁻¹ (by trop only [te,hk])).mono (by xtrop +cash only [te]))
    ((c.stripe pf).shrink (by trop only [te,hk] : 0 < t⁻¹) _)
  have u := (voucher_paid v a a.free).scale (by trop only [te,hk] : t ≼ 1)
  rwa [Flag.undo_scale _ (by trop only [te,hk])] at u

lemma Lot.cash (L : Lot z s) (x : Floats z s X) (p : Paid z s H) :
    ∀ᶠ q in L.typical,
      (lens z s q (X+H)).nd (lens z s q X + lens z s q H) ≺ 1 := by
  obtain ⟨c,hc,b⟩ := p.cheap.boxed
  obtain ⟨t,te⟩ : ∃ t, t = max c 1 := ⟨_,rfl⟩
  have n : 0 < t := by trop
  filter_upwards [L.support,
    L.affine x (p.scale (by trop : t⁻¹ ≼ 1)) ((b.scale _ _).mono (by xtrop +cash only [te]))
      (by trop) (by trop) n.le] with q h g
  rw [(L.shot h).lens_eq,CutMap.map_scale, H.undo_scale n, Flag.undo_scale _ n] at g
  rwa [(L.shot h).lens_eq]
