module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Signal.Pennant.PennantLift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Supply

/-! Production of reliable post pulses. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion Code Matrix
open scoped Ac Space
set_option autoImplicit false

namespace Signal

variable [Division] [TorsionData] [Phases] [UnaryLaws] [TorsionLaws] [PhaseLaws]


variable {C : Ac.{0}} [Space C] [Abel C] [Measured C] {X Y : C}


omit [PhaseLaws] [TorsionLaws] [Measured C] in

private lemma reliable {L : Type} [AddCommGroup L] (t : Tile L X) (z : L)
    (d : ℤ) (hd : 0 < d + t.q z) {m} (he : (d+t.q z).toNat = m) :
    ∃ post : Burst P X m, post.Reliable ∧ ∀ j, t.lease.emits z d (post.pulse j) := by
  let e r : Module.Basis (Fin m) K0 ((t.badge.track z d 0).code r) :=
    Module.finBasisOfFinrankEq _ _ ((t.badge.track_rank hd 0 r).trans he)
  let post : Burst P X m := ⟨fun i => t.act (fun r => e r i)⟩
  have hm : (t.roll z d 0).has post.eval := Tape.has_desc (fun i => t.weave.ok _)
  obtain ⟨S,hS⟩ := (t.roll z d 0).detect
  refine ⟨post,⟨S,fun x y h => ?_⟩,fun j => ⟨_,rfl⟩⟩
  have hz s : post.eval s (x-y) = 0 := by
    obtain ⟨a,ha⟩ := hm (x-y)
    have : a = 0 := hS a 0 (fun s hs => by simpa [Tape.read,h s hs] using congrFun ha s)
    simpa [this] using (congrFun ha s).symm
  have hz' s : ∑ j, post.pulse j s (bipro.proj (fun _ : Fin m => X) j (x-y)) = 0 := by
    have := hz s
    rw [← bipro.sum_incl_proj (x-y)] at this
    simpa [Burst.eval,Mor.map_sum] using this


  have hz'' := (t.badge.track z d 0).basis_indep t.grid e _ hz'
  exact bipro.el_ext (by simpa [sub_eq_zero] using hz'')


namespace Pennant

omit [Measured C]

open Press

variable (p : Pennant X Y) {z : Probe} {d : ℕ} (h : z.1 + z.2 = 1) (hd : 2 < d)
variable {pre : Burst P X d}
variable (hs : ∃ e : Module.Basis (Fin d) K0 (code d 0), ∀ i j s,
    p.on.incl i ≫ₐ pre.pulse j s =
      (e j).val s • p.g.shift (hi.adr z s) ≫ₐ p.on.incl i)
include h hd hs

omit [TorsionLaws] in
lemma offers_lo :
    ∃ post : Burst P Y (width d false),
      post.Reliable ∧ (∀ j, p.redTile.lease.emits z d (post.pulse j)) ∧
      pre.Lifts post p.enter (aid _) := by
  have q : p.redTile.q z = -2 := by simp [Tile.q,redTile,lo_q,h]
  obtain ⟨post,hr,hp⟩ := reliable p.redTile z d (by omega) (m:=width d false) (by rw [q]; rfl)
  refine ⟨post,hr,hp,fun j => ?_⟩
  obtain ⟨w,hw⟩ := hp j
  obtain ⟨e,he⟩ := hs
  obtain ⟨f,hf⟩ := p.transmit_lo h w
  obtain ⟨c,hc⟩ := p.expand e _ he f
  exact ⟨c,p.redTile.act w,fun s =>
    ⟨by rw [Mor.seq_aid,hw],(hf s).symm.trans (hc s)⟩⟩


lemma offers_hi :
    ∃ post : Burst P Y (width d true),
      post.Reliable ∧ (∀ j, p.greenTile.lease.emits z d (post.pulse j)) ∧
      pre.Lifts post (aid _) p.leave := by
  have q : p.greenTile.q z = 2 := by simp [Tile.q,greenTile,hi_q,h]
  obtain ⟨post,hr,hp⟩ := reliable p.greenTile z d (by omega) (m:=width d true) (by rw [q]; rfl)
  refine ⟨post,hr,hp,fun j => ?_⟩
  obtain ⟨w,hw⟩ := hp j
  obtain ⟨e,he⟩ := hs
  obtain ⟨f,hf⟩ := p.transmit_hi h (by exact_mod_cast hd) w
  obtain ⟨c,hc⟩ := p.expand e _ he f
  exact ⟨c,p.transmit z f,fun s => ⟨by rw [hf,hw],by rw [Mor.seq_aid,hc]⟩⟩

end Pennant

end Signal

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
