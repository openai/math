/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Span.Deep
public import OAI.NumberTheory.RankCircuits.Pas.Span.Stride

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
set_option synthInstance.maxSize 4096


namespace Pas
variable {H T : Slot} {p : HPrime}

/-- Admissible positive tag power. -/
def Jump (p : HPrime) (k : ℕˢ) :=
  0 < k ∧ (QS 10000004).Mod (p.num ^ k)

lemma Jump.stdTag (hp : InPacket p) {j : ℕ} (pos : 0 < j) : Jump p (std j) := by
  have h : p.num ^ std j = p.num ^ j := by standardize; rfl
  exact ⟨by standardize; exact pos, by rw [h]; exact (show (QS 10000004).Mod p.num by trop).pow j⟩

lemma rise {k : ℕˢ} (h : 0 < k) : p.num ≤ p.num ^ k := by
  have g : 1 ≤ p.num := by trop
  standardize with h g
  exact le_self_pow₀ g h.ne'

lemma Barlet.good (b : Barlet T H) (hs : H.Good gS) : T.Good pin := by trop


private lemma lowerSlot (T : Slot) {x : ℝˢ} (hx : 0 < x) :
    ∃ L : Slot, HitAlign L T x ∧ L.t = lampWidth := by
  let I := HB.mk (T.a/x) (T.b/x) (div_pos T.a_pos hx) (div_lt_div_of_pos_right T.lt hx)
  have i : I.b ≤ 2*I.a := by
    unfold I; rw [HB.a_mk,HB.b_mk,← mul_div_assoc]
    exact div_le_div_of_nonneg_right T.b_le hx.le
  let L := Slot.mk I lampWidth (by trop only) i
  refine ⟨L, ⟨hx, ?_,?_⟩, Slot.t_mk ..⟩
  all_goals simp [L,I,Slot.a,Slot.b,mul_div_cancel₀ _ hx.ne']

lemma Barlet.arrive (b : Barlet T H) (z : Archive)
    (hs : H.Good gS) (hp : InPacket p) {k} (j : Jump p k) :
    ∃ L, Arrival z L T H p k ∧ L.t = lampWidth := by
  have up : p.num ≤ p.num ^ k := rise j.1
  obtain ⟨L,h,w⟩ := lowerSlot T (p.num_pos.trans_le up)
  have l : Low L := by
    rw [Low,h.ell,w]
    exact ⟨by trop only [hs,b.1,h.left,hp,up,j.2],b.2.1,b.2.2,by trop only⟩
  exact ⟨_,⟨l,hs,b.1,by trop only [l],by trop only [b.good hs],
    hp.has _, j.1,h.left,h.right⟩,w⟩

end Pas


namespace VF.Arrival
open Shore
variable {z : Archive} {L T H : Slot} {p : HPrime} {k : ℕˢ}
variable (a : Arrival z L T H p k)
include a

lemma barlet : Barlet T H :=
  ⟨a.sub, a.pair.align.ell ▸ a.low.2.1, a.pair.align.ell ▸ a.low.2.2.1⟩


lemma replay {T' H'} (hs' : H'.Good gS) (b : Barlet T' H') (i : T.I = T'.I) :
    Arrival z L T' H' p k :=
  ⟨a.low, hs', b.1, a.pair.low, by trop only [b.good hs'], a.pair.has,
    a.pair.pos, (congrArg HB.a i).symm.trans a.pair.left, (congrArg HB.b i).symm.trans a.pair.right⟩

lemma sandwich (hp : InPacket p) (w : L.t = lampWidth) :
    z.main.fare p inside.deep ≤ hitCost' L T p k ∧
    hitCost L T p k ≤ z.main.fare p outside.deep := by
  have s : T.t / (p.num ^ k) ≤ lampWidth * wickRatio := by
    trop only [hp,a.main,a.sub.t,rise (p:=p) a.pair.pos]
  rw [fare,fare,factor,factor,mul_sub,mul_add,mul_one,hitCost',hitCost,w]
  exact ⟨mul_le_mul_of_nonneg_right (sub_le_sub_left s _) p.log_pos.le,
    mul_le_mul_of_nonneg_right (add_le_add_right s _) p.log_pos.le⟩


omit a in
lemma nominal (w : L.t = lampWidth) :
    spanFrac T H * spaceDeep H p = hitDim L T p := by
  rw [spanFrac,spaceDeep,hitDim,w]
  field_simp [H.nu_pos.ne']

lemma stride_size : Sized (spanFrac T H) := by trop only [a.good_high,a.good_tile]


lemma stride_pos : 0 < z.main.G.res (spanFrac T H) := by rtrop only [a.stride_size]

lemma nominal_res
    (hp : InPacket p) (w : L.t = lampWidth) :
    z.main.G.res (spanFrac T H) * z.main.G.res (spaceDeep H p) =
      (z.main.Lens L T p).volumeUnit := by
  rw [a.unit_lens,a.dim_lens,← nominal w]
  exact (Scale.res_mul ((a.stride_size).2.1.mono (by trop only))
    (space_props z a.good_high hp).2.2).symm
