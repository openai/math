/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Linen
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Trio
public import OAI.NumberTheory.RankCircuits.Pas.Motion.Edge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth ScaleSeq HX HX.Obj Arena
set_option synthInstance.maxSize 4096

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
variable {S A : NSA.Obj.{0}} [HIdx S]


variable {z : G.R} {b : Board S V} {d : Dial S V} {Y : V.Flag}
variable {m : ℕˢ} {x : HP S (HFin m)} {k l : S ⟶ᵢ fixed ℤ}

local notation "πr" => G.res (Q 1000000)

/-- Additive defect. -/
def Slip (z : G.R) (d : Dial S V) (Y : V.Flag) : Prop :=
  ∀ ⦃k l⦄, LoadsRaw k → LoadsRaw l →
    Mist z ((d k * d l) • Y) (d (k+l) • Y)

/-- Ready to drive. -/
structure Skid (z : G.R) (b : Board S V) (d : Dial S V) (Y : V.Flag) : Prop
    extends Linen b Y where
  limit : z ≼ₐ[πr] 1
  tuned : b.Tuned d
  slip : Slip z d Y

lemma Trio.skid {e y} (t : Trio b d e y)
    (hy : Linen b Y) (hz : z ≼ₐ[πr] 1) (s : Slip z e Y) :
    Skid z b d Y := by
  refine ⟨hy,hz,t.gun,fun k l hk hl => ?_⟩
  rw [t.gun_mul hk hl,t.gun_eq (hk.add hl),mul_smul,mul_smul (y (k+l))]
  exact (s hk hl).smul _


namespace Skid

variable (h : Skid z b d Y)
include h

lemma add (hk : Ready x k) (hl : Ready x l) :
    Mist z ((b.move d x k * b.move d x l) • Y) (b.move d x (k+l) • Y) := by
  rw [h.tuned.move_pair hk hl,h.tuned.move_rev (hk.add hl),smul_add]
  simp only [mul_smul (b.wheel d x _)]
  exact (h.slip hk.loads.driven hl.loads.driven).smul _

lemma forward (hk : Ready x k) {n : ℕˢ}
    (hb : ∀ i, 0 ≤ k i ∧ k i ≤ n) (hn : (n:ℝˢ) ≺ₐ[Q 1000000] m) :
    Mist z (b.move d x k • Y) Y := by
  have s := (dust_mist h.toLoft
    (h.tuned.draft_short (by trop only [h.le]) hk hb hn)).mono h.limit
  rw [mul_smul,mul_smul] at s
  have e := (h.toLinen.shift hk.vol hk.loads.raw hk.free).mono h.limit
  replace s := (s.trans (e.smul _)).trans (h.slip hk.node_raw hk.loads.driven).symm
  replace s := s.smul (d (drive • hpNode x))⁻¹
  simp only [← mul_smul,inv_mul_cancel_left] at s
  have u : Mist z (b.wheel d x (-k) • Y) (d (drive • k) • Y) := by
    rw [Board.wheel_eq,neg_neg,mul_assoc]
    exact s
  rw [h.fueled.wheel_neg d hk] at u
  rw [h.tuned.move_rev hk]
  simpa only [← mul_smul,mul_inv_cancel,one_smul] using u.symm.smul (b.wheel d x k)


variable [Nonempty S]

lemma short (hk : Ready x k)
    (hb : ∀ i, (k i : ℝˢ) ≺ₐ[Q 1000000] m) :
    Mist z (b.move d x k • Y) Y := by
  obtain ⟨i,n,eq,max⟩ : ∃ i, ∃ n : ℕˢ, (n:ℝˢ) = |(k i:ℝˢ)| ∧ ∀ j, -(n:ℤˢ) ≤ k j ∧ k j ≤ n := by
    have s : HFinite S := inferInstance
    have p : Nonempty S := inferInstance
    standardize with s p
    obtain ⟨i,h⟩ := Finite.exists_max (fun i => (k i).natAbs)
    exact ⟨i,(k i).natAbs,by simp,fun j => by specialize h j; omega⟩
  have hn : (n:ℝˢ) ≺ₐ[Q 1000000] m := by trop only [eq,hb i]
  have r : Ready x (iconst S (n:ℤˢ)) :=
    .const hk.vol x (by push_cast; trop only [hk.vol,hn])
  have a := h.forward r (by standardize; simp) hn
  have b' := h.forward (hk.add r) (n:=n+n)
    (by standardize with max; intro j; specialize max j; simp only [Pi.add_apply]; omega)
    (by push_cast; trop only [hn])
  apply (a.symm.smul _).trans
  rw [← mul_smul]
  exact (h.add hk r).trans b'


lemma near (hk : Ready x k) (hl : Ready x l)
    (hb : ∀ i, (k i : ℝˢ) - l i ≺ₐ[Q 1000000] m) :
    Mist z (b.move d x k • Y) (b.move d x l • Y) := by
  have r := hl.neg.add hk
  have a := h.add hl r
  rw [add_neg_cancel_left,mul_smul] at a
  refine a.symm.trans ((h.short r ?_).smul _)
  intro i
  rw [show ((-l + k) i : ℝˢ) = k i - l i by standardize; simp; ring]
  exact hb i


lemma glide_approx_add {u v w : S ⟶ᵢ fixed ℝ}
    (hu : Ready x (tickMany u)) (hv : Ready x (tickMany v))
    (hw : Ready x (tickMany w))
    (hm : 1 ≺ₐ[Q 1000000] (m : ℝˢ))
    (hc : ∀ i, u i + v i - w i ≺ₐ[Q 1000000] m*tick) :
    Mist z ((b.glide d x u * b.glide d x v) • Y) (b.glide d x w • Y) := by
  refine (h.add hu hv).trans (h.near (hu.add hv) hw fun i => ?_)
  rw [show (tickMany u + tickMany v) i = ticks (u i) + ticks (v i) by standardize; rfl, tickMany_apply]
  push_cast
  have a : ((ticks (u i) : ℝˢ) + ticks (v i) - ticks (w i)) * tick ≺ₐ[Q 1000000] m*tick := by
    rw [sub_mul,add_mul]
    trop only [hc i,hm]
  trop only [a]
