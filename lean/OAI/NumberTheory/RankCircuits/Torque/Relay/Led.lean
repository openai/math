/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Relay.Stats

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Pas

variable {S : NSA.Obj.{0}}

namespace Bit

variable (p : Bit S)

@[internal] def wink (i : Bool) (r : ℝˢ) : Paint S := ★(fun s => if p.get s = i then r else 0)

lemma wink_take (i j r) : p.take j (p.wink i r) = iconst S (if j=i then r else 0) := by
  split <;> rename_i e <;> standardize <;> funext s <;> simp [e]

lemma wink_bound (i r) (s) : |p.wink i r s| ≤ |r| := by
  standardize
  dsimp; split <;> simp

lemma wink_nonneg (i) {r} (hr : 0 ≤ r) (s) : 0 ≤ p.wink i r s := by
  standardize with hr
  dsimp; split <;> simp [hr]

lemma wink_tones [HIdx S] (i r) : tones (p.wink i r) ≤ 2 := by
  standardize
  norm_cast
  apply le_trans _ ((Finset.card_insert_le r {0}).trans (by simp))
  apply Finset.card_le_card
  intro x hx
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
  split <;> simp

lemma wink_print [HIdx S] {G : Scale} (g : 1 ≺ G.v)
    (i) {r} (hr : r ≼ 1) : Printable G (p.wink i r) := by
  refine ⟨(p.wink_tones ..).trans (by trop), fun s => (p.wink_bound i r s).trans (by trop)⟩

end Bit

namespace Board

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} [HIdx S]
variable (b : Board S V) (p : Bit S)

def band (i : Bool) := (b.leg p i i).range

namespace Covers

variable {b} {ok} (h : b.Covers ok)
include h

lemma send_striped (f : Paint S) {X : V.Flag} (x : b.Striped f X)
    (Y : Bool → V.Flag) (y : ∀ i, b.Striped (p.take i f) (Y i)) :
    h.send p X = (Y false).prod (Y true) :=
  h.send_eq p X Y (fun i j => x.image h (y j) (h.ok_leg ..) (p.fits_send i j _))
    (fun i j => (y i).image h x (h.ok_leg ..) (p.fits_recv i j _))

lemma band_striped (i) :
    b.Striped (p.wink i 1) (b.band p i).flag := by
  intro t
  rw [Sub.cut_flag]
  split
  · symm; apply h.patch_bot
    intro s; trop [p.wink_bound i 1 s]
  split
  · symm; apply h.patch_top
    intro s; exact le_trans (by assumption) (p.wink_nonneg i zero_le_one s)
  · unfold band
    rw [leg_diag]
    rename_i l u
    suffices patch (p.wink i 1) t = p.tint i by rw [this]
    standardize with l u
    funext s; dsimp
    apply Bool.eq_iff_iff.mpr
    split <;> simp_all

lemma send_wink (i) (r : ℝˢ) (m : G.Mod r) {X : V.Flag}
    (x : b.Striped (p.wink i r) X) :
    h.send p X = if i then (0 : V.Flag).prod (V.const r m)
      else (V.const r m).prod (0 : V.Flag) := by
  rw [h.send_striped p _ x (fun j => if j=i then V.const r m else 0)]
  · cases i <;> rfl
  · intro j
    rw [p.wink_take]
    split
    · exact h.stripe_const
    · exact h.stripe_const

lemma send_band (i) :
    h.send p (b.band p i).flag =
      if i then (0 : V.Flag).prod (V.const 1 (by trop))
      else (V.const 1 (by trop)).prod (0 : V.Flag) :=
  h.send_wink p i 1 _ (h.band_striped p i)

lemma band_dim (i) :
    (b.band p i).dim + (b.band p i).dim = V.dim := by
  have e := congrArg Flag.tr (h.send_band p i)
  rw [send_def,Iso.tr_move,Flag.tr_prod,Sub.indicator_tr] at e
  cases i <;> simpa using e

/-- Send the transformed bit-zero header to a graph. -/
lemma sling (v u : V.Aut)
    (warp : ∀ i, u.hom * (b.leg p i false * (v.hom * b.leg p false false)) =
      b.leg p i true * (v.hom * b.leg p false false)) :
    h.send p (v.move (b.band p false).flag) = u.graph.flag := by
  have g (i) (x : V.El ⊤) (hx : (v.image (b.band p false)).contains x) :
      u (b.leg p i false x) = b.leg p i true x := by
    obtain ⟨y,my,rfl⟩ := Hom.mem_image.mp hx
    obtain ⟨z,rfl⟩ := Hom.mem_range.mp my
    simp only [← Hom.mul_apply, warp i]
  apply Obj.Flag.ext
  intro t
  rw [send_def,Iso.cut_move,Flag.cut_prod,Iso.cut_move,Sub.cut_flag,Sub.cut_flag]
  split
  · rw [Hom.image_bot,Flag.Duo.bot,Hom.image_bot]
  split
  · simp only [Hom.image_top,Iso.range_eq,Flag.Duo.top]
  apply Sub.eq_of_le_of_dim_ge
  · rw [Hom.image_le_iff]
    intro w hw
    rw [Sub.mem_prod] at hw
    rw [h.relay_hom,remix_apply,Hom.pair_mem_graph,Hom.apply_add,g _ _ hw.1,g _ _ hw.2]
  · rw [Iso.dim_image, Sub.dim_prod,Iso.dim_image,h.band_dim,Hom.dim_graph]
