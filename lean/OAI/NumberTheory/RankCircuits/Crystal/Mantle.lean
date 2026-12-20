/- Changed for OAI.NumberTheory.EllipticRank. -/
module
public import OAI.NumberTheory.RankCircuits.Crystal.Lydian
public import OAI.NumberTheory.RankCircuits.Crystal.Concert

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open NSA

open Growth ScaleSeq Square Igneous HX
set_option synthInstance.maxSize 4096

variable (z : Archive)

open Arena Tunnel Crystal.Deck Hearth Dynamo Harp Stencil Crystal.Port

variable [z.Ukulele] [z.RichHarp]
namespace Lydian
variable {z} {X : z.Z.Pt} {a : Duet} {c : Clocks}
variable (h : z.Lydian X a c) {i : Stencil} (hi : Sound gS i)
variable {k : Weft} {q : ℝˢ} {o : RealM} {j : Legs}

/-- Column cost at orthogonal focus. -/
def Rates (h : z.Lydian X a c) (i : Stencil) (o : RealM) (j : Legs) (p : ℝˢ) :=
  h.bass.toResonates.Costs p (spread i o j)

include hi

include h in
lemma guarded (bound : ∀ j, (k j : ℝˢ) ≼ₐ[S] 1) (n : Neck z.E q)
    (m : ∀ l, gS.Mod (aspect z.E a c i k q l)) :
    z.Guarded X (ribbon z.E a (vec i) k) q := by
  rw [← pier_rod z.E a c]
  refine h.bass.guarded ?_ n.fine (splice_mod _ _ _ hi m)
  intro b p
  rw [splice_apply,hintCast_mul]
  trop [bound (ifst p),hi.vec_bound zone_gS b (isnd p)]

omit [z.RichHarp] in
lemma rates_toot (orth : IsO o) (n : Neck z.E q)
    (focus : ∀ l, aspect z.E a c i k q l =ₐ[gS.v] o l j) :
    h.Rates i o j (z.toot X (ribbon z.E a (vec i) k) q) := by
  have m l : gS.Mod (aspect z.E a c i k q l) := by trop [focus l,orth.entry l j]
  rw [← pier_rod z.E a c]
  refine (h.bass.toResonates.costs_toot _ n.fine
    (splice_mod _ _ _ hi m)).atMatrix ?_
  intro b p r
  rw [aspect_shape _ _ _ hi.sized,aspect_shape _ _ _ hi.sized]
  unfold spread
  xtrop +cash only [focus (ifst p),focus (ifst r),m (ifst p),m (ifst r),
    weight_mod hi b (isnd p),weight_mod hi b (isnd r)]

omit [z.RichHarp] in
lemma rates_verse (j) :
    h.Rates i 1 j (z.verse X (duetRow a j) (tick c j) i) := by
  rw [verse,z.dense_stem _ (h.clocks j) hi.sized,rod,← ribbon_single,← pier_rod z.E a c]
  have n := neck_rate z.E (duetRow a j) (h.clocks j) hi.sized
  have m l : gS.Mod (aspect z.E a c i (fiberWeft j) (rate i z.E (duetRow a j) (tick c j)) l) := by
    rw [aspect_basis _ _ _ hi.sized]; trop [id_isO.entry l j]
  refine (h.bass.toResonates.costs_duet _ n.fine (splice_mod _ _ _ hi m)).atMatrix ?_
  intro b p r
  simp only [aspect_shape _ _ _ hi.sized,aspect_basis _ _ _ hi.sized,spread]
  trop

lemma total {p q} (orth : IsO o)
    (hp : h.Rates i o 0 p) (hq : h.Rates i o 1 q) :
    p + q =ₐ[gS.v] z.verse X (duetRow a 0) (ifst c) i +
      z.verse X (duetRow a 1) (isnd c) i := by
  have a := h.rates_verse hi 0
  have b := h.rates_verse hi 1
  rw [tick_h] at a
  rw [tick_v] at b
  unfold Rates at *
  refine (hp.add hq).eq (a.add b) fun _ _ _ => ?_
  rw [spread_rotate orth]
  trop

variable [PlaceAPI] {s : Slot} {Y : (z.Pool s).Pt} {b : Duet} {d : Clocks}

lemma finale (orth : IsO o)
    (solos : ∀ j, ∃ p, h.Rates i o j p ∧ z.Song Y (duetRow b j) (tick d j) i p) :
    ∃ p q, z.Song Y (duetRow b 0) (ifst d) i p ∧ z.Song Y (duetRow b 1) (isnd d) i q ∧
      p + q ≤ₐ[gS.v] z.verse X (duetRow a 0) (ifst c) i +
        z.verse X (duetRow a 1) (isnd c) i := by
  obtain ⟨p,hp,lp⟩ := solos 0
  obtain ⟨q,hq,lq⟩ := solos 1
  rw [tick_h] at lp; rw [tick_v] at lq
  exact ⟨p,q,lp,lq,by trop [h.total hi orth hp hq]⟩

end Lydian
end OAI.NumberTheory.RankCircuits.Archive
