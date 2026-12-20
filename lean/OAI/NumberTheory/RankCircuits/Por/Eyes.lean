/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Node
public import OAI.NumberTheory.RankCircuits.VF.DigitEy

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

section
omit [PlaceAPI]
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} [C.Rolls] {X Y : C.Obj}

lemma roll_dead {f : X ⟶ₕ Y} (s : f.Surjective) {t}
    (p : X.rollIm t ≤ f.ker) : Y.rollIm t = ⊥ := by
  rw [← Hom.preimage_bot,← Hom.image_le, Hom.image_rollIm,
      s.range,Sub.roll_top] at p
  exact bot_unique p

lemma dead_image {t} (e : Y.rollIm t = ⊥) (f : X ⟶ₕ Y) (U) :
    f.image (VF.seen t U) = f.image U := by
  rw [VF.seen,f.image_sup,Hom.image_rollIm]
  apply sup_eq_left.mpr
  exact (Sub.roll_le_rollIm ..).trans (by rw [e]; exact bot_le)
end

namespace Stage

variable (S : Stage F ξ ε r)
  {a b : Slot} {i j : ℤ} {w h : ℝˢ}

/-- Slot origin matches the digit origin through any sized bar. -/
abbrev reel (_S : Stage F ξ ε r) (w t) := (F.ret y₀).reel r.p w (t / ε⁻¹)

include S

lemma regular (W : Size w ε) : VF.Regular w := by trop [S.e]

lemma inspect (H : Size h ε) : VF.Inspection z r.p h :=
  ⟨S.has,by trop [r.num],H.1.le,by trop [S.e]⟩

variable {X : z.main.H.Obj}

lemma ey (ha : r.Tag ε i a) (W : Size w ε) (H : Size h ε) (l : a.t*r.p.log ≤ w) (t) :
    VF.seen (z.main.G.res h) ((z.main.ey a r.p w).image (S.reel w t)) ≡ₐ[gS]
      VF.seen (z.main.G.res h) ((S.root ha).flag.cut t) := by
  rw [S.root_cut,S.cut_cold]
  exact S.dawn.ey_reel (S.inspect H) (S.sound ha) (S.regular W).sized (.of_le l) _

lemma ey_image (ha : r.Tag ε i a) (f : r.full z.main a ⟶ₕ X)
    (W : Size w ε) (l : a.t*r.p.log ≤ w)
    (H : Size h ε) (e : X.rollIm (z.main.G.res h) = ⊥) (t) :
    (f.comp (z.main.ey a r.p w)).image (S.reel w t) ≡ₐ[gS]
      f.image ((S.root ha).flag.cut t) := by
  simpa only [Hom.image_comp,dead_image e] using ee_image f (S.ey ha W H l t)

lemma root_agree (ha : r.Tag ε i a) (hb : r.Tag ε j b)
    {f : r.full z.main a ⟶ₕ X} {g : r.full z.main b ⟶ₕ X}
    (H : Size h ε) (e : X.rollIm (z.main.G.res h) = ⊥)
    (p : ∀ x, z.main.Width x → f.comp (z.main.ey a r.p x) = g.comp (z.main.ey b r.p x))
    (t) :
    f.image ((S.root ha).flag.cut t) ≡ₐ[gS]
      g.image ((S.root hb).flag.cut t) := by
  have W : Size (a.t*r.p.log + b.t*r.p.log) ε := by trop [r.log]
  refine (S.ey_image ha f W (by trop) H e t).symm.trans ?_
  rw [p _ ((S.regular W).width z)]
  exact S.ey_image hb g W (by trop) H e t

lemma res_wire (ha : r.Tag ε i a) (hb : r.Tag ε i b) (l : b ≤ a)
    (H : Size h ε) (e : X.rollIm (z.main.G.res h) = ⊥)
    {M : S.Machine X} {g} (p : Wire (S.root hb) M g) :
    Wire (S.root ha) M (g.comp (z.main.resY a b r.p .canon)) := by
  refine ⟨p.epi.comp (z.main.resY_surj_canon (S.live ha) l S.has),
    p.link.comp (((S.land ha).link_res l (S.land hb)).retag _), fun t => ?_⟩
  apply EqAt.trans _ (p.cut t)
  apply S.root_agree ha hb H e
  intro x hx
  rw [Hom.comp_assoc,z.main.resY_ey (S.live ha) l S.has hx]


lemma bar_res (ha : r.Tag ε i a) (hb : r.Tag ε i b) (l : b ≤ a) (H : Size h ε) :
    Bridge (S.bar ha H) (S.bar hb H) ((z.main.resY a b r.p .canon).bar (z.main.G.res h)) := by
  unfold bar
  apply Wire.bridge
  apply (S.inlet ha h).cancel
  convert S.res_wire ha hb l H (S.bar_block hb H).free.kill (S.inlet hb h) using 1
  ext; rw [Hom.comp_apply,Hom.comp_apply]; exact Hom.bar_toBar ..

variable (ha : r.Tag ε i a) (hb : r.Tag ε j b) (ij : i < j)
include ha hb ij

lemma lens_dead : (z.main.Lens a b r.p).rollIm (z.main.G.res (S.kill a b)) = ⊥ :=
  roll_dead (S.lo_wire ha hb ij).epi (S.killed ha hb ij)

lemma hi_wire : Wire (S.root hb) (S.lensM ha hb ij) (z.main.hi a b r.p) :=
  ⟨z.main.hi_surj (S.pairing ha hb ij),S.hi_link ha hb ij,fun t =>
    (S.root_agree hb ha (S.kill_size ha hb) (S.lens_dead ha hb ij)
       (fun _ h => (z.main.lo_ey (S.pairing ha hb ij) h).symm) t).trans
      ((S.lo_wire ha hb ij).cut t)⟩


lemma hi (H : Size h ε) (f : r.tube z.main b h ⟶ₕ z.main.Lens a b r.p)
    (e : f.comp (r.into z.main b h) = z.main.hi a b r.p) :
    Bridge (S.bar hb H) (S.lens ha hb ij) f :=
  ((S.inlet hb h).cancel (by rw [e]; exact S.hi_wire ha hb ij)).bridge

lemma focus {a' b'} (ha' : r.Tag ε i a') (hb' : r.Tag ε j b') (la : a' ≤ a) (lb : b' ≤ b) :
    Bridge (S.lens ha hb ij) (S.lens ha' hb' ij) (z.main.focus a b a' b' r.p) := by
  unfold lens
  apply Wire.bridge
  apply (S.lo_wire ha hb ij).cancel
  rw [(z.main.focus_comm (S.pairing ha hb ij) la lb (S.pairing ha' hb' ij)).1]
  exact S.res_wire ha ha' la (S.kill_size ha' hb') (S.lens_dead ha' hb' ij)
    (S.lo_wire ha' hb' ij)
