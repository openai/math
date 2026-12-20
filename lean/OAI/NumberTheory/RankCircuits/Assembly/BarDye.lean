/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Bar
public import OAI.NumberTheory.RankCircuits.Assembly.Maps
public import OAI.NumberTheory.RankCircuits.WFlags.Dye
public import OAI.NumberTheory.RankCircuits.Square.WC.Free
public import OAI.NumberTheory.RankCircuits.Square.WC.Rebate

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth HX HX.Obj Square

set_option synthInstance.maxSize 4096

namespace Square.Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
  [H.Rolls] {X Y : C.Obj} {X' Y' : HPrime → H.Obj} {p : HPrime}
  (a : w.Bundle X X') {b : w.Bundle Y Y'}

def barRed (p : HPrime) (h : G.R) (U : X.Sub) :=
  ((X' p).toBar h).image (a.red p U)

@[legal] theorem legal_barRed : Legal (@barRed G _ C _ H t w _) := by
  unfold barRed; legal


variable [w.Sound]
def barDy (p : HPrime) (h : G.R) (F : X.Flag) :=
  ((X' p).toBar_surjective h).push (a.dy p F)

def barDye (hp : p ∈ t.primes) (h : G.R) : CutMap X ((X' p).bar h) :=
  (((X' p).toBar_surjective h).cutMap).comp (a.dye hp)

omit [w.Sound] in
@[legal] theorem legal_barDy : Legal (@barDy G _ C _ H t w _) := by unfold barDy; legal
omit [w.Sound] in
@[legal] theorem legal_barDye : Legal (@barDye G _ C _ H t w _) := by unfold barDye; legal


variable (h : G.R) (F : X.Flag)

theorem cut_barDy (hp : p ∈ t.primes) (r) :
    (a.barDy p h F).cut r = a.barRed p h (F.cut r) := by
  simp [barDy, a.cut_dy hp, barRed]

theorem barDye_apply (hp : p ∈ t.primes) (U) :
    (a.barDye hp h) U = a.barRed p h U := rfl

theorem barDy_eq (hp : p ∈ t.primes) :
    a.barDy p h F = (a.barDye hp h).map F := by
  ext1; exact a.cut_barDy _ _ hp _

variable {h a F}
variable {f : X ⟶ₕ Y} {f' : X' p ⟶ₕ Y' p}

theorem Spec.barRed_maps (s : a.Spec b p f f') (h : G.R) {U V} (i : f.image U ≤ V) :
    (f'.bar h).image (a.barRed p h U) ≤ b.barRed p h V := by
  rw [barRed, f'.bar_image_toBar]
  exact Hom.image_mono _ (s.red_maps i)

theorem Spec.barDy_via (s : a.Spec b p f f') (h : G.R) {L} (i : F.Via f L) :
    (a.barDy p h F).Via (f'.bar h) (b.barDy p h L) := by
  intro r
  rw [a.cut_barDy _ _ s.mem, b.cut_barDy _ _ s.mem]
  exact s.barRed_maps _ (i _)

variable [w.IsFree]
variable (a)

theorem barRed_free (hp : p ∈ t.primes) (l : 0 ≤ h) (u : h ≤ G.res t.bar) (U) :
    (a.barRed p h U).Free h U.dim :=
  (a.free_red hp _).image_toBar (a.free hp) l u

theorem barDye_homothetic (hp : p ∈ t.primes) (l : 0 ≤ h) (u : h ≤ G.res t.bar) :
    (a.barDye hp h).Homothetic h :=
  fun U => (a.barRed_free hp l u U).dim

variable {a}

/-- Bar leakage loss paid by full refund. -/
theorem Spec.barRed_loss (s : a.Spec b p f f') (l : 0 ≤ h) (u : h ≤ G.res t.bar) (U V) :
    h * (f.image U).leak V - ((f'.bar h).image (a.barRed p h U)).leak (b.barRed p h V)
      ≤ a.refund b f U V p := by
  rw [s.refund_eq]
  let T := (Y' p).toBar h
  apply le_trans _ (T.leak_image_le ..)
  rw [barRed,f'.bar_image_toBar]
  change h * _ - (T.image _).leak (T.image _) ≤ _
  rw [Sub.leak_eq,Sub.leak_eq, ← T.image_sup]
  change h * _ - ((T.image (f'.pass _ _)).dim - (b.barRed p h V).dim)
    ≤ (b.barRed p h (f.pass U V)).leak _
  have i := (b.barRed_free s.mem l u (f.pass U V)).dim
  have j := (b.barRed_free s.mem l u V).dim
  rw [show f.image U ⊔ V = f.pass U V from rfl]
  cash [(b.barRed p h (f.pass U V)).dim_le_add_leak
    (T.image (f'.pass (a.red p U) (b.red p V)))]

theorem Spec.barRed_leak (s : a.Spec b p f f') (l : 0 ≤ h) (u : h ≤ G.res t.bar) (U V) :
    ((f'.bar h).image (a.barRed p h U)).leak (b.barRed p h V)
      ≤ h * (f.image U).leak V :=
  (Sub.leak_mono_left (s.barRed_maps h (le_refl (f.image U))) _).trans
    ((b.barDye_homothetic s.mem l u).leak (f.image U) V)

theorem Spec.barDy_leak (s : a.Spec b p f f') (l : 0 ≤ h) (u : h ≤ G.res t.bar) (F L) :
    (a.barDy p h F).leak (f'.bar h) (b.barDy p h L) ≤ h * F.leak f L := by
  layer x
  rw [a.cut_barDy _ _ s.mem, b.cut_barDy _ _ s.mem]
  exact s.barRed_leak l u ..

omit [w.IsFree] in
theorem Spec.barDy_move {u : X ≃ₕ Y} {v : X' p ≃ₕ Y' p}
    (s : a.Spec b p u.hom v.hom) (h : G.R) (F) :
    b.barDy p h (u.move F) = (v.bar h).move (a.barDy p h F) := by
  simp only [barDy, s.dy_move]
  ext1 r
  rw [Hom.Surjective.cut_push, Iso.cut_move, Iso.cut_move, v.bar_hom,
    Hom.Surjective.cut_push, Hom.bar_image_toBar]
