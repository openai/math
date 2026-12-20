/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Hot

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth Square HX
open Igneous Igneous.Freeze
set_option synthInstance.maxSize 4096

section
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y : C.Obj}

def Across (f : X ⟶ₕ Y) (a : X.Aut) (b : Y.Aut) : Prop :=
  f.comp a.hom = b.hom.comp f

namespace Across

variable {f : X ⟶ₕ Y} {a a' : X.Aut} {b b' : Y.Aut}

lemma eq (h : Across f a b) : f.comp a.hom = b.hom.comp f := h

lemma apply (h : Across f a b) {s} (x : X.El s) : f (a x) = b (f x) := by
  rw [← Hom.comp_apply,h.eq,Hom.comp_apply]

lemma of_apply (h : ∀ x : X.El ⊤, f (a x) = b (f x)) : Across f a b := by
  unfold Across; ext x
  rw [Hom.comp_apply,Hom.comp_apply]; exact h x

lemma one (f : X ⟶ₕ Y) : Across f 1 1 := of_apply (by simp)

lemma mul (h : Across f a b) (h' : Across f a' b') : Across f (a*a') (b*b') :=
  of_apply (by intro; rw [Obj.Iso.mul_apply,h.apply,h'.apply,Obj.Iso.mul_apply])

lemma inv (h : Across f a b) : Across f a⁻¹ b⁻¹ :=
  of_apply (by intro x; simpa using congrArg (fun y => b⁻¹ y) (h.apply (a⁻¹ x)).symm)

end Across


end

namespace Deck.Link

variable {z : Archive} {p : HPrime} {X Y : z.main.H.Obj}
variable {K : Deck z p X} {L : Deck z p Y} {f : X ⟶ₕ Y}
variable (T : Torch z)

lemma seat (h : K.Link L f) (P) :
    f.comp (K.helm.seat P) = (L.helm.seat P).comp f :=
  h (z.hitch_ok p P)

lemma across (h : K.Link L f) (A) : Across f (K.unit A) (L.unit A) := by
  by_cases ha : z.main.UnitLocal A
  · exact h.unit ha
  · rw [Deck.unit,Deck.unit,dite_eq_right ha,dite_eq_right ha]
    exact .one _

lemma wind (h : K.Link L f) (u) : Across f (K.wind T u) (L.wind T u) := h.across _

lemma gun (h : K.Link L f) (k) : Across f (K.gun T k) (L.gun T k) := h.wind T _
lemma mast (h : K.Link L f) (k) : Across f (K.mast T k) (L.mast T k) := h.wind T _
lemma yaw (h : K.Link L f) (k) : Across f (K.yaw T k) (L.yaw T k) := h.wind T _

variable {m : ℕˢ} (x : HP z.Spect (HFin m))

lemma shift (h : K.Link L f) (k) : Across f (K.helm.shift x k) (L.helm.shift x k) :=
  h.across _

lemma roll (h : K.Link L f) (k) : Across f (K.roll T x k) (L.roll T x k) :=
  (h.gun T _).mul (((h.gun T _).inv.mul (h.shift x _)).mul (h.gun T _))


lemma swing (h : K.Link L f) (w) : Across f (K.swing T x w) (L.swing T x w) :=
  h.roll T x _

end Deck.Link



structure CabinLink (z : Archive) {s t : Slot} (f : z.main.X s ⟶ₕ z.main.X t) : Prop where
  src : z.main.Live s
  dst : z.main.Live t
  br {A} : z.main.CheapB A →
    f.comp (z.main.br s A) = (z.main.br t A).comp f



lemma link_res (z : Archive) {s t} (hs : z.main.Live s) (ht : t ≤ s) :
    CabinLink z (z.main.res s t) :=
  ⟨hs,hs.mono ht,z.main.res_br hs ht⟩

lemma link_rad (z : Archive) {s} (hs : z.main.Live s) (a) :
    CabinLink z (z.main.rad s a) :=
  ⟨hs,hs,fun h => z.main.rad_br hs h a⟩

namespace CabinLink

variable {z : Archive} {s t : Slot} {f : z.main.X s ⟶ₕ z.main.X t}
variable (h : CabinLink z f)
include h

lemma seat {P} (hp : LoadsMat P) :
    f.comp ((z.helm s).seat P) = ((z.helm t).seat P).comp f :=
  h.br ((z.main.cheapB_vert _).mpr
    (z.hawser.cheap (Hawser.fits_of_loads (by trop) (by trop) hp)))

lemma pilot (A) : Across f (z.main.pilot s A) (z.main.pilot t A) := by
  by_cases ha : z.main.ReadyPilot A
  · unfold Across
    rw [z.main.pilot_hom h.src ha,z.main.pilot_hom h.dst ha]
    exact h.br ha.cheap
  · rw [Station.pilot,Station.pilot,dite_eq_right (mt And.right ha),dite_eq_right (mt And.right ha)]
    exact .one _

variable (T : Torch z)

lemma cold (u) : Across f (T.cold s u) (T.cold t u) := h.pilot _

lemma gun (k) : Across f (T.gun s k) (T.gun t k) := h.cold T _
lemma mast (k) : Across f (T.mast s k) (T.mast t k) := h.cold T _
lemma yaw (k) : Across f (T.yaw s k) (T.yaw t k) := h.cold T _


variable {m : ℕˢ} (x : HP z.Spect (HFin m))

lemma shift (k) : Across f ((z.helm s).shift x k) ((z.helm t).shift x k) := h.pilot _

lemma roll (k) : Across f (T.roll s x k) (T.roll t x k) :=
  (h.gun T _).mul (((h.gun T _).inv.mul (h.shift x _)).mul (h.gun T _))

lemma swing (w) : Across f (T.swing s x w) (T.swing t x w) :=
  h.roll T x _

end CabinLink
end OAI.NumberTheory.RankCircuits.Pas
