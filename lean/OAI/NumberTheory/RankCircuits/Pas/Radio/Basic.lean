/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Hot

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX Pas
set_option synthInstance.maxSize 4096

namespace Pas

abbrev Radio (z : Archive) (p : HPrime) := z.k.fin p ⟶ᵢ Swarm z

variable {z : Archive} (T : Torch z) {p : HPrime}


namespace Radio
scoped instance : One (Radio z p) := ⟨★(1)⟩
scoped instance : Mul (Radio z p) := ⟨fun u w => ★(u*w)⟩
scoped instance : Inv (Radio z p) := ⟨fun u => ★(u⁻¹)⟩
end Radio
open scoped Radio

variable {u w : Radio z p}

@[internal] def Ringing (u : Radio z p) : Prop :=
  ★(∀ v σ i q, ‖verticalAt v σ (u v σ i q)‖ = 1)

lemma Ringing.one : Ringing (1 : Radio z p) := by standardize; simp

lemma Ringing.mul (h : Ringing u) (g : Ringing w) : Ringing (u*w) := by
  standardize with h g; simp [h,g]

lemma Ringing.inv (h : Ringing u) : Ringing u⁻¹ := by standardize with h; simp [h]

lemma Ringing.cancel (h : Ringing u) : u * u⁻¹ = 1 := by
  standardize with h; funext v σ i q
  apply mul_inv_cancel₀
  intro e; have := h v σ i q; rw [e] at this; simp at this


@[internal] def tuner (T : Torch z) (u : Radio z p) : z.main.localMat p :=
  ★[a := T.keys](fun v σ => bundle (fun i => Keys.mat a (u v σ i)))

lemma tuner_one : tuner T (1 : Radio z p) = 1 := by
  refine arr_ext fun v => ?_
  refine (show tuner T (p:=p) 1 v = T.branch 1 by standardize; rfl).trans ?_
  rw [T.branch_one]; standardize; rfl


lemma tuner_mul (u w : Radio z p) : tuner T (u*w) = tuner T u * tuner T w := by
  refine arr_ext fun v => ?_
  refine (show tuner T (u*w) v = T.branch (u v * w v) by standardize; rfl).trans ?_
  rw [T.branch_mul]; standardize; rfl

lemma Ringing.ok (hp : TestPrime z.E p) (h : Ringing u) : z.main.OkLocal (tuner T u) := by
  have f : HFinite (Rest z) := inferInstance
  standardize with h hp f
  classical
  intro v σ i j
  dsimp only
  rw [bundle_apply,← verticalAt_apply]; split
  · exact Keys.floor_mat _ hp _ (fun q => (h _ _ _ q).le) ..
  · simp

lemma Ringing.unit (hp : TestPrime z.E p) (h : Ringing u) : z.main.UnitLocal (tuner T u) :=
  ⟨h.ok T hp,_,h.inv.ok T hp,by rw [← tuner_mul,h.cancel,tuner_one]⟩

@[internal] def broadcast (p) (j : ℤˢ) (b : Swarm z) : Radio z p :=
  ★(fun v σ => b (tag v j σ))

@[internal] def emit (p) (a : Vibe z) : Radio z p := broadcast p 0 (uniform a)

lemma ringing_broadcast {b : Swarm z} (h : Cooled p b) (j) : Ringing (broadcast p j b) := by
  standardize with h; exact fun _ _ i q => (h _ i q).2 _

lemma ringing_emit {a} (h : Cooled p (uniform a)) : Ringing (emit (z:=z) p a) :=
  ringing_broadcast h 0


namespace Deck
variable {p : HPrime} {u w : Radio z p} {X : z.main.H.Obj} (K : Deck z p X)

def play (u : Radio z p) : X.Aut := K.unit (tuner T u)

@[legal] theorem legal_play : Legal (@play z T) := by unfold play; legal

lemma play_one : K.play T 1 = 1 := by rw [play,tuner_one,K.unit_one]

lemma play_mul (h : Ringing u) (g : Ringing w) : K.play T (u*w) = K.play T u * K.play T w := by
  rw [play,tuner_mul,K.unit_mul (h.unit T K.test) (g.unit T K.test)]
  rfl

lemma play_comm (h : Ringing u) (g : Ringing w) : Commute (K.play T u) (K.play T w) := by
  show _ * _ = _ * _
  rw [← play_mul T K h g,← play_mul T K g h,show u*w=w*u by standardize; exact mul_comm ..]

lemma play_inv (h : Ringing u) : K.play T u⁻¹ = (K.play T u)⁻¹ := by
  apply (inv_eq_of_mul_eq_one_right _).symm
  rw [← play_mul T K h h.inv,h.cancel,K.play_one]

lemma play_hom (h : Ringing u) : (K.play T u).hom = K.spin (tuner T u) :=
  K.unit_hom (h.unit T K.test)

lemma play_emit (a) : K.play T (emit p a) = K.wind T (uniform a) := by
  unfold play wind
  congr 1; standardize; rfl


variable [PlaceAPI]

lemma play_broadcast {b} (h : Cooled p b) (j) :
    K.play T (broadcast p j b) = (K.retag j).wind T b := by
  rw [play,wind,K.retag_unit j (h.unitLocal T K.test)]
  congr 1; standardize; rfl

lemma play_rock (j k) :
    K.play T (broadcast p j (T.rock k)) = (K.retag j).gun T k :=
  K.play_broadcast T (T.rock_cooled K.test k) j

lemma gun_comm (i k j l) :
    Commute ((K.retag i).gun T k) ((K.retag j).gun T l) := by
  rw [← play_rock,← play_rock]
  exact K.play_comm T (ringing_broadcast (T.rock_cooled K.test k) _)
    (ringing_broadcast (T.rock_cooled K.test l) _)
