/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Table
public import OAI.NumberTheory.RankCircuits.Freeze.Wind

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth Square
open Igneous Igneous.Freeze
open HX Classical
set_option synthInstance.maxSize 4096

lemma right_epi {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y Z : C.Obj}
    {f : X ⟶ₕ Y} {g h : Y ⟶ₕ Z}
    (s : f.Surjective) (e : g.comp f = h.comp f) : g = h := by
  ext y
  obtain ⟨x,rfl⟩ := s y
  rw [← Hom.comp_apply,e,Hom.comp_apply]


structure Deck (z : Archive) (p : HPrime) (X : z.main.H.Obj) where
  spin : z.main.localMat p → X.End
  legal : Legal spin
  test : TestPrime z.E p
  spin_one : spin 1 = 1
  spin_add {A B} : z.main.OkLocal A → z.main.OkLocal B →
    spin (A+B) = spin A + spin B
  spin_mul {A B} : z.main.OkLocal A → z.main.OkLocal B →
    spin (A*B) = spin A * spin B

namespace Deck
variable {z : Archive} {p : HPrime} {X : z.main.H.Obj}

instance : Law (Deck z p X) ((internalSpace Dyn.{0}).hom z.main.H.zoneSpace) :=
  Law.pull spin

instance : AllLegal (Deck z p X) := ⟨fun d => d.legal⟩

@[legal] theorem legal_spin : Legal (@Deck.spin z) := by
  legal_intro I p hp X hX d hd
  exact hd

@[legal] theorem legal_mk : Legal (@Deck.mk z) := by
  legal_intro I p hp X hX d hd a ha b hb c hc e he f hf
  exact hd

variable (K : Deck z p X)
variable {A B : z.main.localMat p}

lemma spin_zero : K.spin 0 = 0 := by
  have h := K.spin_add .zero .zero
  rw [show (0 : z.main.localMat p) + 0 = 0 by standardize; simp] at h
  simpa using h.symm

lemma spin_neg (ha : z.main.OkLocal A) : K.spin (-A) = -K.spin A := by
  rw [eq_neg_iff_add_eq_zero,← K.spin_add ha.neg ha,
    show -A+A=0 by standardize; simp,K.spin_zero]

lemma spin_sub (ha : z.main.OkLocal A) (hb : z.main.OkLocal B) :
    K.spin (A-B) = K.spin A - K.spin B := by
  rw [show A-B=A+(-B) by standardize; rw [sub_eq_add_neg],
    K.spin_add ha hb.neg,K.spin_neg hb,sub_eq_add_neg]

lemma spin_bijective (h : z.main.UnitLocal A) : (K.spin A).Bijective := by
  obtain ⟨ha,B,hb,e⟩ := h
  refine Hom.Surjective.bijective ?_ le_rfl
  intro u y
  exact ⟨K.spin B y,by rw [← Hom.mul_apply, ← K.spin_mul ha hb,e,K.spin_one,Hom.one_apply]⟩


def unit (A : z.main.localMat p) : X.Aut :=
  if h : z.main.UnitLocal A then ⟨K.spin A,K.spin_bijective h⟩ else 1

@[legal] theorem legal_unit : Legal (@unit z) := by unfold unit; legal

open HX.Obj.Iso

lemma unit_hom (h : z.main.UnitLocal A) : (K.unit A).hom = K.spin A := by
  rw [unit,dite_eq_left h]

lemma unit_one : K.unit 1 = 1 := hom_injective (by rw [K.unit_hom .one,K.spin_one,hom_one])

lemma unit_mul (ha : z.main.UnitLocal A) (hb : z.main.UnitLocal B) :
    K.unit (A*B) = K.unit A * K.unit B :=
  hom_injective (by rw [K.unit_hom (ha.mul hb),hom_mul,K.unit_hom ha,K.unit_hom hb,
    K.spin_mul ha.1 hb.1])

/-- Scalar `p^e`. -/
def depth (e : ℕˢ) : X.End := K.spin (z.main.vertical p (z.main.powMat p e))

@[legal] theorem legal_depth : Legal (@depth z) := by unfold depth; legal

lemma depth_zero : K.depth 0 = 1 := by
  unfold depth
  push_cast; rw [z.main.powMat_zero,z.main.vertical_one,K.spin_one]

lemma depth_add (e e' : ℕˢ) : K.depth (e+e') = K.depth e * K.depth e' := by
  unfold depth
  push_cast; rw [z.main.powMat_add,z.main.vertical_mul,K.spin_mul (.depth _) (.depth _)]

lemma depth_comm (e : ℕˢ) (ha : z.main.OkLocal A) :
    Commute (K.depth e) (K.spin A) := by
  show _ * _ = _ * _
  rw [depth,← K.spin_mul (.depth _) ha,← K.spin_mul ha (.depth _),z.main.powComm]


section
variable [PlaceAPI]
variable {p : HPrime} {X : z.main.H.Obj}

variable (K : Deck z p X)
/-- Pull back so the same object looks like one `j` tags lower in frequency. -/
def retag (j : ℤˢ) : Deck z p X where
  spin A := K.spin (z.main.retag j A)
  legal := by legal
  test := K.test
  spin_one := by rw [z.main.retag_one,K.spin_one]
  spin_add ha hb := by rw [z.main.retag_add,K.spin_add (ha.retag _) (hb.retag _)]
  spin_mul ha hb := by rw [z.main.retag_mul,K.spin_mul (ha.retag _) (hb.retag _)]

@[legal] theorem legal_retag : Legal (@retag z _) := by unfold retag; legal

lemma retag_spin (j) (A : z.main.localMat p) :
    (K.retag j).spin A = K.spin (z.main.retag j A) := rfl

lemma retag_zero : K.retag 0 = K := by
  cases K
  simp [retag,z.main.retag_zero_tag]

lemma retag_add (i j) : K.retag (i+j) = (K.retag i).retag j := by
  simp [retag,z.main.retag_add_tag]

lemma retag_unit (j) {A : z.main.localMat p} (ha : z.main.UnitLocal A) :
    (K.retag j).unit A = K.unit (z.main.retag j A) :=
  hom_injective (by rw [(K.retag j).unit_hom ha,K.unit_hom (ha.retag _),retag_spin])

lemma retag_vert (j M) :
    (K.retag j).spin (z.main.vertical p M) = K.spin (z.main.vertical p M) := by
  rw [retag_spin,z.main.retag_vertical]

lemma retag_depth (j e) : (K.retag j).depth e = K.depth e := K.retag_vert ..

end


variable {Y Z : z.main.H.Obj}

/-- Equivariant between decks. -/
def Link (L : Deck z p Y) (f : X ⟶ₕ Y) : Prop :=
  ∀ ⦃A⦄, z.main.OkLocal A → f.comp (K.spin A) = (L.spin A).comp f

lemma link_id : K.Link K (Hom.id X) := by
  intro A _
  simp

lemma link_depth (e : ℕˢ) : K.Link K (K.depth e) :=
  fun _ h => K.depth_comm _ h

namespace Link
variable {K : Deck z p X} {L : Deck z p Y} {M : Deck z p Z}
variable {f : X ⟶ₕ Y} {g : Y ⟶ₕ Z}

lemma unit (h : K.Link L f) (ha : z.main.UnitLocal A) :
    f.comp (K.unit A).hom = (L.unit A).hom.comp f := by
  rw [K.unit_hom ha,L.unit_hom ha]; exact h ha.1

lemma depth (h : K.Link L f) (e : ℕˢ) :
    f.comp (K.depth e) = (L.depth e).comp f := h (.depth e)

lemma retag [PlaceAPI] (h : K.Link L f) (j) :
    (K.retag j).Link (L.retag j) f := fun _ ha => h (ha.retag j)

lemma comp (hg : L.Link M g) (hf : K.Link L f) : K.Link M (g.comp f) := by
  intro A ha
  rw [Hom.comp_assoc,hf ha,← Hom.comp_assoc,hg ha,Hom.comp_assoc]

lemma cancel (hf : K.Link L f) (hs : f.Surjective) (h : K.Link M (g.comp f)) :
    L.Link M g := by
  intro A ha
  refine right_epi hs ?_
  rw [Hom.comp_assoc,← hf ha,← Hom.comp_assoc,h ha,Hom.comp_assoc]

end Link


/-- Stable under all integral matrices. -/
def Closed (U : X.Sub) : Prop :=
  ∀ ⦃A⦄, z.main.OkLocal A → (K.spin A).image U ≤ U

section

variable {f : X ⟶ₕ Y} (h : f.Surjective) (c : K.Closed f.ker)

def downSpin (K : Deck z p X) {f : X ⟶ₕ Y} (h : f.Surjective) (c : K.Closed f.ker)
    (A : z.main.localMat p) : Y.End :=
  if ha : z.main.OkLocal A then f.epiDesc (f.comp (K.spin A)) h (by
    intro s x hx
    rw [Hom.mem_ker,Hom.comp_apply,← Hom.mem_ker]
    exact c ha (Hom.mem_image.mpr ⟨x,hx,rfl⟩))
  else 0

@[legal] theorem legal_downSpin : Legal (@downSpin z) := by unfold downSpin; legal

lemma downSpin_apply (ha : z.main.OkLocal A) {s} (x : X.El s) :
    K.downSpin h c A (f x) = f (K.spin A x) := by
  rw [downSpin,dite_eq_left ha,Hom.epiDesc_spec,Hom.comp_apply]

def down (K : Deck z p X) {f : X ⟶ₕ Y} (h : f.Surjective) (c : K.Closed f.ker) :
    Deck z p Y where
  spin := K.downSpin h c
  legal := by legal
  test := K.test
  spin_one := by
    ext y
    obtain ⟨x,rfl⟩ := h y
    rw [K.downSpin_apply h c .one,K.spin_one,Hom.one_apply,Hom.one_apply]

  spin_add ha hb := by
    ext y
    obtain ⟨x,rfl⟩ := h y
    rw [K.downSpin_apply h c (ha.add hb),Hom.add_apply,K.downSpin_apply h c ha,
      K.downSpin_apply h c hb,K.spin_add ha hb,Hom.add_apply,Hom.apply_add]
  spin_mul ha hb := by
    ext y
    obtain ⟨x,rfl⟩ := h y
    rw [K.downSpin_apply h c (ha.mul hb),Hom.mul_apply,K.downSpin_apply h c hb,
      K.downSpin_apply h c ha,K.spin_mul ha hb,Hom.mul_apply]

@[legal] theorem legal_down : Legal (@down z) := by unfold down; legal

lemma link_down : K.Link (K.down h c) f := by
  intro A ha
  ext x
  rw [Hom.comp_apply,Hom.comp_apply]; exact (K.downSpin_apply h c ha x).symm

end

def quo (U : X.Sub) (c : K.Closed U) : Deck z p U.quo :=
  K.down U.proj_surjective (U.proj_ker.symm ▸ c)

@[legal] theorem legal_quo : Legal (@quo z) := by unfold quo; legal

lemma link_quo (U : X.Sub) (c : K.Closed U) : K.Link (K.quo U c) U.proj :=
  K.link_down ..


variable {K} {L : Deck z p Y} {f : X ⟶ₕ Y}

private theorem ker_range_of_square {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y : C.Obj}
    {u : X.End} {v : Y.End} {f : X ⟶ₕ Y}
    (e : f.comp u = v.comp f) :
    u.image f.ker ≤ f.ker ∧ v.image f.range ≤ f.range := by
  constructor
  · intro s x hx
    obtain ⟨y,hy,rfl⟩ := Hom.mem_image.mp hx
    rw [Hom.mem_ker,← Hom.comp_apply,e,Hom.comp_apply,Hom.mem_ker.mp hy,Hom.apply_zero]
  · intro s x hx
    obtain ⟨y,hy,rfl⟩ := Hom.mem_image.mp hx
    obtain ⟨z,rfl⟩ := Hom.mem_range.mp hy
    rw [← Hom.comp_apply,← e,Hom.comp_apply]
    exact Hom.mem_range.mpr ⟨_,rfl⟩

lemma Link.closed_ker (h : K.Link L f) : K.Closed f.ker :=
  fun _ ha => (ker_range_of_square (h ha)).1

lemma Link.closed_range (h : K.Link L f) : L.Closed f.range :=
  fun _ ha => (ker_range_of_square (h ha)).2

lemma Closed.sup {U V : X.Sub} (hu : K.Closed U) (hv : K.Closed V) :
    K.Closed (U ⊔ V) := by
  intro A ha
  rw [Hom.image_sup]
  exact sup_le_sup (hu ha) (hv ha)

lemma Closed.inf {U V : X.Sub} (hu : K.Closed U) (hv : K.Closed V) :
    K.Closed (U ⊓ V) :=
  fun _ ha => le_inf ((Hom.image_mono _ inf_le_left).trans (hu ha))
    ((Hom.image_mono _ inf_le_right).trans (hv ha))

end Deck
end OAI.NumberTheory.RankCircuits.Pas
