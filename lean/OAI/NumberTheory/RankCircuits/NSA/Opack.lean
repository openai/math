/- Changed for OAI.NumberTheory.EllipticRank: bounded-history NSA model. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Legal

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v
open ShelfModel
variable {j : Stage}

def opack {A : Obj.{u}} {B : Obj.{v}} (f : A → B) : A ⟶ᵢ B := ipack f

theorem opack_apply {A : Obj} {B : Obj} [Testable A]
    {f : A → B} (h : Legal f) (a : A) : opack f a = f a :=
  ipack_apply h a

@[legal] theorem plot_opack {I : Probe} {A : I → Obj} {B : I → Obj} [∀ i, Testable (A i)]
    {f : ∀ i, A i → B i} (hA : Plot A) (hB : Plot B) (hf : Plot f) :
    Plot (fun i => opack (f i)) := plot_ipack hA hB hf

private theorem ieval_rep {A : Obj.{u}} {B : Obj.{v}}
    {a : Sample → Type u} {b : Sample → Type v} {f : A ⟶ᵢ B} {g : ∀ i, a i → b i}
    {x : A} {y : ∀ i, a i} (ha : Rep j A a) (hb : Rep j B b)
    (hf : Rep j f g) (hx : Rep j x y) :
    Rep j (f x) (fun i => g i (y i)) := by transfer_rep


private theorem opack_impl (A : Obj.{u}) (B : Obj.{v}) (f : A → B)
    (a : Sample → Type u) (b : Sample → Type v) (g : ∀ i, a i → b i)
    (ha : Rep j A a) (hb : Rep j B b)
    (hf : ∀ (x : A) (r : Reidx j) (y : ∀ i, a (r i)), Rep r.stage x y →
      Rep r.stage (f x) (fun i => g (r i) (y i))) :
    IsInternal f ∧ Rep j (opack f) g := by
  have h : Rep j (A ⟶ᵢ B) (fun i => a i → b i) := by transfer_rep
  obtain ⟨e, he⟩ := h.exists_represented g
  have eq : f = e := by
    funext x
    obtain ⟨r,y,hx⟩ := ha.exists_rep x
    exact (hf x r y hx).unique (ieval_rep (ha.reidx r) (hb.reidx r) (he.reidx r) hx)
  have eq' : opack f = e := arr_ext fun x =>
    (ipack_apply_of_internal ⟨_,eq⟩ _).trans (congrFun eq x)
  exact ⟨⟨_,eq⟩,eq'.symm ▸ he⟩

theorem opack_rep (A : Obj.{u}) (B : Obj.{v}) (f : A → B)
    (a : Sample → Type u) (b : Sample → Type v) (g : ∀ i, a i → b i)
    (ha : Rep j A a) (hb : Rep j B b)
    (hf : ∀ (x : A) (r : Reidx j) (y : ∀ i, a (r i)), Rep r.stage x y →
      Rep r.stage (f x) (fun i => g (r i) (y i))) :
    Rep j (opack f) g := (opack_impl A B f a b g ha hb hf).2

/-- As `opack`; for functions only internalizable on a part, ensure agreement there. -/
def opackOn {A : Obj.{u}} {B : Obj.{v}} (p : IPred A) (f : A → B) : A ⟶ᵢ B := by
  classical
  exact if IsInternal f then opack f
    else if h : ∃ g : A ⟶ᵢ B, ∀ i ∈ p, g i = f i then h.choose
    else opack f

theorem opackOn_spec {A : Obj} {B : Obj} {p : IPred A} {f : A → B}
    (h : ∃ g : A ⟶ᵢ B, ∀ i ∈ p, g i = f i) (i : A) (hi : i ∈ p) :
    opackOn p f i = f i := by
  unfold opackOn
  split
  · exact ipack_apply_of_internal ‹_› i
  exact h.choose_spec i hi

theorem opackOn_rep (A : Obj.{u}) (B : Obj.{v}) (f : A → B)
    (a : Sample → Type u) (b : Sample → Type v) (g : ∀ i, a i → b i)
    (ha : Rep j A a) (hb : Rep j B b)
    (hf : ∀ (x : A) (r : Reidx j) (y : ∀ i, a (r i)), Rep r.stage x y →
      Rep r.stage (f x) (fun i => g (r i) (y i)))
    (p : IPred A) : Rep j (opackOn p f) g := by
  obtain ⟨h,r⟩ := opack_impl A B f a b g ha hb hf
  rwa [opackOn,ite_eq_left h]

theorem opack_arr {A : Obj} {B : Obj} (f : A ⟶ᵢ B) :
    opack (fun i => f i) = f := by standardize; rfl

end OAI.NumberTheory.RankCircuits.NSA
