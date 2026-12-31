module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel.KFix
public import OAI.NumberTheory.Langlands.UpperRam

/-!
# The kernel argument: persistent constituents

Keep the manuscript strategy (irreducibility on the kernel after finite extension,
projective commutators, adjoint break, self-twist) with two simplifications:
work with a counterexample of least dimension over *all* fields; instead of Lie
algebra centralization use splitting of the adjoint on restriction.

This file: irreducibility on the kernel.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel

open URep URep.Class WeilDegree

/-- One local situation. -/
structure PlaceData where
  W : Type
  [grp : Group W]
  [top : TopologicalSpace W]
  [degree : WeilDegree W]
  [ram : UpperRam W]
  N : Subgroup W
  [normal : N.Normal]
  inertia : N ≤ WeilDegree.inertia W

attribute [instance] PlaceData.grp PlaceData.top PlaceData.degree PlaceData.ram PlaceData.normal

variable {I : Type*} (p : I → PlaceData)

/-- Two field-extension operations; no coherence required. -/
structure Shrink : Prop where
  near (i) (s : Set (p i).W) : IsOpen s → ((p i).N : Set _) ⊆ s →
    ∃ j, ∃ f : (p j).W →ₜ* (p i).W, (p j).N.map f = (p i).N ∧
      ∀ g ∈ inertia _, f g ∈ s
  residue (i) (n : ℕ) : 0 < n →
    ∃ j, ∃ f : (p j).W →ₜ* (p i).W, (p j).N.map f = (p i).N ∧
      ∀ g, (n : ℤ) ∣ deg (f g)

variable {i : I}

/-- Irreducible, including on restriction to any other place by any kernel-surjective
homomorphism. This intentionally over-tests (not just field extensions). -/
structure Persistent (x : Class (p i).W) : Prop where
  simple : x.Simple
  restrict {j} (f : (p j).W →ₜ* (p i).W) : (p j).N.map f = (p i).N → (x.comp f).Simple

variable {p} {x : Class (p i).W}

lemma Persistent.comp (hx : Persistent p x) {j} (f : (p j).W →ₜ* (p i).W)
    (hf : (p j).N.map f = (p i).N) : Persistent p (x.comp f) := by
  refine ⟨hx.restrict f hf, fun g hg => ?_⟩
  rw [comp_comp]; apply hx.restrict
  rw [← hg, Subgroup.map_map] at hf
  exact hf

/-- Persistent irreducibility on restriction implies inertia irreducibility.
Indeed any extra constituent of the adjoint contributing invariants is an
unramified line, hence self-twist of finite order; further restriction then
contradicts persistence. -/
lemma Persistent.simple_inertia (hx : Persistent p x) (S : Shrink p) :
    (x.comp (inc (inertia _))).Simple := by
  obtain ⟨t, ht⟩ := one_ad hx.simple
  apply simple_of_end
  rw [← ad_one, ← ad_comp, ht, comp_add, comp_one, homDim_add_right, end_simple simple_one]
  suffices ¬ Part 1 (t.comp (inc (inertia _))) by
    rw [part_iff simple_one] at this
    omega
  intro hp
  obtain ⟨y,hy,hy1,hy2⟩ := find_comp _ simple_one hp
  have hk := kills_of_one _ hy hy2
  have yd := dim_of_unram hy hk
  have hq : Part y (ad x) := ht.symm ▸ hy1.trans (Part.right 1 _)
  obtain ⟨n,hn,he⟩ := torsion hx.simple yd hq
  obtain ⟨j,f,hf,degf⟩ := S.residue i n hn
  have een := congrArg (fun z : Class (p i).W => z.char (frob _)) he
  simp only [char_pow, char_one, Pi.pow_apply, Pi.one_apply] at een
  have triv : y.comp f = 1 := by
    apply char_injective; funext g
    obtain ⟨m,hm⟩ := degf g
    rw [char_comp, unram_eq yd hk, hm, zpow_mul, zpow_natCast, een, one_zpow, char_one,
      Pi.one_apply]
  have e := end_simple (hx.restrict f hf)
  rw [← ad_one, ← ad_comp, ht, comp_add, comp_one, homDim_add_right,
    end_simple simple_one] at e
  have h := hy1.comp f
  rw [triv, part_iff simple_one] at h
  omega

/-- Finally shrink inertia close to N. -/
lemma Persistent.simple_kernel (hx : Persistent p x) (S : Shrink p) :
    (x.comp (inc (p i).N)).Simple := by
  obtain ⟨t, ht⟩ := one_ad hx.simple
  apply simple_of_end
  rw [← ad_one, ← ad_comp, ht, comp_add, comp_one, homDim_add_right, end_simple simple_one]
  suffices ¬ Part 1 (t.comp (inc (p i).N)) by
    rw [part_iff simple_one] at this
    omega
  intro hp
  obtain ⟨y,hy,hy1,hy2⟩ := find_comp _ simple_one hp
  have hk := kills_of_one _ hy hy2
  obtain ⟨j,f,hf,small⟩ := S.near i {g | ‖y.dim - y.char g‖ < 1/2}
    (isOpen_lt (continuous_const.sub y.continuous_char).norm continuous_const)
    (fun g hg => by simp [hk _ hg])
  have kh : Kills (y.comp f) (inertia _) := by
    apply kills_small
    intro g hg
    rw [dim_comp, char_comp]
    exact le_of_lt (small g hg)
  have qp : Part 1 ((y.comp f).comp (inc (inertia _))) := by
    rw [part_iff simple_one, mult_one, (kills_iff_fixedDim ..).mp kh, dim_comp]
    exact dim_pos_of_simple hy
  have h := qp.trans ((hy1.comp f).comp _)
  have e := end_simple ((hx.comp f hf).simple_inertia S)
  rw [← ad_one, ← ad_comp, ← ad_comp, ht, comp_add, comp_add, comp_one, comp_one,
    homDim_add_right, end_simple simple_one] at e
  rw [part_iff simple_one] at h
  omega

/-- From any class detected on its kernel somewhere, optimize first dimension
(small), then length of the adjoint (large). -/
lemma optimize (hk : ¬ Kills x (p i).N) :
    ∃ j, ∃ y : Class (p j).W, ¬ Kills y (p j).N ∧ Persistent p y ∧
      ∀ z : Class (p j).W, z.Simple → Part z (ad y) → Persistent p z := by
  classical
  have hex : ∃ d, ∃ j, ∃ y : Class (p j).W, ¬ Kills y (p j).N ∧ y.dim = d :=
    ⟨_,i,x,hk,rfl⟩
  let d := Nat.find hex
  let P (j) (y : Class (p j).W) := ¬ Kills y (p j).N ∧ y.dim = d
  have hx (j) (y) (hy : P j y) : y.Simple := by
    obtain ⟨ny, dy⟩ := hy
    contrapose! ny
    apply kills_of_parts
    intro z hz hp
    by_contra nk
    have h : d ≤ z.dim := Nat.find_min' hex ⟨j,z,nk,rfl⟩
    exact ny ((hp.eq (dy.le.trans h)) ▸ hz)
  let s := {n | ∃ j, ∃ y, P j y ∧ (ad y).terms.card = n}
  have bs : BddAbove s := by
    use d*d
    rintro n ⟨j,y,⟨_,h⟩,rfl⟩
    exact (terms_dim _).trans (by simp [ad,h])
  have ns : s.Nonempty := by
    obtain ⟨j,y,h⟩ := Nat.find_spec hex
    exact ⟨_,j,y,h,rfl⟩
  obtain ⟨j,y,hy,mx⟩ := Nat.sSup_mem ns bs
  have hP {l} (f : (p l).W →ₜ* (p j).W) (hf : (p l).N.map f = (p j).N) : P l (y.comp f) :=
    ⟨by rw [kills_comp, hf]; exact hy.1, (dim_comp ..).trans hy.2⟩
  refine ⟨j,y,hy.1,⟨hx j y hy, fun f hf => hx _ _ (hP f hf)⟩, ?_⟩
  intro z hz hp
  refine ⟨hz, fun {l} f hf => persists f ?_ hz hp⟩
  rw [ad_comp, mx]
  exact le_csSup bs ⟨l,y.comp f,hP f hf,rfl⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel
