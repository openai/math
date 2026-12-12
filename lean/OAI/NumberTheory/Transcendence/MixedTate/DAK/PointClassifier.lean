module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Classify

/-!
# A discrete chain lifts from a finite cell

Through a classifier of the image of a Cell over `SingleObj`,
concentrated in degrees up to the chain degree. Use a finite part
of the bar construction, closed under faces.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite Simplicial

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK

open Modular.Segre BMat EBar Parts Classifier Cell YTools

namespace PointClassifier

variable {k : Type} [Field k] (ι : Type) [Fintype ι] [DecidableEq ι]
  (Y : SmFT k)

/-! ## Any finite set of simplices -/

section finite
variable {X : SSet.{0}} {j : ℕ}

/-- Support of one chain. -/
lemma support (x : (SC.chain ℤ X).E (-(j:ℤ))) :
    ∃ t : Finset (X _⦋j⦌), ∀ S : AddSubgroup ((SC.chain ℤ X).E (-(j:ℤ))),
      (∀ s ∈ t, SC.single _ rfl s (1:ℤ) ∈ S) → x ∈ S := by
  classical
  induction x using SC.chain_induction with
  | zero => exact ⟨∅, fun _ _ => zero_mem _⟩
  | add _ _ hx hy =>
    obtain ⟨s,h⟩ := hx
    obtain ⟨t,g⟩ := hy
    exact ⟨s ∪ t, fun S e => add_mem (h S (fun _ a => e _ (Finset.mem_union_left _ a)))
      (g S (fun _ a => e _ (Finset.mem_union_right _ a)))⟩
  | single n h s z =>
    obtain rfl : n = j := by omega
    refine ⟨{s}, fun S e => ?_⟩
    simpa [← map_zsmul] using S.zsmul_mem (e s (by simp)) z

variable (t : Finset (X _⦋j⦌))

abbrev Family (n : ℕ) :=
  {s : X _⦋n⦌ // n ≤ j ∧ ∃ u : t, ∃ a : ⦋n⦌ ⟶ ⦋j⦌, X.map a.op u = s}

lemma finiteFamily : Finite (Σ n, Family t n) := by
  let f : (Σ n : Fin (j+1), t × (⦋(n:ℕ)⦌ ⟶ ⦋j⦌)) → (Σ n, Family t n)
    | ⟨n,u,a⟩ => ⟨n, _, by omega, u,a,rfl⟩
  refine Finite.of_surjective f ?_
  rintro ⟨n,s,h,u,a,rfl⟩
  exact ⟨⟨⟨n, by omega⟩, u,a⟩, rfl⟩

def face {n} (s : Family t (n+1)) (p : Fin (n+2)) : Family t n :=
  ⟨X.δ p s, (Nat.le_succ n).trans s.prop.1, by
    obtain ⟨u,a,e⟩ := s.prop.2
    exact ⟨u, SimplexCategory.δ p ≫ a, by rw [op_comp, X.map_comp, ← e]; rfl⟩⟩

def includeFamily (s : t) : Family t j :=
  ⟨s, le_rfl, s, 𝟙 _, by simp⟩

end finite

open scoped Matrix

local notation "G" => GL ι (Func Y)
local notation "C" => SingleObj G

section piece

variable {ι Y} {j n : ℕ} (t : Finset ((B (GL ι (Func Y))) _⦋j⦌))

@[implicit_reducible] def piece : Piece (ptTotal ι Y) where
  I := Family t
  finite := @Fintype.ofFinite _ (finiteFamily t)
  T _ := SingleObj.star _
  simplex s := lift s.1

abbrev under := (piece t).along _ (ptProject ι Y)

lemma under_image {d : Point} (a : (under t).Orbits d n) :
    (under t).image a = a.1.val := baseword_lift _

lemma piece_image {c : C} (a : (piece t).Orbits c n) :
    baseword ((piece t).image a) = a.1.val := by
  exact (baseword_twist (MonoidHom.id G) (a.2 : G) (lift a.1.val)).trans (baseword_lift _)

lemma piece_vertex {c : C} (a : (piece t).Orbits c n) :
    vertex ((piece t).image a) 0 = (a.2 : G) := by
  change vertex (lift a.1.val) 0 * (a.2 : G) = _
  rw [vertex_lift, one_mul]

lemma under_independent : (under t).Independent := by
  rintro d n ⟨s,f⟩ ⟨s',f'⟩ h
  rw [under_image, under_image] at h
  obtain rfl : s = s' := Subtype.ext h
  rw [Subsingleton.elim f f']

lemma good : (piece t).Good := by
  constructor
  · rintro c n ⟨s,f⟩ ⟨s',f'⟩ h
    have e : s.val = s'.val :=
      ((piece_image t _).symm.trans (congrArg baseword h)).trans (piece_image t _)
    obtain rfl : s = s' := Subtype.ext e
    have u : f = f' :=
      ((piece_vertex t _).symm.trans (congrArg (vertex · 0) h)).trans (piece_vertex t _)
    rw [u]
  · intro n s p
    let r := (E G).δ p (lift s.val)
    use ⟨face t s p, vertex r 0⟩
    apply EBar.ext'
    · refine (piece_image t _).trans ?_
      change (B G).δ p s.val = (B G).δ p (baseword (lift s.val))
      rw [baseword_lift]
    · exact piece_vertex t _

abbrev part := (piece t).cell (good t)

abbrev up := (piece t).realize (good t)

abbrev low := (piece t).realizeAlong (good t) _ (ptProject ι Y)

def bundle : Classifier ((part t).map (BMat.single ι Y)) :=
  send _ (up t)

abbrev over : Cell (SmFT k) := ground ((part t).map (BMat.single ι Y))
abbrev fixed := (part t).map (pt ι Y)

def iso : ((fixed t).map (ptY Y)) ⟶ over t :=
  ((part t).mapCompIso _ _).inv ≫ ((part t).mapCompIso (BMat.single ι Y) (BMat.forget k ι)).hom

lemma here_low (i : (part t).ι) (m : ℤ) :
    here (low t) i m = ((chainMap _ (ptProject ι Y)).app _).f m (here (up t) i m) :=
  here_send (pt ι Y) (up t ≫ chainMap _ (ptProject ι Y)) i m

lemma low_eq :
    low t = res (ptY Y) (yonedaMap (iso t) ≫ down (bundle t)) := by
  refine here_ext fun i m => ?_
  erw [here_low, here_res, iso, yonedaMap_comp, Category.assoc,
    here_throughMapCompIsoInv, here_throughMapCompIso, here_down, bundle, here_send]
  rfl

abbrev star : Pointᵒᵖ := op ⟨()⟩

lemma mem (s : (B G) _⦋j⦌) (hs : s ∈ t) :
    SC.single _ rfl s (1:ℤ) ∈ (((low t).app star).f (-(j:ℤ))).range := by
  let a : (under t).Orbits star.unop j := ⟨includeFamily t ⟨s,hs⟩, 𝟙 _⟩
  have e : (under t).image a = s := under_image t a
  rw [← e]
  exact (piece t).mem_range _ _ _ a rfl

lemma lifts (x : ((fixed t).yoneda.obj star).E (-(j:ℤ)))
    (cyc : ((Chains (ptBase ι Y)).obj star).Cycle (((low t).app star).f _ x)) :
    ∃ y, ((over t).yoneda.obj (op Y)).Cycle y ∧
      ((down (bundle t)).app (op Y)).f (-(j:ℤ)) y = ((low t).app star).f _ x := by
  have hx : ((fixed t).yoneda.obj star).Cycle x := by
    rw [Cx.cycle_iff (show -(j:ℤ)+1 = _ from rfl)]
    apply (piece t).realizeAlong_injective _ _ _ (under_independent t) star
    exact ((Cx.Hom.comm _ _ _).symm.trans (cyc.d_zero rfl)).trans (map_zero _).symm
  use (((yonedaMap (iso t)).app (op Y)).f _ (((fixed t).yonedaAlong (ptY Y)).app star |>.f _ x))
  exact ⟨(hx.map _).map _, congrArg (fun g => (g.app star).f _ x) (low_eq t).symm⟩

end piece

/-- Every discrete bar homology class is already carried by a finite cell
of discrete type, up to the given degree. -/
lemma lift_class (j : ℕ)
    (x : ((Chains (base k ι)).obj (op Y)).H (-(j:ℤ))) :
    ∃ (S : Cell C)
      (f : Classifier (S.map (BMat.single ι Y))),
      (∀ i, 0 ≤ S.deg i ∧ S.deg i ≤ j) ∧
      ∃ y, ((down f).app (op Y)).H _ y = x := by
  obtain ⟨z,hz,rfl⟩ := Cx.cl_surj x
  obtain ⟨t,ht⟩ := support z
  refine ⟨part t, bundle t, fun i => ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr i.2.prop.1⟩, ?_⟩
  obtain ⟨w,hw⟩ := ht _ (mem t)
  obtain ⟨y,hy,E⟩ := lifts t w (hw.symm ▸ hz)
  exact ⟨_, (Cx.Hom.H_cl _ hy).trans (congrArg _ (E.trans hw))⟩

end PointClassifier
end OAI.NumberTheory.Transcendence.MixedTate.DAK
