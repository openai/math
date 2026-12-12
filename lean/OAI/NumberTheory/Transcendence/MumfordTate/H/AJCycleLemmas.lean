module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJCycleTarget
import OAI.NumberTheory.Transcendence.Geo.An.AffSpace
import OAI.NumberTheory.Transcendence.Geo.An.SFT
import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine

/-!
# Integral classes

* `cycle_classLaw`: integral Betti cycle class is well-defined on Chow.
* `BettiLift` existence for homologous-to-zero cycles.
* Pullback API for supports.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Function

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

open Cell

variable {k : Type} [Field k] {X Y T : SchFT k} {a : ℕ} {s : k →+* ℂ}
  {Z Z' : Closeds X.X} {W : Closeds Y.X} {c d : X.Cycles a}
  {x y : nullCycles X a}

lemma Support.mono (h : Support c Z) (e : Z ≤ Z') (g : X.CodimGE a Z') :
    Support c Z' :=
  ⟨h.le.trans e, g⟩

lemma Support.sub (h : Support c Z) (h' : Support d Z) :
    Support (c-d) Z := by
  rw [sub_eq_add_neg]
  exact ⟨(c.support_add _).trans (sup_le h.le (by simpa using h'.le)), h.ge⟩

lemma Support.common (h : Support c Z) (h' : Support d Z') :
    ∃ U, Support c U ∧ Support d U ∧ Z ≤ U ∧ Z' ≤ U :=
  have g := h.ge.sup h'.ge
  ⟨_, h.mono le_sup_left g, h'.mono le_sup_right g, le_sup_left, le_sup_right⟩

lemma Represents.sub (h : Represents x c Z) (h' : Represents y d Z) :
    Represents (x-y) (c-d) Z :=
  ⟨by rw [map_sub, h.chow, h'.chow]; rfl, h.supp.sub h'.supp⟩

abbrev mapOpen (f : X ⟶ Y) (h : f.preclosed W ≤ Z) :=
  singleMap (f.mapCompl h)

lemma open_square (f : X ⟶ Y) (h : f.preclosed W ≤ Z) :
    mapOpen f h ≫ inclOpen Y W = inclOpen X Z ≫ singleMap f := by
  simp only [mapOpen, inclOpen, ← singleMap_comp, f.mapCompl_imm]

set_option backward.isDefEq.respectTransparency false in
lemma open_enlarge (e : Z ≤ Z') :
    mapOpen (𝟙 X) e ≫ inclOpen X Z = inclOpen X Z' := by
  rw [open_square, singleMap_id, Category.comp_id]

def mapSupp (f : X ⟶ Y) (h : f.preclosed W ≤ Z) : supp X Z ⟶ supp Y W :=
  pairMap _ _ _ _ (f.mapCompl_imm h)

lemma drop_mapSupp (f : X ⟶ Y) (h : f.preclosed W ≤ Z) :
    dropSupp X Z ≫ mapSupp f h = singleMap f ≫ dropSupp Y W :=
  inCone_coneMap _ _ _ _ (open_square f h)

section Betti
variable (s) (R : Type) [Ring R] (i : ℤ) {A B D : Cell (SchFT k)}

lemma pullB_comp (a : A ⟶ B) (b : B ⟶ D) (u) :
    pullB (Sp.pt s) R i a (pullB (Sp.pt s) R i b u) =
      pullB (Sp.pt s) R i (a ≫ b) u :=
  (pullS_comp_apply ..).symm

lemma pullB_id (u) : pullB (Sp.pt s) R i (𝟙 A) u = u :=
  DFunLike.congr_fun (pullS_id (SFT.anFunctor (Sp.pt s)) R i) u

lemma pullB_mapOpen (f : X ⟶ Y) (h : f.preclosed W ≤ Z) (u) :
    pullB (Sp.pt s) R i (mapOpen f h) (pullB (Sp.pt s) R i (inclOpen Y W) u) =
      pullB (Sp.pt s) R i (inclOpen X Z) (pullB (Sp.pt s) R i (singleMap f) u) := by
  rw [pullB_comp, pullB_comp, open_square]

lemma pullB_drop (f : X ⟶ Y) (h : f.preclosed W ≤ Z) (w) :
    pullB (Sp.pt s) R i (dropSupp X Z) (pullB (Sp.pt s) R i (mapSupp f h) w) =
      pullB (Sp.pt s) R i (singleMap f) (pullB (Sp.pt s) R i (dropSupp Y W) w) := by
  rw [pullB_comp, pullB_comp, drop_mapSupp]

lemma pullB_mapSupp (f : X ⟶ Y) (h : f.preclosed W ≤ Z) (w) :
    pairB (Sp.pt s) R i _ (pullB (Sp.pt s) R i (mapSupp f h) w) =
      f.pullSupp h (pairB (Sp.pt s) R i _ w) :=
  pairB_pullB _ _ _ _ _ _ _ (f.mapCompl_imm h) w

set_option backward.isDefEq.respectTransparency false in
lemma pullB_mapSupp_comp (f : X ⟶ Y) (h : f.preclosed W ≤ Z)
    (g : Y ⟶ T) {U} (k' : g.preclosed U ≤ W) (w) :
    pullB (Sp.pt s) R i (mapSupp f h) (pullB (Sp.pt s) R i (mapSupp g k') w) =
      pullB (Sp.pt s) R i (mapSupp (f ≫ g) ((f.preclosed_mono k').trans h)) w := by
  apply (pairB (Sp.pt s) R i _).injective
  rw [pullB_mapSupp, pullB_mapSupp, pullB_mapSupp, SFT.Hom.pullSupp_pullSupp]

set_option backward.isDefEq.respectTransparency false in
lemma pullB_mapSupp_id (w) :
    pullB (Sp.pt s) R i (mapSupp (𝟙 X) (le_refl Z)) w = w := by
  apply (pairB (Sp.pt s) R i _).injective
  rw [pullB_mapSupp, SFT.pullSupp_id]

end Betti

/-- Betti residue. -/
abbrev residue (s : k →+* ℂ) (a : ℕ) (Z : Closeds X.X) :=
  δB (Sp.pt s) ℤ (inclOpen X Z) (next_degree a)

lemma residue_map (s : k →+* ℂ) (a : ℕ) (f : X ⟶ Y) (h : f.preclosed W ≤ Z) (u) :
    residue s a Z (pullB (Sp.pt s) ℤ (degree a) (mapOpen f h) u) =
      pullB (Sp.pt s) ℤ (2*a) (mapSupp f h) (residue s a W u) :=
  δS_pullS _ _ _ _ _ _ (open_square f h) _ u

lemma exact_residue :
    Exact (pullB (Sp.pt s) ℤ (degree a) (inclOpen X Z)) (residue s a Z) :=
  exact_pullS_δS _ _ _ (next_degree a)

lemma exact_drop :
    Exact (residue s a Z) (pullB (Sp.pt s) ℤ (2*a) (dropSupp X Z)) :=
  exact_δS_pullS _ _ _ (next_degree a)

lemma pullB_inj [ProbeDetect] [Smooth X.π] (g : X.CodimGE a Z)
    (s : k →+* ℂ) (R : Type) [CommRing R] :
    Injective (pullB (Sp.pt s) R (degree a) (inclOpen X Z)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨w,rfl⟩ := (exact_pullS_pullS (SFT.anFunctor (Sp.pt s)) R (inclOpen X Z) _ x).mp hx
  have : w = 0 := (pairB (Sp.pt s) R _ _).injective
    ((ProbeDetect.below g s R (sub_lt_self _ one_pos)).allEq _ _)
  rw [this, map_zero]

section Supported
variable [CycleBettiBase] [Smooth X.π]

lemma supported_sub (g : X.CodimGE a Z) :
    supported s (c-d) Z = supported s c Z - supported s d Z := by
  simp [supported, c.bettiClass_sub d s g]

lemma supported_zero (g : X.CodimGE a Z) :
    supported s (0 : X.Cycles a) Z = 0 := by
  simp [supported, SFT.Cycles.bettiClass_zero s g]

set_option backward.isDefEq.respectTransparency false in
lemma supported_mono (h : Support c Z) (e : Z ≤ Z') (h' : Support c Z') :
    pullB (Sp.pt s) ℤ (2*a) (mapSupp (𝟙 X) e) (supported s c Z) = supported s c Z' := by
  apply (pairB (Sp.pt s) ℤ _ _).injective
  simp [pullB_mapSupp, supported]
  exact CycleBettiBase.enlarge c s h'.ge e h.le

lemma BettiLift.sub (g : X.CodimGE a Z) {u v}
    (h : BettiLift s c Z u) (h' : BettiLift s d Z v) : BettiLift s (c-d) Z (u-v) := by
  rw [BettiLift, map_sub, supported_sub g]
  exact congrArg₂ (· - ·) h h'

set_option backward.isDefEq.respectTransparency false in
lemma BettiLift.mono (h : Support c Z) (e : Z ≤ Z') (h' : Support c Z')
    {u} (hu : BettiLift s c Z u) :
    BettiLift s c Z' (pullB (Sp.pt s) ℤ (degree a) (mapOpen (𝟙 X) e) u) := by
  change residue s a Z u = _ at hu
  change residue s a Z' _ = _
  rw [residue_map, hu, supported_mono h e h']

end Supported

section Cylinder
variable (X) (s) (i : ℤ)

abbrev proj : X.cylinder ⟶ X := SFT.fst _ _

lemma smooth_cylinder [Smooth X.π] : Smooth X.cylinder.π := by
  let Y := SFT.affSpace Unit (Sp k)
  have hy : Smooth Y.π := by
    change Smooth (𝔸(Unit; Sp k) ↘ Sp k)
    infer_instance
  have : Smooth (SFT.fst X Y).hom := MorphismProperty.of_isPullback (SFT.prod_pb X Y).flip hy
  rw [← (proj X).over]
  infer_instance

lemma pullB_proj : Bijective (pullB (Sp.pt s) ℤ i (singleMap (proj X))) := by
  let Y := SFT.affSpace Unit (Sp k)
  have : ContractibleSpace (Y.pt (Sp.pt s)) :=
    SFT.contractibleSpace_affSpace _ _
  have h := Betti.pullH_bijective_triv ℤ ((proj X).an (Sp.pt s))
    (X.prodPtHomeo Y (Sp.pt s)) (fun _ => rfl) i
  rw [← (singleB (Sp.pt s) ℤ i X.cylinder).bijective.of_comp_iff']
  refine (congrArg Bijective (funext ?_)).mpr (h.comp (singleB (Sp.pt s) ℤ i X).bijective)
  intro x
  exact singleB_pullB ..

lemma pullB_face_proj (n : ℕ) (x) :
    pullB (Sp.pt s) ℤ i (singleMap (X.face n))
      (pullB (Sp.pt s) ℤ i (singleMap (proj X)) x) = x := by
  rw [pullB_comp, ← singleMap_comp, SFT.face_fst, singleMap_id, pullB_id]

lemma pullB_face_inj (n : ℕ) :
    Injective (pullB (Sp.pt s) ℤ i (singleMap (X.face n))) := by
  intro x y h
  obtain ⟨x,rfl⟩ := (pullB_proj X s i).surjective x
  obtain ⟨y,rfl⟩ := (pullB_proj X s i).surjective y
  rw [pullB_face_proj, pullB_face_proj] at h
  rw [h]

lemma pullB_face_eq (m n : ℕ) (x) :
    pullB (Sp.pt s) ℤ i (singleMap (X.face m)) x =
      pullB (Sp.pt s) ℤ i (singleMap (X.face n)) x := by
  obtain ⟨x,rfl⟩ := (pullB_proj X s i).surjective x
  rw [pullB_face_proj, pullB_face_proj]

end Cylinder

lemma supported_face [CycleBettiKit] [Smooth X.π]
    (p : X.Family a) (n : ℕ) (g : X.CodimGE a Z)
    (h : (X.face n).preclosed p.cycle.support ≤ Z) :
    pullB (Sp.pt s) ℤ (2*a) (mapSupp (X.face n) h) (supported s p.cycle p.cycle.support) =
      supported s (p.eval n) Z := by
  apply (pairB (Sp.pt s) ℤ _ _).injective
  simp [pullB_mapSupp, supported]
  have := smooth_cylinder X
  exact p.pullSupp_bettiClass n s p.cycle.codimGE le_rfl g h

variable (s) in
private def raw (c : X.Cycles a) :=
  pullB (Sp.pt s) ℤ (2*a) (dropSupp X c.support) (supported s c c.support)

variable [Smooth X.π]

set_option backward.isDefEq.respectTransparency false in
private lemma raw_eq [CycleBettiBase] (h : Support c Z) :
    raw s c = pullB (Sp.pt s) ℤ (2*a) (dropSupp X Z) (supported s c Z) := by
  rw [← supported_mono (.canonical c) h.le h, pullB_drop, singleMap_id, pullB_id]
  rfl

private lemma raw_sub [CycleBettiBase] :
    raw s (c-d) = raw s c - raw s d := by
  obtain ⟨Z,hc,hd,-⟩ := (Support.canonical c).common (.canonical d)
  rw [raw_eq (hc.sub hd), supported_sub hc.ge, map_sub, raw_eq hc, raw_eq hd]

variable [CycleBettiKit] [CharZero k]

private lemma raw_eval (p : X.Family a) (n) :
    raw s (p.eval n) =
      pullB (Sp.pt s) ℤ (2*a) (singleMap (X.face n)) (raw s p.cycle) := by
  have h := CycleBettiKit.codim_face p n
  rw [raw_eq ⟨p.support_eval n,h⟩, ← supported_face p n h le_rfl, pullB_drop]
  rfl

variable (X a s) in
lemma cycle_classLaw : ClassLaw X a s (cycleClass X a s) := by
  let f : X.Cycles a →+ (single X).HB (Sp.pt s) ℤ (2*a) :=
    AddMonoidHom.mk' (raw s) fun c d => sub_eq_iff_eq_add.mp (by rw [← raw_sub]; simp)
  have hf : X.rationalEquiv a ≤ f.ker := (AddSubgroup.closure_le _).mpr (by
    rintro _ ⟨p,rfl⟩
    change raw s (p.eval 0 - p.eval 1) = 0
    rw [raw_sub, raw_eval, raw_eval, sub_eq_zero]
    exact pullB_face_eq ..)
  apply Classical.epsilon_spec
  refine ⟨(QuotientAddGroup.lift _ f hf).toIntLinearMap, fun c Z h => ?_⟩
  exact raw_eq h

variable (s) in
lemma Represents.lift (r : Represents x c Z) : ∃ u, BettiLift s c Z u := by
  apply (exact_drop (s := s) (supported s c Z)).mp
  rw [← cycle_classLaw X a s c Z r.supp, r.chow]
  exact Submodule.mem_iInf _ |>.mp x.prop s

/-! ### Family lifting

On the cylinder, correct a supported cycle class by subtracting its pullback
along the retraction at 1 (and enlarging support accordingly).
Then lift it compatibly with the splitting, i.e. restricting to zero at 1.
-/

variable (s)
local notation "pb" => pullB (Sp.pt s) ℤ

omit [Smooth X.π] [CycleBettiKit] [CharZero k] in
private lemma cylinder_lift {R : Closeds X.cylinder.X}
    (h : (X.face 1).preclosed R ≤ Z)
    (w : (supp X.cylinder R).HB (Sp.pt s) ℤ (2*a))
    (hw : pb (2*a) (mapSupp (X.face 1) h) w = 0) :
    ∃ u, residue s a R u = w ∧ pb (degree a) (mapOpen (X.face 1) h) u = 0 := by
  have e : pb (2*a) (dropSupp X.cylinder R) w = 0 :=
    pullB_face_inj X s _ 1 (by rw [map_zero, ← pullB_drop s ℤ _ _ h, hw, map_zero])
  obtain ⟨u,hu⟩ := (exact_drop w).mp e
  have e' : residue s a Z (pb (degree a) (mapOpen (X.face 1) h) u) = 0 := by
    rw [residue_map, hu, hw]
  obtain ⟨x,hx⟩ := (exact_residue _).mp e'
  refine ⟨u - pb _ (inclOpen _ R) (pb _ (singleMap (proj X)) x), ?_, ?_⟩
  · rw [map_sub, hu, (exact_residue _).mpr ⟨_,rfl⟩, sub_zero]
  · rw [map_sub, pullB_mapOpen, pullB_face_proj, hx, sub_self]

lemma family_lift (p : X.Family a) :
    ∃ (Z : Closeds X.X) (R : Closeds X.cylinder.X)
      (hl : (X.face 0).preclosed R ≤ Z) (hr : (X.face 1).preclosed R ≤ Z)
      (u : (single (X.cylinder.complSub R)).HB (Sp.pt s) ℤ (degree a)),
      Support (p.eval 0 - p.eval 1) Z ∧
      BettiLift s (p.eval 0 - p.eval 1) Z (pb _ (mapOpen (X.face 0) hl) u) ∧
      pb _ (mapOpen (X.face 1) hr) u = 0 ∧
      ∃ f g,
        residue s a R u =
          pb _ f (supported s p.cycle p.cycle.support) -
          pb _ g (supported s p.cycle p.cycle.support) := by
  let D := p.cycle.support
  let Z := (X.face 0).preclosed D ⊔ (X.face 1).preclosed D
  have gz : X.CodimGE a Z := (CycleBettiKit.codim_face p 0).sup (CycleBettiKit.codim_face p 1)
  have sl : Support (p.eval 0) Z := ⟨(p.support_eval 0).trans le_sup_left,gz⟩
  have sr : Support (p.eval 1) Z := ⟨(p.support_eval 1).trans le_sup_right,gz⟩
  let r := proj X ≫ X.face 1
  have e (n) : X.face n ≫ r = X.face 1 := by simp [r, proj]
  let R := D ⊔ r.preclosed D
  have face (n) (h : (X.face n).preclosed D ≤ Z) : (X.face n).preclosed R ≤ Z := by
    rw [SFT.Hom.preclosed_sup, ← SFT.preclosed_comp, e]
    exact sup_le h le_sup_right
  have hl := face 0 le_sup_left
  have hr := face 1 le_sup_right
  let w : (supp X.cylinder R).HB (Sp.pt s) ℤ (2*a) :=
    pb _ (mapSupp (Z := R) (W := D) (𝟙 _) (le_sup_left : D ≤ R)) (supported s p.cycle D) -
    pb _ (mapSupp (Z := R) (W := D) r le_sup_right) (supported s p.cycle D)
  have endpt (n : ℕ) (h : (X.face n).preclosed R ≤ Z)
      (g : X.cylinder ⟶ X.cylinder) (hg : g.preclosed D ≤ R)
      (m : ℕ) (eg : X.face n ≫ g = X.face m) :
      pb _ (mapSupp (X.face n) h)
        (pb _ (mapSupp g hg) (supported s p.cycle D)) = supported s (p.eval m) Z := by
    rw [pullB_mapSupp_comp]
    have e' (f : X ⟶ X.cylinder) (ef : f = X.face m) (hf : f.preclosed D ≤ Z) :
        pb _ (mapSupp f hf) (supported s p.cycle D) = supported s (p.eval m) Z := by
      subst f
      exact supported_face p m gz hf
    exact e' _ eg _
  have hw (n) (h : (X.face n).preclosed R ≤ Z) :
      pb _ (mapSupp (X.face n) h) w = supported s (p.eval n) Z - supported s (p.eval 1) Z := by
    unfold w
    rw [map_sub]
    exact congrArg₂ (· - ·) (endpt n h (𝟙 _) (le_sup_left : D ≤ R) n (Category.comp_id _))
      (endpt n h r le_sup_right 1 (e n))
  obtain ⟨u,hu,hru⟩ := cylinder_lift s hr w (by rw [hw, sub_self])
  refine ⟨Z,R,hl,hr,u,sl.sub sr, ?_, hru, _, _, hu⟩
  change residue s a Z _ = _
  rw [residue_map, hu, hw, supported_sub gz]

end OAI.NumberTheory.Transcendence.MumfordTate.H.AJ
