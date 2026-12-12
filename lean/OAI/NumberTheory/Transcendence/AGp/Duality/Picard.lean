module

public import OAI.NumberTheory.Transcendence.AGp.Duality.Poincare

/-!
# Relative Picard groups
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp.Duality

variable {k : Type} [Field k] {A D : AGp (Sp k)} {X Y Z : SFT (Sp k)}

/-- Picard group. -/
def Pic (X : SFT (Sp k)) := Additive (X.X.Line ⧸ X.X.principalLine.range)

instance : AddCommGroup (Pic X) := by unfold Pic; infer_instance

def cl (X : SFT (Sp k)) (L : X.X.Line) : Pic X :=
  Additive.ofMul (QuotientGroup.mk L)

lemma cl_surjective (X : SFT (Sp k)) : Function.Surjective (cl X) :=
  Additive.ofMul.surjective.comp (QuotientGroup.mk'_surjective _)

@[simp] lemma cl_mul (X : SFT (Sp k)) (L M : X.X.Line) :
    cl X (L * M) = cl X L + cl X M := rfl

@[simp] lemma cl_one (X : SFT (Sp k)) : cl X 1 = 0 := rfl

@[simp] lemma cl_inv (X : SFT (Sp k)) (L : X.X.Line) :
    cl X L⁻¹ = -cl X L := rfl

@[simp] lemma cl_div (X : SFT (Sp k)) (L M : X.X.Line) :
    cl X (L / M) = cl X L - cl X M := rfl

lemma cl_eq (X : SFT (Sp k)) {L M : X.X.Line} :
    cl X L = cl X M ↔ L.Isomorphic M := by
  change (QuotientGroup.mk L : X.X.Line ⧸ X.X.principalLine.range) = QuotientGroup.mk M ↔ _
  rw [QuotientGroup.eq, LineBundle.isomorphic_iff]
  rw [mul_comm, ← div_eq_mul_inv]
  exact exists_congr fun _ => eq_div_iff_mul_eq'

def pull (f : X ⟶ Y) : Pic Y →+ Pic X :=
  (QuotientGroup.map _ _ f.hom.lineMap (by
    rintro _ ⟨u,rfl⟩
    exact ⟨_, (f.hom.lineMap_principalLine u).symm⟩)).toAdditive

lemma pull_cl (f : X ⟶ Y) (L : Y.X.Line) :
    pull f (cl _ L) = cl _ (f.hom.lineMap L) := rfl

@[simp] lemma pull_id (L : Pic X) : pull (𝟙 _) L = L := by
  obtain ⟨L,rfl⟩ := cl_surjective X L
  simp [pull_cl]

@[simp] lemma pull_pull (f : X ⟶ Y) (g : Y ⟶ Z) (L : Pic Z) :
    pull f (pull g L) = pull (f ≫ g) L := by
  obtain ⟨L,rfl⟩ := cl_surjective Z L
  simp [pull_cl]

instance [Unique X.X] : Subsingleton (Pic X) := by
  apply subsingleton_of_forall_eq 0
  intro p
  obtain ⟨L,rfl⟩ := cl_surjective X p
  obtain ⟨u, hu⟩ := L.exists_frame' default
  symm
  rw [← cl_one, cl_eq, LineBundle.isomorphic_iff]
  have : L.Reg (u : X.X.Raw) := fun x => by rwa [Unique.eq_default x]
  exact ⟨u, by rw [mul_one, ← this.eq_principalLine]⟩

/-- Terminal object. -/
abbrev star (k : Type) [Field k] := SFT.base (Sp k)

instance : Subsingleton (Pic (star k)) := by
  let : Unique (star k).X := inferInstanceAs (Unique (Sp k))
  infer_instance

@[simp] lemma pull_base (g : star k ⟶ Y) (L : Pic Y) : pull g L = 0 :=
  Subsingleton.elim ..

@[simp] lemma pull_toBase_comp (g : star k ⟶ Y) (L : Pic Y) :
    pull (X.toBase ≫ g) L = 0 := by
  rw [← pull_pull, pull_base, map_zero]

lemma normalized_iff {L : Fam A Y} :
    Normalized L ↔ pull (axis A Y) (cl _ L) = 0 := by
  rw [Normalized, pull_cl, ← cl_one, cl_eq]

/-- Relative Picard group. -/
def Rel (A : AGp (Sp k)) (Y : SFT (Sp k)) : Type := (pull (axis A Y)).ker

instance : AddCommGroup (Rel A Y) := by unfold Rel; infer_instance

/-- Underlying absolute Picard class. -/
def absCl : Rel A Y →+ Pic (A.alg.prod Y) := (pull (axis A Y)).ker.subtype

lemma absCl_injective : Function.Injective (absCl (A := A) (Y := Y)) :=
  Subtype.val_injective

@[simp] lemma axis_absCl (P : Rel A Y) : pull (axis A Y) (absCl P) = 0 := P.property

def Normalized.rel {L : Fam A Y} (h : Normalized L) : Rel A Y :=
  ⟨cl _ L, normalized_iff.mp h⟩

@[simp] lemma Normalized.absCl_rel {L : Fam A Y} (h : Normalized L) :
    absCl h.rel = cl _ L := rfl

lemma Rel.exists_rep (P : Rel A Y) :
    ∃ (L : Fam A Y) (h : Normalized L), h.rel = P := by
  obtain ⟨L,hL⟩ := cl_surjective _ (absCl P)
  exact ⟨L, by rw [normalized_iff, hL, axis_absCl], absCl_injective hL⟩

/-- Normalize by a twist from Y. -/
def normalize (A : AGp (Sp k)) : Pic (A.alg.prod Y) →+ Rel A Y :=
  (AddMonoidHom.id _ - (pull (SFT.snd ..)).comp (pull (axis A Y))).codRestrict (pull (axis A Y)).ker (by
    intro L
    change pull (axis A Y) (L - pull (SFT.snd ..) (pull (axis A Y) L)) = 0
    simp [axis])

lemma absCl_normalize (P : Pic (A.alg.prod Y)) :
    absCl (normalize A P) = P - pull (SFT.snd ..) (pull (axis A Y) P) := rfl

@[simp] lemma normalize_absCl (P : Rel A Y) : normalize A (absCl P) = P := by
  apply absCl_injective
  simp [absCl_normalize]

lemma axis_nat (f : X ⟶ Y) :
    axis A X ≫ SFT.prodMap (𝟙 _) f = f ≫ axis A Y := by
  apply SFT.prod_ext <;> simp [axis]
  rw [← Category.assoc, show f ≫ Y.toBase = X.toBase from Subsingleton.elim ..]

attribute [reassoc] axis_nat

def res (f : X ⟶ Y) : Rel A Y →+ Rel A X :=
  ((pull (SFT.prodMap (𝟙 _) f)).comp absCl).codRestrict (pull (axis A X)).ker (by
    intro P
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, pull_pull, axis_nat,
      ← pull_pull, axis_absCl, map_zero])

lemma absCl_res (f : X ⟶ Y) (P : Rel A Y) :
    absCl (res f P) = pull (SFT.prodMap (𝟙 _) f) (absCl P) := rfl

lemma cl_atMap (f : X ⟶ Y) (P : Fam A Y) :
    cl _ (atMap P f) = pull (SFT.prodMap (𝟙 A.alg) f) (cl _ P) := rfl

lemma Normalized.atMap {P : Fam A Y} (h : Normalized P) (f : X ⟶ Y) :
    Normalized (atMap P f) :=
  normalized_iff.mpr (axis_absCl (res f h.rel))

@[simp] lemma res_id (P : Rel A Y) : res (𝟙 _) P = P :=
  absCl_injective (by simp [absCl_res])

@[simp] lemma res_res (f : X ⟶ Y) (g : Y ⟶ Z) (P : Rel A Z) :
    res f (res g P) = res (f ≫ g) P :=
  absCl_injective (by simp [absCl_res, ← SFT.prodMap_comp])

lemma res_normalize (f : X ⟶ Y) (P : Pic (A.alg.prod Y)) :
    res f (normalize A P) = normalize A (pull (SFT.prodMap (𝟙 _) f) P) :=
  absCl_injective (by simp [absCl_res, absCl_normalize, axis_nat])

def slice (A : AGp (Sp k)) (y : star k ⟶ Y) : A.alg ⟶ A.alg.prod Y :=
  SFT.pair (𝟙 _) (A.alg.toBase ≫ y)

@[reassoc (attr := simp)] lemma slice_fst (y : star k ⟶ Y) :
    slice A y ≫ SFT.fst .. = 𝟙 _ := SFT.pair_fst ..

@[reassoc (attr := simp)] lemma slice_snd (y : star k ⟶ Y) :
    slice A y ≫ SFT.snd .. = A.alg.toBase ≫ y := SFT.pair_snd ..

@[reassoc] lemma slice_comp (x : star k ⟶ X) (f : X ⟶ Y) :
    slice A x ≫ SFT.prodMap (𝟙 _) f = slice A (x ≫ f) :=
  SFT.prod_ext (by simp) (by simp)

lemma cl_fiber (L : Fam A Y) (y : star k ⟶ Y) :
    cl _ (fiber L y) = pull (slice A y) (cl _ L) := rfl

/-- Restrict to a closed point. -/
def atPoint (y : star k ⟶ Y) : Rel A Y →+ Pic A.alg :=
  (pull (slice A y)).comp absCl

lemma atPoint_def (y : star k ⟶ Y) (P : Rel A Y) :
    atPoint y P = pull (slice A y) (absCl P) := rfl

@[simp] lemma atPoint_res (f : X ⟶ Y) (P : Rel A Y) (x : star k ⟶ X) :
    atPoint x (res f P) = atPoint (x ≫ f) P := by
  simp [atPoint_def, absCl_res, slice_comp]

@[simp] lemma atPoint_normalize (P : Pic (A.alg.prod Y)) (y : star k ⟶ Y) :
    atPoint y (normalize A P) = pull (slice A y) P := by
  rw [atPoint_def, absCl_normalize, map_sub, pull_pull, slice_snd,
    pull_toBase_comp, sub_zero]

lemma atPoint_injective : Function.Injective (atPoint (A := A) (𝟙 (star k))) := by
  intro P Q h
  rw [atPoint_def, atPoint_def] at h
  have : SFT.fst .. ≫ slice A (𝟙 (star k)) = 𝟙 _ :=
    SFT.prod_ext (by simp) (Subsingleton.elim ..)
  apply absCl_injective
  simpa [this] using congrArg (pull (SFT.fst A.alg (star k))) h

lemma res_eq_iff (x : star k ⟶ X) (P : Rel A X) (y : star k ⟶ Y) (Q : Rel A Y) :
    res x P = res y Q ↔ atPoint x P = atPoint y Q := by
  rw [← atPoint_injective.eq_iff]
  simp

lemma res_zero_iff (x : star k ⟶ X) (P : Rel A X) :
    res x P = 0 ↔ atPoint x P = 0 := by
  rw [← atPoint_injective.eq_iff]
  simp

/-- In a connected family with zero. -/
def Triv (A : AGp (Sp k)) (L : Pic A.alg) : Prop :=
  ∃ (T : SFT (Sp k)) (_ : ConnectedSpace T.X) (P : Rel A T) (t u : star k ⟶ T),
    atPoint t P = L ∧ atPoint u P = 0

def InZero (P : Rel A Y) : Prop := ∀ y, Triv A (atPoint y P)

lemma algTrivial_iff {L : A.alg.X.Line} :
    AlgTrivial A L ↔ Triv A (cl _ L) := by
  constructor
  · rintro ⟨T,h,M,t,u,e,e'⟩
    refine ⟨T,h, normalize A (cl _ M), t, u, ?_, ?_⟩
    · rw [atPoint_normalize, ← cl_fiber, cl_eq]
      exact e
    · rw [atPoint_normalize, ← cl_fiber, ← cl_one, cl_eq]
      exact e'
  · rintro ⟨T,h,P,t,u,e,e'⟩
    obtain ⟨M,hM,rfl⟩ := P.exists_rep
    exact ⟨T,h,M,t,u,(cl_eq A.alg).mp e, (cl_eq A.alg).mp e'⟩

lemma family₀_iff {L : Fam A Y} (h : Normalized L) :
    Family₀ L ↔ InZero h.rel := by
  simp [Family₀, h, algTrivial_iff, InZero, cl_fiber, atPoint_def]

lemma InZero.res {P : Rel A Y} (h : InZero P) (f : X ⟶ Y) :
    InZero (res f P) := by intro x; rw [atPoint_res]; exact h _

/-- Membership is invariant under line bundle isomorphism. -/
lemma Family₀.iso {L M : Fam A Y} (h : Family₀ L) (e : L.Isomorphic M) :
    Family₀ M := by
  simpa only [Family₀, normalized_iff, algTrivial_iff, cl_fiber,
    (cl_eq (A.alg.prod Y)).mpr e] using h

/-- Membership is preserved by pullback. -/
lemma Family₀.atMap {L : Fam A Y} (h : Family₀ L) (f : X ⟶ Y) :
    Family₀ (atMap L f) :=
  (family₀_iff (h.1.atMap f)).mpr (((family₀_iff h.1).mp h).res f)

def zero (D : AGp (Sp k)) (Y : SFT (Sp k)) : Y ⟶ D.alg :=
  Y.toBase ≫ D.zeroHom

def plus (D : AGp (Sp k)) (f g : Y ⟶ D.alg) : Y ⟶ D.alg :=
  SFT.pair f g ≫ D.addHom

def minus (D : AGp (Sp k)) (f : Y ⟶ D.alg) : Y ⟶ D.alg :=
  f ≫ D.negHom

section
variable {R : Type} [CommRing R] {s : (Sp k).pt R}

@[simp] lemma run_zero (x : Y.pt s) : D.run (zero D Y) x = 0 := by
  rw [zero, run_comp, run_zeroHom]

@[simp] lemma run_plus (f g : Y ⟶ D.alg) (x : Y.pt s) :
    D.run (plus D f g) x = D.run f x + D.run g x := by
  simp [plus, run_comp, symm_rawEquiv_pt]

@[simp] lemma run_minus (f : Y ⟶ D.alg) (x : Y.pt s) :
    D.run (minus D f) x = -D.run f x := by
  simp [minus, run_comp, symm_rawEquiv_pt]

end

lemma plus_minus (f : Y ⟶ D.alg) :
    plus D f (minus D f) = zero D Y :=
  D.run_ext (by simp)

lemma sub_eq (f g : Y ⟶ D.alg) :
    plus D f (minus D g) = zero D Y ↔ f = g :=
  ⟨fun h => D.run_ext fun x => by
    simpa [← sub_eq_add_neg, sub_eq_zero] using congrArg (fun u => D.run u x) h,
    by rintro rfl; exact plus_minus _⟩

@[simp] lemma comp_plus (f g : Y ⟶ D.alg) (u : X ⟶ Y) :
    u ≫ plus D f g = plus D (u ≫ f) (u ≫ g) :=
  D.run_ext (by simp [run_comp])

@[simp] lemma comp_minus (f : Y ⟶ D.alg) (u : X ⟶ Y) :
    u ≫ minus D f = minus D (u ≫ f) := (Category.assoc ..).symm

@[simp] lemma comp_zero (u : X ⟶ Y) :
    u ≫ zero D Y = zero D X := D.run_ext (by simp [run_comp])

lemma plus_alg {B : AGp (Sp k)} (f g : Y ⟶ D.alg) (q : D ⟶ B) :
    plus D f g ≫ q.alg = plus B (f ≫ q.alg) (g ≫ q.alg) :=
  B.run_ext (by intros; rw [run_comp_alg, run_plus, run_plus, run_comp_alg, run_comp_alg, map_add])

def Adds (D : AGp (Sp k)) (P : Rel A D.alg) : Prop :=
  res D.addHom P = res (SFT.fst ..) P + res (SFT.snd ..) P

namespace Adds

variable {P : Rel A D.alg} (h : Adds D P)
include h

lemma plus (f g : Y ⟶ D.alg) :
    res (plus D f g) P = res f P + res g P := by
  rw [Duality.plus, ← res_res, h, map_add]
  simp

lemma zero (Y : SFT (Sp k)) : res (zero D Y) P = 0 := by
  have : Duality.plus D (Duality.zero D Y) (Duality.zero D Y) = Duality.zero D Y :=
    D.run_ext (by simp)
  simpa [this] using (h.plus (Duality.zero D Y) (Duality.zero D Y)).symm

lemma minus (f : Y ⟶ D.alg) : res (minus D f) P = -res f P := by
  symm
  rw [← add_eq_zero_iff_neg_eq, ← h.plus, plus_minus, h.zero]

lemma atPoint_zero : atPoint (Duality.zero D (star k)) P = 0 :=
  (res_zero_iff ..).mp (h.zero _)

lemma atPoint_plus (f g : star k ⟶ D.alg) :
    atPoint (Duality.plus D f g) P = atPoint f P + atPoint g P := by
  simpa using congrArg (atPoint (𝟙 _)) (h.plus f g)

end Adds

lemma connectedSpace (h : A.AbVar) : ConnectedSpace A.alg.X := by
  have := h.geo
  have := h.smooth
  exact GeometricallyConnected.connectedSpace A.alg.π A.alg.π.isOpenMap

lemma Adds.inZero {P : Rel A D.alg} (h : Adds D P) (hv : D.AbVar) :
    InZero P :=
  fun y => ⟨D.alg, connectedSpace hv, P, y, _, rfl, h.atPoint_zero⟩

/-- Fully faithful on test schemes Y. -/
def Faithful (P : Rel A X) : Prop :=
  ∀ {Y : SFT (Sp k)} {f g : Y ⟶ X}, res f P = res g P → f = g

/-- IsPoincare via relative Picard groups. -/
structure Dual (A D : AGp (Sp k)) (P : Rel A D.alg) : Prop where
  av : A.AbVar
  dualAv : D.AbVar
  adds : Adds D P
  faithful : Faithful P
  full {Y : SFT (Sp k)} {L : Rel A Y} : InZero L → ∃ f : Y ⟶ D.alg, res f P = L

lemma adds_rel_iff {P : Fam A D.alg} (h : Normalized P) :
    Adds D h.rel ↔ (atMap P D.addHom).Isomorphic
      (atMap P (SFT.fst _ _) * atMap P (SFT.snd _ _)) := by
  rw [Adds, ← absCl_injective.eq_iff, map_add, ← cl_eq (A.alg.prod (D.alg.prod D.alg)), cl_mul]
  rfl

lemma res_rel_iff {P : Fam A X} {L : Fam A Y} (h : Normalized P) (l : Normalized L)
    (f : Y ⟶ X) :
    res f h.rel = l.rel ↔ (atMap P f).Isomorphic L := by
  rw [← absCl_injective.eq_iff, ← cl_eq (A.alg.prod Y)]
  rfl

lemma IsPoincare.dual {P : Fam A D.alg} (h : IsPoincare A D P) :
    Dual A D h.family₀.1.rel where
  av := h.av
  dualAv := h.dualAv
  adds := (adds_rel_iff _).mpr h.adds
  faithful := by
    intro Y f g e
    have hf := h.family₀.atMap f
    exact (h.universal _ _ hf).unique (LineBundle.Isomorphic.refl _)
      ((res_rel_iff h.family₀.1 hf.1 g).mp e.symm)
  full := by
    intro Y L hL
    obtain ⟨L,l,rfl⟩ := L.exists_rep
    obtain ⟨f,hf⟩ := (h.universal _ _ ((family₀_iff l).mpr hL)).exists
    exact ⟨f,(res_rel_iff _ _ f).mpr hf⟩

lemma Dual.inZero {P : Rel A D.alg} (h : Dual A D P) : InZero P :=
  h.adds.inZero h.dualAv

lemma isPoincare_iff {P : Fam A D.alg} (p : Normalized P) :
    IsPoincare A D P ↔ Dual A D p.rel := by
  refine ⟨IsPoincare.dual, fun h => ⟨h.av, h.dualAv, (family₀_iff p).mpr h.inZero,
    (adds_rel_iff _).mp h.adds, fun Y L hL => ?_⟩⟩
  obtain ⟨f,hf⟩ := h.full ((family₀_iff hL.1).mp hL)
  exact ⟨f,(res_rel_iff _ _ f).mp hf, fun g hg =>
    h.faithful (((res_rel_iff p hL.1 g).mpr hg).trans hf.symm)⟩

lemma Dual.exists_isPoincare {P : Rel A D.alg} (h : Dual A D P) :
    ∃ Q : Fam A D.alg, IsPoincare A D Q := by
  obtain ⟨Q,q,rfl⟩ := P.exists_rep
  exact ⟨Q, (isPoincare_iff q).mpr h⟩

namespace Dual

variable {D' : AGp (Sp k)} {P : Rel A D.alg} {Q : Rel A D'.alg}

lemma hom (h : Dual A D P) (h' : Dual A D' Q) :
    ∃ f : D ⟶ D', res f.alg Q = P := by
  obtain ⟨f,hf⟩ := h'.full h.inZero
  have ha : IsAdditive D D' f := by
    rw [isAdditive_iff]
    apply h'.faithful
    change res _ Q = res (plus D' _ _) Q
    rw [← res_res, hf, h.adds, h'.adds.plus]
    simp_rw [← res_res, hf]
  exact ⟨ofAlg _ _ f ha, by erw [ofAlg_alg, hf]⟩

lemma unique (h : Dual A D P) (h' : Dual A D' Q) :
    ∃! e : D ≅ D', res e.hom.alg Q = P := by
  obtain ⟨f,hf⟩ := h.hom h'
  obtain ⟨g,hg⟩ := h'.hom h
  have e : f ≫ g = 𝟙 D := by
    apply alg_injective
    apply h.faithful
    rw [comp_alg, ← res_res, hg, hf, id_alg, res_id]
  have e' : g ≫ f = 𝟙 D' := by
    apply alg_injective
    apply h'.faithful
    rw [comp_alg, ← res_res, hf, hg, id_alg, res_id]
  exact ⟨⟨f,g,e,e'⟩, hf, fun i hi =>
    Iso.ext (alg_injective (h'.faithful (hi.trans hf.symm)))⟩

end Dual

lemma IsPoincare.unique {D' : AGp (Sp k)} {P : Fam A D.alg} {Q : Fam A D'.alg}
    (h : IsPoincare A D P) (h' : IsPoincare A D' Q) :
    ∃! e : D ≅ D', (atMap Q e.hom.alg).Isomorphic P := by
  simpa only [res_rel_iff] using h.dual.unique h'.dual

end OAI.NumberTheory.Transcendence.AGp.Duality
