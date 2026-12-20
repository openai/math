module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Betti
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Cohomology
public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Chern
public import OAI.NumberTheory.Transcendence.Geo.Cycle.GeometricClass
public import OAI.NumberTheory.Transcendence.Geo.Betti.Dual

@[expose] public section
noncomputable section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.betti

section

variable {k : Type} [CommRing k]
  (s : k →+* ℂ) (R : Type) [CommRing R] {S : Type} [CommRing S]

/-- First Chern class. -/
def c1 : (betti s R).C1 := fun X L =>
  post s X (algebraMap ℤ R) 2 (X.c1 (Sp.pt s) L)

lemma c1_eq (X : SchFT k) (L : X.X.Line) :
    c1 s R X L = Betti.extendH ℤ R _ 2 (X.c1 (Sp.pt s) L) := rfl

variable {R}

lemma post_c1 (X : SchFT k) (σ : R →+* S) (L : X.X.Line) :
    post s X σ 2 (c1 s R X L) = c1 s S X L := by
  unfold c1
  rw [← post_comp, Subsingleton.elim (σ.comp _) (algebraMap ℤ S)]

variable (R)

lemma c1Law [Picard.ChernLaws] (good : SchFT k → Prop) :
    (betti s R).C1Law (c1 s R) good where
  iso _ _ _ e := by unfold c1; rw [SFT.c1_eq _ _ e]
  mul _ _ _ := by unfold c1; rw [SFT.c1_mul, map_add]
  pull _ _ _ _ := by unfold c1; rw [← post_pull, SFT.c1_pull]; rfl

end

section

open Betti

variable {k : Type} [Field k]
  (s : k →+* ℂ) (R : Type) [CommRing R] {S : Type} [CommRing S]

/-- Integral cycle class from the class with support. Meaningful for
smooth X, by `integralClass_apply`. -/
def integralClass (X : SchFT k) (r : ℕ) :
    X.Cycles r →+ (betti s ℤ).g X (2*r) :=
  Classical.epsilon fun f => ∀ z, f z = πH ℤ _ _ (z.bettiClass s z.support)

/-- Cycle class. -/
def cl : (betti s R).Cl := fun X r =>
  (post s X (algebraMap ℤ R) _).toAddMonoidHom.comp (integralClass s X r)

lemma cl_def (X : SchFT k) (r : ℕ) (z : X.Cycles r) :
    cl s R X r z = post s X (algebraMap ℤ R) _ (integralClass s X r z) := rfl

variable {R} in
lemma post_cl (X : SchFT k) (σ : R →+* S) (r : ℕ) (z : X.Cycles r) :
    post s X σ _ (cl s R X r z) = cl s S X r z := by
  rw [cl_def, cl_def, ← post_comp, Subsingleton.elim (σ.comp _) (algebraMap ℤ S)]

variable [CycleBettiBase] (X : SchFT k) [Smooth X.π] (r : ℕ)

lemma integralClass_apply :
    ∀ z : X.Cycles r, integralClass s X r z = πH ℤ _ _ (z.bettiClass s z.support) := by
  let f (z : X.Cycles r) := πH ℤ _ _ (z.bettiClass s z.support)
  have e {W} (hw : X.CodimGE r W) (z : X.Cycles r) (h : z.support ≤ W) :
      f z = πH ℤ _ _ (z.bettiClass s W) := by
    erw [← CycleBettiBase.enlarge _ _ hw h le_rfl, SFT.enlargeSupp,
        SFT.Hom.pullSupp_def, πH_relPullH, SFT.id_an, pullH_id]
    rfl
  have zero : f 0 = 0 := by
    rw [e (SFT.Cycles.codimGE (0 : X.Cycles r)) 0 le_rfl,
      SFT.Cycles.bettiClass_zero s (SFT.Cycles.codimGE (0 : X.Cycles r)), map_zero]
  have add : ∀ x y, f (x+y) = f x + f y := by
    intro x y
    have hw := x.codimGE.sup y.codimGE
    rw [e hw _ (x.support_add y), e hw _ le_sup_left,
        e hw _ le_sup_right, x.bettiClass_add y s hw, map_add]
  let g : X.Cycles r →+ (betti s ℤ).g X (2*r) := ⟨⟨f, zero⟩, add⟩
  exact Classical.epsilon_spec
    (p := fun f : X.Cycles r →+ (betti s ℤ).g X (2*r) =>
      ∀ z, f z = πH ℤ _ _ (z.bettiClass s z.support)) ⟨g, fun _ => rfl⟩

lemma cl_eq (z : X.Cycles r) :
    cl s R X r z =
      extendH ℤ R _ _ (πH ℤ _ _ (z.bettiClass s z.support)) := by
  rw [cl_def, integralClass_apply]; rfl

end

/-- Integral on total cohomology (for alg. closed k, char-zero coefficients,
smooth projective schemes). On each connected component, the trace kills all
but top degree and sends the point class to 1; see `Results`. -/
def tr {k : Type} [Field k] (s : k →+* ℂ) (E : Type) [Field E] :
    (betti s E).Trace :=
  @Classical.epsilon _ ⟨0⟩ ((betti s E).Theory (c1 s E) (cl s E))

/-- Projective bundle formula and related inputs. -/
class BundleFormula : Prop where
  pbf {k : Type} [Field k] (s : k →+* ℂ)
      (E : Type) [CommRing E] (good : SchFT k → Prop) :
    (betti s E).BundleFormula (c1 s E) good

/-- Core Betti theory and trace compatibilities. -/
class Results : Prop where
  theory {k : Type} [Field k] [IsAlgClosed k] (s : k →+* ℂ)
      (E : Type) [Field E] [CharZero E] :
    (betti s E).Theory (c1 s E) (cl s E) (tr s E)
  tr_pure {k : Type} [Field k] [IsAlgClosed k] (s : k →+* ℂ)
      (E : Type) [Field E] [CharZero E]
      {X : SchFT k} (hx : SP X) {d : ℕ} (hd : SmoothOfRelativeDimension d X.π)
      (x : (betti s E).g X (2*d)) :
    tr s E X ((betti s E).incl X _ x) =
      Betti.compactTrace E _ d x

  tr_post {k : Type} [Field k] [IsAlgClosed k] (s : k →+* ℂ)
      {E E' : Type} [Field E] [CharZero E] [Field E'] [CharZero E'] (σ : E →+* E')
      {X : SchFT k} (hx : SP X) (x : (betti s E).Total X) :
    tr s E' X (postTotal s X σ x) = σ (tr s E X x)

open CategoryTheory

section BC

variable {k l : Type} [CommRing k] [CommRing l]
  {s : k →+* ℂ} {t : l →+* ℂ} {u : k →+* l} (e : t.comp u = s)
  {X : SchFT k} {Y : SchFT l} (a : SFT.Cart (Sp.map u) Y X)
  (R : Type) [CommRing R] {i j n : ℤ}

lemma pt_eq (e : t.comp u = s) : (Sp.map u).pt (Sp.pt t) = Sp.pt s := by
  simp [← e]

/-- Change of base for Betti, via the canonical homeomorphism. -/
def bc (e : t.comp u = s) (a : SFT.Cart (Sp.map u) Y X) (R : Type) [CommRing R] (i : ℤ) :
    (betti s R).g X i ≃ₗ[R] (betti t R).g Y i :=
  LinearEquiv.ofBijective (Betti.pullH R (a.ptMap (pt_eq e)) i)
    (Betti.pullH_bijective R _ (a.ptHomeo _).isHomeomorph i)

lemma bc_eq (x : (betti s R).g X i) :
    bc e a R i x = Betti.pullH R (a.ptMap (pt_eq e)) i x := rfl

lemma bc_one :
    bc e a R 0 ((betti s R).one X) = (betti t R).one Y :=
  Betti.pullH_constClass ..

lemma bc_cup (h : i+j=n) (x : (betti s R).g X i) (y : (betti s R).g X j) :
    bc e a R n ((betti s R).cup X h x y) =
      (betti t R).cup Y h (bc e a R i x) (bc e a R j y) :=
  Betti.pullH_cupH ..

lemma bc_pull {X' : SchFT k} {Y' : SchFT l} (a' : SFT.Cart (Sp.map u) Y' X')
    (f : X ⟶ X') (g : Y ⟶ Y') (h : a.Comm a' g f) (x : (betti s R).g X' i) :
    bc e a R i ((betti s R).pull f i x) =
      (betti t R).pull g i (bc e a' R i x) := by
  rw [bc_eq, pull_eq, bc_eq, pull_eq,
    ← Betti.pullH_comp_apply, ← Betti.pullH_comp_apply, h.ptMap]

lemma post_bc {S : Type} [CommRing S] (σ : R →+* S) (x : (betti s R).g X i) :
    post t Y σ i (bc e a R i x) = bc e a S i (post s X σ i x) :=
  Betti.postH_pullH ..

lemma bc_c1 [Picard.ChernLaws] (L : X.X.Line) :
    bc e a R 2 (c1 s R X L) = c1 t R Y (a.hom.lineMap L) := by
  unfold c1
  rw [← post_bc,
      Picard.ChernLaws.pull_sq _ _ _ _ a.pb.w (pt_eq e)]
  rfl

end BC

/-- Between algebraically closed fields, the rational class space
matches under the canonical comparison. -/
class ClassDescent : Prop where
  classes {k l : Type} [Field k] [Field l] [IsAlgClosed k] [IsAlgClosed l]
      {s : k →+* ℂ} {t : l →+* ℂ} {u : k →+* l} (e : t.comp u = s)
      {X : SchFT k} {Y : SchFT l} (hx : SP X) (a : SFT.Cart (Sp.map u) Y X)
      (E : Type) [Field E] [CharZero E] (r : ℕ) (x : (betti s E).g X (2*r)) :
    bc e a E (2*r) x ∈ (betti t E).classes (cl t E) Y r ↔
      x ∈ (betti s E).classes (cl s E) X r

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.betti
