module

public import OAI.NumberTheory.Langlands.LatticeModifications.Arrow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Atlas

/-!
# Recuts acting on matrix atlases, inputs, changes of frame

Algebraic iso at every precision, preserving change of frame action.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG

namespace Ground

variable (G : Ground) (l : ℕ∞) (A : G.Alg)

abbrev tau : G.Coord A ≃+* G.Coord A := pfrobEquiv (G.Coord A) G.p

/-- Frobenius as automorphism at jet level. -/
def psi : G.Jet l A ≃+* G.Jet l A :=
  { G.twist l A with
    invFun := JetRing.map (G.tau A).symm.toRingHom
    left_inv := fun x => JetRing.ext fun i hi => by
      rw [JetRing.coeff_map]
      change (G.tau A).symm (JetRing.coeff (JetRing.map _ x) i hi) = _
      rw [JetRing.coeff_map]
      exact (G.tau A).symm_apply_apply _
    right_inv := fun x => JetRing.ext fun i hi => by
      change JetRing.coeff (JetRing.map _ (JetRing.map _ x)) i hi = _
      rw [JetRing.coeff_map,JetRing.coeff_map]
      exact (G.tau A).apply_symm_apply _ }

lemma psi_twist : (G.psi l A).toRingHom = G.twist l A := rfl

lemma psi_tag (q) : G.psi l A (G.tag l q) = G.tag l (G.tau A q) := by
  change JetRing.map (G.tau A).toRingHom _ = _
  simp [tag]

private lemma ra {R : Type} [CommRing R] (x y : R ≃+* R) (t : R) :
    (x*y) t = x (y t) := rfl

lemma psi_zpow_tag (k : ℤ) (q) :
    (G.psi l A ^ k) (G.tag l q) = G.tag l ((G.tau A ^ k) q) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm,zpow_add,zpow_add,zpow_one,zpow_one,ra,ra,ih,psi_tag]
  | pred k ih =>
    apply (G.psi l A).injective
    rw [psi_tag,←ra,←ra, ← zpow_one (G.psi l A), ← zpow_one (G.tau A)]
    simp only [← zpow_mul,one_mul,← zpow_add,show 1+(-(k:ℤ)-1) = -k by omega]
    exact ih

end Ground

namespace Shape
open Profile

/-- Recuts on each slot. -/
structure Rotor {R : Roster} (S : Shape R) where
  wheel (i : R.I) : (S.profile i).Wheel R.σ

namespace Rotor

variable {R : Roster} {S : Shape R} (r : S.Rotor) (l : ℕ∞) {A B : R.Alg}

abbrev dst : Shape R where
  profile i := (r.wheel i).dst
  neutral i := (r.wheel i).neutral (S.neutral i)

abbrev symm : r.dst.Rotor where
  wheel i := (r.wheel i).symm

def panel : S.Panel ≃ r.dst.Panel :=
  Equiv.sigmaCongrRight fun i => (r.wheel i).panel

def input : S.inputs ⟶ r.dst.inputs where
  app {A} q j := (r.wheel j.1).cut (R.tau A) (fun z => q ⟨_,z⟩) j.2
  naturality f _ := funext fun j =>
    congrFun ((r.wheel j.1).cut_func _ _ _
      (Gauge.map_zpow_aux _ _ (core.map R.p f).hom.toRingHom
        (fun t => map_pow _ t R.p)) _) _

lemma input_left (q : S.inputs A) : (r.symm.input.app (r.input.app q) : S.inputs A) = q :=
  funext fun j => congrFun ((r.wheel j.1).cut_left (R.tau A) (fun z => q ⟨_,z⟩)) j.2

lemma input_right (q : r.dst.inputs A) : r.input.app (r.symm.input.app q) = q :=
  funext fun j => congrFun ((r.wheel j.1).cut_right (R.tau A) (fun z => q ⟨_,z⟩)) j.2

lemma input_zero : r.input.app (0 : S.inputs A) = 0 := by
  funext j
  obtain ⟨i,h|h⟩ := j
  · exact map_zero _
  · rfl

def inputIso : S.inputs ≅ r.dst.inputs where
  hom := r.input
  inv := r.symm.input
  hom_inv_id := Space.hom_ext fun _ => r.input_left
  inv_hom_id := Space.hom_ext fun _ => r.input_right

lemma cut_tag (q : S.inputs A) (i) :
    (r.wheel i).cut (R.psi l A) (fun z => S.tags l q ⟨i,z⟩) =
    fun z => r.dst.tags l (r.input.app q) ⟨i,z⟩ :=
  (r.wheel i).cut_func _ _ _ (fun k t => (R.psi_zpow_tag l A k t).symm) _

def matrix : S.atlas l ⟶ r.dst.atlas l where
  app {A} x i := (r.wheel i).vertex (R.psi l A) (x i)
  naturality f _ := funext fun i =>
    (r.wheel i).vertex_map _ _ _ (RingHom.congr_fun (R.map_twist l f)) _

lemma matrix_left (x : S.atlas l A) :
    (r.symm.matrix l).app ((r.matrix l).app x) = x :=
  funext fun i => (r.wheel i).vertex_left _ _

lemma matrix_right (x : r.dst.atlas l A) :
    (r.matrix l).app ((r.symm.matrix l).app x) = x :=
  funext fun i => (r.wheel i).vertex_right _ _

def matrixIso : S.atlas l ≅ r.dst.atlas l where
  hom := r.matrix l
  inv := r.symm.matrix l
  hom_inv_id := Space.hom_ext fun _ => r.matrix_left l
  inv_hom_id := Space.hom_ext fun _ => r.matrix_right l

variable {l} {m : ℕ∞}

lemma matrix_forget (h : m ≤ l) (x : S.atlas l A) :
    (r.matrix m).app ((S.forget h).app x) = (r.dst.forget h).app ((r.matrix l).app x) :=
  funext fun i => (r.wheel i).vertex_map _ _ _ (RingHom.congr_fun (R.lower_twist h)) _

def actor (x : S.atlas l A) (a : S.Actor l A) : r.dst.Actor l A :=
  fun i => (r.wheel i).arrow (R.psi l A) (x i) (a i)

lemma actor_one (x : S.atlas l A) : r.actor x 1 = 1 :=
  funext fun i => (r.wheel i).arrow_one _ _

lemma actor_left (x : S.atlas l A) (a) :
    r.symm.actor ((r.matrix l).app x) (r.actor x a) = a :=
  funext fun i => (r.wheel i).arrow_left _ _ _

lemma actor_right (x : r.dst.atlas l A) (a) :
    r.actor ((r.symm.matrix l).app x) (r.symm.actor x a) = a :=
  funext fun i => (r.wheel i).arrow_right _ _ _

lemma actor_map (f : A ⟶ B) (x : S.atlas l A) (a) :
    r.actor ((S.atlas l).map f x) (Actor.map f a) = Actor.map f (r.actor x a) :=
  funext fun i => (r.wheel i).arrow_go _ _ _ (RingHom.congr_fun (R.map_twist l f)) _ _

lemma actor_lower (h : m ≤ l) (x : S.atlas l A) (a) :
    r.actor ((S.forget h).app x) (Actor.lower h a) = Actor.lower h (r.actor x a) :=
  funext fun i => (r.wheel i).arrow_go _ _ _ (RingHom.congr_fun (R.lower_twist h)) _ _

variable {q : S.inputs A} {a b : S.Actor l A}

lemma actor_mul (hb : b.Fits q) (x) :
    r.actor x (a*b) = r.actor (hb.act x) a * r.actor x b :=
  funext fun i =>
    (r.wheel i).arrow_mul (R.psi l A) (t := fun z => S.tags l q ⟨_,z⟩)
      (b := b i) (hb i) (x i) (a i)

lemma fits_actor (ha : a.Fits q) (x) :
    (r.actor x a).Fits (r.input.app q) := by
  intro i
  have h := (r.wheel i).fit_arrow (R.psi l A) (t := fun z => S.tags l q ⟨_,z⟩)
    (a := a i) (ha i) (x i)
  rw [cut_tag] at h
  exact h

private lemma congr_act {n : ℕ} {E R : Type} [CommRing R] {P : Profile n E}
    (θ : Equiv.Perm E) (F : R ≃+* R) {t u : P.Panel → R} {a : P.Change R}
    (h : Change.Fit t a) (k : Change.Fit u a) (e : t = u) x :
    h.act θ F x = k.act θ F x := by subst u; rfl

lemma matrix_act (ha : a.Fits q) (x) :
    (r.matrix l).app (ha.act x) =
    (r.fits_actor ha x).act ((r.matrix l).app x) := by
  funext i
  refine ((r.wheel i).vertex_act (R.psi l A) (t := fun z => S.tags l q ⟨_,z⟩)
    (a := a i) (ha i) (x i)).trans ?_
  exact congr_act _ _ _ (r.fits_actor ha x i) (r.cut_tag l q i) _

end Rotor
end Shape
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
