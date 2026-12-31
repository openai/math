module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Slide
public import OAI.NumberTheory.Langlands.LatticeModifications.Lustre

/-! # The coarsely reduced point as a relation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStage
open AG Space UFrame Filter _root_.CategoryTheory
open scoped Ultra

variable {G : Ground} {F : FieldOver G} {I : Type} {U : UFrame I} (T : TwoStage F U)

lemma oL_wash : T.vO ≫ T.oL = U.upMap F.red := by
  ext x; exact T.residue_reduce x

lemma std_vO : U.upStd _ ≫ T.vO = F.red ≫ fromBase T.AO := by
  ext x
  let y : unitBall F.K := algebraMap G.k _ (F.red x)
  have e : (U.upStd _ ≫ T.vO) (x - y) = 0 :=
    (T.reduce_zero _).mpr (by
      change F.faint U ((F.vIn U) (U.cls (fun _ => x-y)))
      rw [F.vIn_cls,F.faint_cls]
      have e : F.residue (x-y) = 0 := by
        rw [map_sub,sub_eq_zero]
        exact (F.residue.commutes _).symm
      exact ⟨_,F.residue_eq_zero.mp e,.of_forall fun _ => le_rfl⟩)
  rw [map_sub] at e
  exact (sub_eq_zero.mp e).trans ((U.upStd _ ≫ T.vO).hom.commutes _)

/-- Soft residue of a point family. -/
def Wash {X : Space G.k} (y : X T.AO) (x : I → X F.ring) : Prop :=
  ∃ z, U.Rep z x ∧ X.map T.vO z = y


variable {X Y : Space G.k} {A : G.Alg}

lemma wash_std (x : X F.ring) :
    T.Wash (X.map (fromBase _) (X.map F.red x)) (fun _ => x) :=
  ⟨_,.std _ _,by rw [← X.map_comp,T.std_vO,X.map_comp]⟩

def stub (f : I → (A ⟶ F.ring)) := family f ≫ U.ult _ ≫ T.vO

lemma wash_map (f : I → (A ⟶ F.ring)) (x : X A) :
    T.Wash (X.map (T.stub f) x) (fun i => X.map (f i) x) := by
  refine ⟨X.map (U.ult _) (X.map (family f) x),⟨_,rfl,.of_forall ?_⟩,?_⟩
  · intro i; rw [←X.map_comp,family_proj]
  · rw [stub,X.map_comp,X.map_comp]

variable {T} {x x' : I → X F.ring} {y y' : X T.AO}

lemma Wash.congr (h : T.Wash y x) (eq : x =ᶠ[U.f] x') : T.Wash y x' :=
  h.imp fun _ hz => ⟨hz.1.congr eq,hz.2⟩

lemma Wash.unique (h : T.Wash y x) (h' : T.Wash y' x) (v : U.RepExact F.ring X) : y = y' := by
  obtain ⟨z,h,rfl⟩ := h
  obtain ⟨z',h',rfl⟩ := h'
  rw [(v.eq_iff h h').mpr (by rfl)]


lemma Wash.app (h : T.Wash y x) (f : X ⟶ Y) : T.Wash (f.app y) (f.app ∘ x) := by
  obtain ⟨z,h,rfl⟩ := h
  exact ⟨_,h.app f,(f.naturality ..).symm⟩

lemma Wash.fine (h : T.Wash y x) : U.Rep (X.map T.oL y) (X.map F.red ∘ x) := by
  obtain ⟨z,h,rfl⟩ := h
  rw [← X.map_comp,T.oL_wash]
  exact h.map _

lemma Wash.diag {z} (e : y = X.map (U.ult _ ≫ T.vO) z)
    (h : ∀ i, X.map (proj _ i) z = x i) : T.Wash y x :=
  ⟨_,⟨z,rfl,.of_forall h⟩,by rw [e,X.map_comp]⟩

lemma wash_exists (T : TwoStage F U) (v : U.RepExact F.ring X) (x) :
    ∃ y : X T.AO, T.Wash y x :=
  let ⟨_,h⟩ := v.realize x
  ⟨_,_,h,rfl⟩


variable (T)

def drip (a : I → F.ring) : T.AO := T.vO (U.cls a)

lemma drip_const (x : F.ring) : T.drip (fun _ => x) = algebraMap _ _ (F.red x) :=
  ConcreteCategory.congr_hom T.std_vO x

lemma stub_const {f : I → (A ⟶ F.ring)} {x : A} {c : F.ring} (h : ∀ i, f i x = c) :
    T.stub f x = algebraMap _ _ (F.red c) := by
  change T.drip (fun i => f i x) = _
  simp_rw [h,T.drip_const]

lemma drip_zero {a : I → F.ring} {c : ℝ} (hc : c < 1)
    (h : ∀ᶠ i in U.f, ‖(a i : unitBall F.K)‖ ≤ c) :
    T.drip a = 0 := by
  apply (T.reduce_zero (U.cls a)).mpr
  rw [F.vIn_cls,F.faint_cls]
  exact ⟨_,hc,h⟩

lemma drip_nz {a : I → F.ring}
    (h : Tendsto (fun i => ‖(a i : unitBall F.K)‖) U.f (nhds 1)) : T.drip a ≠ 0 := by
  intro e
  have q := (T.reduce_zero (U.cls a)).mp e
  rw [F.vIn_cls,F.faint_cls] at q
  obtain ⟨c,hc,h'⟩ := q
  exact hc.not_ge (le_of_tendsto h h')

lemma residue_drip (a : I → F.ring) :
    T.oL (T.drip a) = U.cls (fun i => F.red (a i)) :=
  T.residue_reduce _


lemma drip_nonconstant {a : I → F.ring} {c : F.ring}
    (h : Tendsto (fun i => ‖(a i - c : unitBall F.K)‖) U.f (nhds 1))
    (e : ∀ i, F.red (a i) = F.red c) (r : G.k) :
    T.drip a ≠ algebraMap _ _ r := by
  intro eq
  have ne : T.drip a ≠ T.drip (fun _ => c) := by
    rw [← sub_ne_zero,drip,drip,← map_sub]
    exact T.drip_nz h
  rw [eq,T.drip_const] at ne
  have p := T.residue_drip a
  rw [eq,T.oL.hom.commutes,show (fun i => F.red (a i)) = (fun _ => F.red c) from funext e] at p
  exact ne (congrArg _ ((algebraMap G.k (U.H G.k)).injective p))

lemma oL_stub (f : I → (A ⟶ F.ring)) (g : A ⟶ baseAlg G.k) (h : ∀ i, f i ≫ F.red = g) :
    T.stub f ≫ T.oL = g ≫ fromBase _ := by
  ext x
  refine (T.residue_drip _).trans ?_
  exact congrArg U.cls (funext fun i => ConcreteCategory.congr_hom (h i) _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStage
