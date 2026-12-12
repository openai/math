module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Geometric
public import OAI.NumberTheory.Transcendence.MixedTate.BG.Ring
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Testing probe equivalences étale locally

On all rings; étale neighborhoods of geometric points of characteristic zero.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
open Cx

variable {R S : CommRingCat.{0}} {Ω : Type} [Field Ω]

def Near (v : R →+* Ω) (p : ∀ ⦃S : CommRingCat.{0}⦄, (R ⟶ S) → Prop) : Prop :=
  ∃ (S : CommRingCat.{0}) (f : R ⟶ S), f.hom.Etale ∧ (∃ w : S →+* Ω, w.comp f.hom = v) ∧ p f

namespace Near

variable {v : R →+* Ω} {p q : ∀ ⦃S : CommRingCat.{0}⦄, (R ⟶ S) → Prop}

lemma pure (h : p (𝟙 R)) : Near v p :=
  ⟨_,_,BG.et_id _,⟨v,rfl⟩,h⟩

lemma mono (hp : Near v p) (h : ∀ ⦃S⦄ (f : R ⟶ S), p f → q f) : Near v q := by
  obtain ⟨_,f,e,w,hf⟩ := hp
  exact ⟨_,f,e,w,h f hf⟩

lemma bind (hp : Near v p)
    (h : ∀ ⦃S⦄ (f : R ⟶ S), p f → ∀ w : S →+* Ω, Near w (fun _ g => q (f ≫ g))) : Near v q := by
  obtain ⟨_,f,ef,⟨w,rfl⟩,hf⟩ := hp
  obtain ⟨_,g,eg,⟨x,rfl⟩,hg⟩ := h f hf w
  exact ⟨_, f ≫ g, BG.et_trans ef eg, ⟨x,rfl⟩, hg⟩

lemma away (a : R) (ha : v a ≠ 0) (h : p (CommRingCat.ofHom (BG.toD a))) : Near v p :=
  ⟨_, _, BG.toD_et _, BG.viaD (isUnit_iff_ne_zero.mpr ha), h⟩

lemma unit (a : R) (ha : v a ≠ 0) : Near v (fun _ f => IsUnit (f a)) :=
  away a ha (BG.toD_unit a)

end Near

variable {P Q : CommRingCat.{0} ⥤ Cx.{0}} {i : ℤ}

def EtNull (P : CommRingCat.{0} ⥤ Cx.{0}) : Prop :=
  ∀ {R : CommRingCat.{0}} {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (v : R →+* Ω)
    (i : ℤ) (x : (P.obj R).H i), Near v fun _ f => (P.map f).H i x = 0

structure EtIso (a : P ⟶ Q) : Prop where
  ker {R : CommRingCat.{0}} {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (v : R →+* Ω)
    (i : ℤ) (x : (P.obj R).H i) (hx : (a.app _).H i x = 0) :
    Near v fun _ f => (P.map f).H i x = 0
  lift {R : CommRingCat.{0}} {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (v : R →+* Ω)
    (i : ℤ) (y : (Q.obj R).H i) :
    Near v fun _ f => ∃ x, (a.app _).H i x = (Q.map f).H i y

def EtProbe (F : RingProbe) : Prop :=
  ∀ P, EtNull P → F.Null P

lemma Hnaturality {C : Type*} [Category* C] {P Q : C ⥤ Cx} {R S : C}
    (a : P ⟶ Q) (f : R ⟶ S) (x : (P.obj R).H i) :
    (a.app S).H i ((P.map f).H i x) = (Q.map f).H i ((a.app R).H i x) := by
  simpa only [Cx.comp_H,AddMonoidHom.comp_apply] using congrArg (fun g => g.H i x) (a.naturality f)

lemma EtIso.coneNull {a : P ⟶ Q} (h : EtIso a) : EtNull (coneF a) := by
  intro R Ω _ _ _ v i x
  refine (h.ker v _ (cone.δ (a.app R) (show i+1=i+1 from rfl) x)
    (((cone.les _).left rfl).apply_apply_eq_zero x)).bind fun S f hf w => ?_
  have e : cone.δ (a.app S) rfl (((coneF a).map f).H i x) = 0 :=
    (cone.naturality _ _ (a.naturality f) rfl x).trans hf
  obtain ⟨y,hy⟩ := ((cone.les _).right rfl _).mp e
  refine (h.lift w _ y).mono ?_
  rintro T g ⟨z,hz⟩
  rw [Functor.map_comp, Cx.comp_H, AddMonoidHom.comp_apply, ← hy]
  rw [← coneF.ι_app, ← Hnaturality, ← hz]
  exact ((cone.les _).mid _).apply_apply_eq_zero z

lemma EtProbe.weq {F : RingProbe} (c : EtProbe F) {a : P ⟶ Q} (h : EtIso a) : F.Weq a :=
  (F.weq_iff_null_cone a).mpr (c _ h.coneNull)

def LocLift (a : P ⟶ Q) (y : (Q.obj R).H i) : Prop :=
  ∀ ⦃S : CommRingCat.{0}⦄ (f : R ⟶ S)
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (w : S →+* Ω),
    Near w fun _ g => ∃ x, (a.app _).H i x = (Q.map (f ≫ g)).H i y

namespace LocLift

variable {a : P ⟶ Q} {x y : (Q.obj R).H i}

lemma zero : LocLift a (0 : (Q.obj R).H i) :=
  fun _ _ _ _ _ _ _ => Near.pure ⟨0,by simp⟩

lemma add (hx : LocLift a x) (hy : LocLift a y) : LocLift a (x+y) := by
  intro S f Ω _ _ _ w
  refine (hx f w).bind ?_
  rintro T g ⟨X,hX⟩ w'
  refine (hy (f ≫ g) w').mono ?_
  rintro _ j ⟨Y,hY⟩
  exact ⟨(P.map j).H i X + Y, by rw [map_add, Hnaturality, hX, hY, map_add,
    ← Category.assoc, Q.map_comp (f ≫ g), Cx.comp_H]; rfl⟩

lemma lift [CharZero Ω] [IsAlgClosed Ω] (hx : LocLift a x) (v : R →+* Ω) :
    Near v fun _ f => ∃ y, (a.app _).H i y = (Q.map f).H i x := by
  simpa only [Category.id_comp] using hx (𝟙 R) v

lemma kill [CharZero Ω] [IsAlgClosed Ω] (hx : LocLift (0 : Q ⟶ Q) x) (v : R →+* Ω) :
    Near v fun _ f => (Q.map f).H i x = 0 := by
  refine (hx.lift v).mono ?_
  rintro S f ⟨y,h⟩
  simp [← h]

end LocLift

namespace qfree

variable {X Y : RingSpace} {n : ℤ}

lemma cycle (x : ((qfree X n).obj R).E i) : ((qfree X n).obj R).Cycle x :=
  single.cycle x

def wt (X : RingSpace) (n : ℤ) (q : ℚ) (x : X.obj R) :
    ((qfree X n).obj R).H n :=
  q • ((qfree X n).obj R).cl (gen X n x)

lemma wt_map (q : ℚ) (f : R ⟶ S) (x : X.obj R) :
    ((qfree X n).map f).H n (wt X n q x) = wt X n q (X.map f x) := by
  rw [wt, map_rat_smul, Hom.H_cl _ (cycle _), gen_nat]; rfl

lemma wt_app (q : ℚ) (a : X ⟶ Y) (x : X.obj R) :
    ((map a n).app R).H n (wt X n q x) = wt Y n q (a.app R x) := by
  rw [wt, map_rat_smul, Hom.H_cl _ (cycle _), map_gen]; rfl

@[elab_as_elim]
lemma induction {motive : ∀ i, ((qfree X n).obj R).H i → Prop}
    (x : ((qfree X n).obj R).H i)
    (zero : ∀ i, motive i 0)
    (add : ∀ i x y, motive i x → motive i y → motive i (x+y))
    (gen : ∀ q a, motive n (wt X n q a)) : motive i x := by
  obtain ⟨x, -, rfl⟩ := cl_surj x
  by_cases h : i = n
  · subst i
    suffices ∀ q : ℚ, motive _ (q • ((qfree X n).obj R).cl x) by simpa using this 1
    induction x using qcell.induction with
    | zero => intro; simp [zero]
    | add _ _ ih jh =>
      intro
      rw [cl_add (cycle _) (cycle _), smul_add]
      exact add _ _ _ (ih _) (jh _)
    | smul _ _ ih =>
      intro
      rw [cl_smul _ (cycle _), smul_smul]
      exact ih _
    | gen a => exact fun _ => gen _ a
  · have e : Subsingleton (((qfree X n).obj R).E i) := single.subsingleton h
    rw [Subsingleton.elim x 0, cl_zero]
    exact zero i

open Classical in
def project (a : X ⟶ Y) (n : ℤ) (R) : (qfree Y n).obj R ⟶ (qfree X n).obj R :=
  qcell.desc (fun y => if h : y ∈ Set.range (a.app R) then gen X n h.choose else 0)
    fun _ => cycle _

lemma project_wt (a : X ⟶ Y) (q : ℚ) (y : Y.obj R) (h : y ∈ Set.range (a.app R)) :
    (project a n R).H n (wt Y n q y) = wt X n q h.choose := by
  rw [wt, map_rat_smul, Hom.H_cl _ (cycle _), wt]
  have : (project a n R).f n (gen Y n y) = gen X n h.choose :=
    (qcell.desc_gen _ _ y).trans (dite_eq_left h)
  rw [this]

lemma project_out (a : X ⟶ Y) (q : ℚ) (y : Y.obj R) (h : y ∉ Set.range (a.app R)) :
    (project a n R).H n (wt Y n q y) = 0 := by
  rw [wt, map_rat_smul, Hom.H_cl _ (cycle _)]
  have : (project a n R).f n (gen Y n y) = 0 :=
    (qcell.desc_gen _ _ y).trans (dite_eq_right h)
  rw [this, cl_zero, smul_zero]

lemma project_left (a : X ⟶ Y) (ha : Function.Injective (a.app R)) (n i) :
    Function.LeftInverse ((project a n R).H i) (((map a n).app R).H i) := by
  intro x
  induction x using qfree.induction with
  | zero => simp
  | add _ _ _ hx hy => rw [map_add,map_add,hx,hy]
  | gen q x =>
    have h := Set.mem_range_self (f := (a.app R)) x
    rw [wt_app, project_wt a q _ h, ha h.choose_spec]

lemma etIso (a : X ⟶ Y)
    (inj : ∀ {R : CommRingCat.{0}} {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
      (v : R →+* Ω) (x y : X.obj R), a.app R x = a.app R y →
        Near v (fun _ f => X.map f x = X.map f y))
    (surj : ∀ {R : CommRingCat.{0}} {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
      (v : R →+* Ω) (y : Y.obj R),
        Near v (fun _ f => ∃ x, a.app _ x = Y.map f y)) (n) : EtIso (map a n) where
  ker {R _ _ _ _} v i z hz := by
    suffices LocLift (0 : qfree X n ⟶ qfree X n)
        (z - (project a n R).H i (((map a n).app R).H i z)) by
      rw [hz, map_zero, sub_zero] at this
      exact this.kill v
    clear hz
    induction z using qfree.induction with
    | zero => simp [LocLift.zero]
    | add _ _ _ hx hy =>
      rw [map_add,map_add,add_sub_add_comm]
      exact hx.add hy
    | gen q x =>
      have h := Set.mem_range_self (f := (a.app R)) x
      rw [wt_app, project_wt a q _ h]
      intro S f Ω _ _ _ w
      refine (inj w (X.map f x) (X.map f h.choose)
        (by rw [a.naturality_apply, a.naturality_apply, h.choose_spec])).mono ?_
      intro _ g hg
      refine ⟨0,?_⟩
      rw [map_zero, map_sub, wt_map, wt_map, X.map_comp]
      simp [hg]
  lift v i z := by
    refine LocLift.lift ?_ v
    induction z using qfree.induction with
    | zero => exact LocLift.zero
    | add _ _ _ hx hy => exact hx.add hy
    | gen q y =>
      intro S f Ω _ _ _ w
      refine (surj w (Y.map f y)).mono ?_
      rintro _ g ⟨x,hx⟩
      exact ⟨wt X n q x, by rw [wt_map, wt_app, hx, Y.map_comp]; rfl⟩

end qfree

namespace qrel
open qfree (wt wt_map wt_app project)

variable {X Y X' Y' : RingSpace} {n : ℤ}
variable {j : X' ⟶ X} {k : Y' ⟶ Y} {a : X' ⟶ Y'} {b : X ⟶ Y}

abbrev inMap (j : X' ⟶ X) (n) : qfree X n ⟶ qrel j n :=
  coneF.ι _

lemma through (hj : Function.Injective (j.app R)) :
    Function.Surjective (((inMap j n).app R).H i) := by
  intro x
  let l := cone.les ((qfree.map j n).app R)
  refine (l.right rfl x).mp ((qfree.project_left _ hj n _).injective ?_)
  rw [map_zero]
  exact (l.left rfl).apply_apply_eq_zero x

lemma kernel (x) :
    ((inMap j n).app R).H i x = 0 ↔ ∃ z, ((qfree.map j n).app R).H i z = x :=
  (cone.les _).mid i x

lemma map_in (s : CommSq j a b k) (x) :
    ((map s n).app R).H i (((inMap j n).app R).H i x) =
      ((inMap k n).app R).H i (((qfree.map b n).app R).H i x) := by
  unfold map inMap
  rw [coneF.map_app, coneF.ι_app, coneF.ι_app]
  exact (DFunLike.congr_fun ((cone.maps _ _ _).comm_g i) x).symm

lemma zero_wt (x : X.obj R) (h : x ∈ Set.range (j.app R)) (q : ℚ) :
    ((inMap j n).app R).H n (wt X n q x) = 0 := by
  obtain ⟨y,rfl⟩ := h
  exact (kernel _).mpr ⟨_, wt_app ..⟩

lemma etIso (s : CommSq j a b k) (h : ExcCut s) (n) : EtIso (map s n) where
  ker {R _ _ _ _} v i x hx := by
    suffices x = 0 from Near.pure (by simp [this])
    obtain ⟨x,rfl⟩ := through (h.top _) x
    rw [map_in] at hx
    obtain ⟨y,hy⟩ := (kernel _).mp hx
    rw [← qfree.project_left b (h.right _) n i x, ← hy]
    clear hy hx x
    induction y using qfree.induction with
    | zero => simp
    | add _ _ _ hx hy => rw [map_add,map_add,map_add,hx,hy,add_zero]
    | gen q y =>
      rw [wt_app]
      by_cases z : k.app R y ∈ Set.range (b.app R)
      · rw [qfree.project_wt _ _ _ z]
        exact zero_wt _ (h.pb _ ⟨y,z.choose_spec.symm⟩) _
      · rw [qfree.project_out _ _ _ z, map_zero]
  lift v i y := by
    refine LocLift.lift ?_ v
    obtain ⟨y,rfl⟩ := through (h.bot _) y
    induction y using qfree.induction with
    | zero => rw [map_zero]; exact LocLift.zero
    | add _ _ _ hx hy => rw [map_add]; exact hx.add hy
    | gen q y =>
      intro S f Ω _ _ _ w
      obtain ⟨z,hz,c⟩ := h.cover (Y.map f y) (RingHom.ker w) (RingHom.ker_isPrime w)
      refine (Near.unit z (show w z ≠ 0 from hz)).mono ?_
      intro T g u
      rw [← Hnaturality, wt_map, Y.map_comp, ConcreteCategory.comp_apply]
      rcases c g u with ⟨⟨x,hx⟩⟩ | hit
      · exact ⟨((inMap j n).app _).H _ (wt X n q x), by rw [map_in, wt_app, hx]⟩
      · exact ⟨0, by rw [map_zero, zero_wt _ hit]⟩

end qrel
end OAI.NumberTheory.Transcendence.MixedTate.DAK
