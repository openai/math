module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallScreen
public import OAI.NumberTheory.Langlands.LatticeModifications.Residual

/-!
# Fully marked points
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape CategoryTheory

variable {R : Roster} {S : Shape R} {A B C : R.Alg}

/-- Full raw atlas and a mark in every slot. -/
@[ext]
structure Badge (S : Shape R) (A : R.Alg) where
  data : S.atlas ⊤ A
  g : R.I → R.RatGauge A
  mark (i) : S.Mark data i (g i)

namespace Badge

variable (b : Badge S A)

def inspector := Inspector.ofMark b.g b.mark

def map (φ : A ⟶ B) : Badge S B :=
  ⟨_, _, fun i => (b.mark i).map φ⟩

@[simp] lemma map_data (φ : A ⟶ B) : (b.map φ).data = (S.atlas ⊤).map φ b.data := rfl

@[simp] lemma map_g (φ : A ⟶ B) (i) : (b.map φ).g i = R.ratMap φ (b.g i) := rfl

@[simp] lemma map_id : b.map (𝟙 A) = b :=
  Badge.ext ((S.atlas ⊤).map_id _) (funext fun _ => R.ratMap_id _)

lemma map_comp (φ : A ⟶ B) (ψ : B ⟶ C) :
    b.map (φ ≫ ψ) = (b.map φ).map ψ :=
  Badge.ext ((S.atlas ⊤).map_comp ..) (funext fun _ => R.ratMap_comp ..)

lemma map_inspector (φ : A ⟶ B) : b.inspector.map φ = (b.map φ).inspector :=
  Inspector.ext rfl (fun _ _ _ _ => R.ratMap_comp ..)

instance : MulAction R.JAll (Badge S A) where
  smul j b := ⟨_, _, fun i => (b.mark i).shift (j i)⟩
  one_smul b := Badge.ext rfl (funext fun i => by
    change R.ratConst _ 1 * _ = _
    rw [map_one, one_mul])
  mul_smul _ _ b := Badge.ext rfl (funext fun i => by
    change R.ratConst _ (_ * _) * _ = _
    rw [map_mul,mul_assoc]; rfl)

@[simp] lemma smul_data (j : R.JAll) : (j • b).data = b.data := rfl

lemma smul_g (j : R.JAll) i : (j • b).g i = R.ratConst A (j i) * b.g i := rfl

lemma map_smul (φ : A ⟶ B) (j : R.JAll) : (j • b).map φ = j • b.map φ :=
  Badge.ext rfl (funext fun _ => by rw [map_g, smul_g, map_mul,R.ratMap_ratConst]; rfl)

lemma smul_inspector (j : R.JAll) : (j • b).inspector = j • b.inspector :=
  Inspector.ext rfl (by
    intro B _ f i _ _
    exact congrArg (fun b : Badge S B => b.g i) (b.map_smul f j))

def act (a : S.Actor ⊤ A) (h : a.Fits 0) : Badge S A :=
  ⟨_, _, fun i => (b.mark i).act h⟩

lemma act_data (a h) : (b.act a h).data = h.act b.data := rfl

lemma act_g (a h i) : (b.act a h).g i = b.g i * (Actor.close i a)⁻¹ := rfl

lemma act_one : b.act 1 (Actor.fits_one _) = b :=
  Badge.ext (Actor.Fits.act_one ..) (funext fun _ => by rw [act_g,map_one,inv_one,mul_one])

lemma act_mul (a a' : S.Actor ⊤ A) (h : a.Fits 0) (h' : a'.Fits 0) :
    b.act (a*a') (h.mul h') = (b.act a' h').act a h :=
  Badge.ext (h.act_mul ..) (funext fun _ => by rw [act_g,act_g,act_g,map_mul,mul_inv_rev,mul_assoc])

lemma act_smul (a h) (j : R.JAll) : (j • b).act a h = j • b.act a h :=
  Badge.ext rfl (funext fun _ => mul_assoc ..)

lemma map_act (a h) (φ : A ⟶ B) :
    (b.act a h).map φ = (b.map φ).act (Actor.map φ a) (h.map_zero φ) :=
  Badge.ext (h.map_act_zero ..) (funext fun _ => by rw [
    map_g, act_g, map_mul, map_inv, Actor.map_close]; rfl)

lemma act_inspector (a h) : (b.act a h).inspector = h.actInspector b.inspector :=
  Inspector.ext rfl (by
    intro B _ f i _ _
    exact congrArg (fun b : Badge S B => b.g i) (b.map_act a h f))

def low (l : ℕ∞) : S.atlas l A := (S.forget le_top).app b.data

lemma low_act (a h l) : (b.act a h).low l = (h.lower le_top).act (b.low l) :=
  h.forget_act ..

lemma low_map (φ : A ⟶ B) (l) : (b.map φ).low l = (S.atlas l).map φ (b.low l) :=
  (S.forget _).naturality ..

lemma forget_low {m l} (h : m ≤ l) : (S.forget h).app (b.low l) = b.low m :=
  S.forget_forget ..


lemma act_congr {b b' : Badge S A} {a a' : S.Actor ⊤ A} {h h'}
    (e : b = b') (e' : a = a') : b.act a h = b'.act a' h' := by cases e; cases e'; rfl

lemma act_inv (a h) : (b.act a h).act a⁻¹ h.inv = b := by
  rw [← act_mul]
  exact (act_congr rfl (inv_mul_cancel a)).trans (act_one b)

/-- Marking changes realizable by reframing. -/
def stabilizer : Subgroup R.JAll where
  carrier := { j | ∃ a h, j • b = b.act a h }
  one_mem' := ⟨1, Actor.fits_one _, by rw [one_smul, act_one]⟩
  mul_mem' := by
    rintro i j ⟨a,h,e⟩ ⟨a',h',e'⟩
    refine ⟨a'*a,h'.mul h, ?_⟩
    rw [mul_smul,e', ← act_smul,e,act_mul]
  inv_mem' := by
    rintro i ⟨a,h,e⟩
    refine ⟨a⁻¹,h.inv, ?_⟩
    apply inv_smul_eq_iff.mpr
    rw [← act_smul,e,act_inv]

end Badge

variable {O : Layer S}

namespace Special

lemma input_zero (X : Special O) (x : X.space A) : X.input.app x = 0 :=
  (X.equivariant.inputs x).symm

def fullAct (X : Special O) : Reframe ⊤ (S.zeroInput X.space) where
  act a x h := X.act.act (Actor.lower le_top a) x (by rw [input_zero]; exact h.lower _)
  app_act _ _ _ := rfl
  map_act _ _ _ _ := (X.act.map_act ..).trans (X.act.act_congr (Actor.lower_map ..).symm rfl)
  act_one _ := (X.act.act_congr (map_one _) rfl).trans (X.act.act_one _)
  act_mul a b x ha hb := (X.act.act_congr (map_mul ..) rfl).trans
    (X.act.act_mul _ _ x (by rw [input_zero]; exact ha.lower _) _)

end Special

@[ext]
structure RootPt (X : Special O) (A : R.Alg) where
  badge : Badge S A
  pt : X.space A
  low : badge.low O.level = X.base.app pt

namespace RootPt

variable {X : Special O} (x : RootPt X A)

def map (φ : A ⟶ B) : RootPt X B :=
  ⟨x.badge.map φ, X.space.map φ x.pt, by rw [Badge.low_map,x.low,X.base.naturality]⟩

instance : MulAction R.JAll (RootPt X A) where
  smul j x := ⟨j • x.badge, x.pt, x.low⟩
  one_smul _ := RootPt.ext (one_smul _ _) rfl
  mul_smul _ _ _ := RootPt.ext (mul_smul ..) rfl

def act (a : S.Actor ⊤ A) (h : a.Fits 0) : RootPt X A where
  badge := x.badge.act a h
  pt := X.fullAct.act a x.pt h
  low := by
    rw [Badge.low_act,x.low]
    exact (X.equivariant_base.act _ _ (by rw [X.input_zero]; exact h.lower _)).symm

lemma map_act (a h) (φ : A ⟶ B) :
    (x.act a h).map φ = (x.map φ).act (Actor.map φ a) (h.map_zero φ) :=
  RootPt.ext (x.badge.map_act ..) (X.fullAct.map_act φ a x.pt h)

lemma act_one : x.act 1 (Actor.fits_one _) = x :=
  RootPt.ext (x.badge.act_one) (X.fullAct.act_one _)

lemma act_mul (a a' : S.Actor ⊤ A) (h : a.Fits 0) (h' : a'.Fits 0) :
    x.act (a*a') (h.mul h') = (x.act a' h').act a h :=
  RootPt.ext (x.badge.act_mul ..) (X.fullAct.act_mul a a' x.pt h h')

lemma act_smul (a h) (j : R.JAll) : (j • x).act a h = j • x.act a h :=
  RootPt.ext (x.badge.act_smul ..) rfl

lemma act_inv (a h) : (x.act a h).act a⁻¹ h.inv = x :=
  RootPt.ext (x.badge.act_inv ..) (X.fullAct.act_inv (a:=a) (x:=x.pt) (h:=h) (k:=h.inv))

/-- Marking changes realizable by reframing. -/
def stabilizer : Subgroup R.JAll where
  carrier := { j | ∃ a h, j • x = x.act a h }
  one_mem' := ⟨1, Actor.fits_one _, by rw [one_smul, act_one]⟩
  mul_mem' := by
    rintro i j ⟨a,h,e⟩ ⟨a',h',e'⟩
    refine ⟨a'*a,h'.mul h, ?_⟩
    rw [mul_smul,e', ← act_smul,e,act_mul]
  inv_mem' := by
    rintro i ⟨a,h,e⟩
    refine ⟨a⁻¹,h.inv, ?_⟩
    apply inv_smul_eq_iff.mpr
    rw [← act_smul,e,act_inv]


lemma stabilizer_le : x.stabilizer ≤ x.badge.stabilizer := by
  rintro j ⟨a,h,e⟩
  exact ⟨a,h,congrArg RootPt.badge e⟩

variable [PerfectRing A R.p] {D : Setting R} (r : Reading D O)

def event : Set D.Stone :=
  { d | r.pick x.badge.inspector d = X.map.app x.pt }

lemma event_clopen : IsClopen (x.event r) := by
  refine ⟨?_,r.lc _ _⟩
  apply isOpen_compl_iff.mp
  exact isOpen_iff_forall_mem_open.mpr fun d hd =>
    ⟨_,fun _ e e' => hd (Eq.trans (Eq.symm e) e'),r.lc x.badge.inspector (r.pick x.badge.inspector d),rfl⟩

lemma mem_event_smul (j : R.JAll) (d : D.Stone) :
    d ∈ (j • x).event r ↔ MulOpposite.op j • d ∈ x.event r := by
  change r.pick (j • x.badge).inspector d = _ ↔ _
  rw [Badge.smul_inspector,r.shift]
  rfl

lemma event_subset_act (a h) : x.event r ⊆ (x.act a h).event r := by
  intro d hd
  change r.pick _ _ = _
  rw [show (x.act a h).badge = x.badge.act a h from rfl, Badge.act_inspector,← r.reframe]
  exact (O.spAct.act_congr rfl hd).trans
    (X.equivariant.act _ _ (by rw [X.input_zero]; exact h.lower _)).symm

lemma event_act (a h) : (x.act a h).event r = x.event r :=
  Set.Subset.antisymm (by
    have := (x.act a h).event_subset_act r a⁻¹ h.inv
    rwa [act_inv] at this) (x.event_subset_act ..)

lemma fixed_event (j : R.JAll) (hj : j ∈ x.stabilizer) :
    (MulOpposite.op j • ·) ⁻¹' (x.event r) = x.event r := by
  obtain ⟨a,h,e⟩ := hj
  ext d
  rw [Set.mem_preimage, ← mem_event_smul,e,event_act]

end RootPt
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
