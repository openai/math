module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.EigerLand
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Recoil
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallMeadow

/-!
# Vector transport under an animator
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}


open CategoryTheory AG
open scoped Matrix

variable {A B : R.Alg}

lemma sprout_map (f : Fan S) {A B : Type} [CommMonoid A] [PerfectRing A R.p]
    [CommMonoid B] [PerfectRing B R.p] {M} [FunLike M A B] [MonoidHomClass M A B]
    (g : M) (t : A) : g (f.sprout t) = f.sprout (g t) := by
  apply (powMulEquiv B (R.p ^ f.k)).injective
  change (_ : B) ^ f.P = (_ : B) ^ f.P
  rw [← map_pow,f.sprout_pow,f.sprout_pow]

def nest : ((i : S.Panel) × S.Seat i) ≃ S.Rung :=
  Equiv.ofBijective (fun p => peg p.1 p.2) (by
    refine ⟨?_,fun r => ?_⟩
    · rintro ⟨⟨i,j⟩,k⟩ ⟨⟨i',j'⟩,k'⟩ e
      obtain e := bijective_toRung.1 e
      cases e; rfl
    · obtain ⟨i,j,rfl⟩ := each_peg r
      exact ⟨⟨i,j⟩,rfl⟩)

def lace {C : Type} (g : ∀ i : S.Panel, S.Seat i → C) (r : S.Rung) : C :=
  g (nest.symm r).1 (nest.symm r).2

lemma row_lace {C : Type} (g : ∀ i : S.Panel, S.Seat i → C) (i) :
    row (lace g) i = g i := by
  funext j
  change lace g (nest ⟨i,j⟩) = _
  rw [lace,nest.symm_apply_apply]

abbrev Vec (S : Shape R) (A : R.Alg) := S.Rung → R.Coord A

def stream (M : S.FlightBoard A) (v : Vec S A) : Vec S A :=
  lace fun i => M i *ᵥ row v i

def lag (f : Fan S) (t : R.Coord A) (i : S.Panel) :=
  f.gnat t * (f.sprout t) ^ (f.b i : ℕ)

variable {l : ℕ∞} (hl : 0 < l)

def light (a : S.Actor l A) (w : Vec S A) : S.Animator l A := ⟨a,0,row w⟩

def gust (f : Fan S) (t : R.Coord A) (u : S.Animator l A) (v : Vec S A) : Vec S A :=
  lace fun i => u.mat hl (f.gnat t) i *ᵥ row v i + lag f t i • u.r i

variable (f : Fan S)

lemma gust_row (t : R.Coord A) (u : S.Animator l A) (v) (i) :
    row (gust hl f t u v) i = u.mat hl (f.gnat t) i *ᵥ row v i + lag f t i • u.r i :=
  row_lace ..

lemma row_ext {C : Type} {v w : S.Rung → C}
    (h : ∀ i, row v i = row w i) : v = w := by
  funext r
  obtain ⟨i,j,rfl⟩ := each_peg r
  exact congrFun (h i) j

lemma gust_sp (u : S.Animator l A) (v) :
    gust hl f 0 u v = stream (u.a.lead hl) v := by
  apply row_ext; intro i
  rw [gust_row,stream,row_lace]
  simp [lag,Animator.mat,Splice.fix]

lemma stream_one (v : Vec S A) :
    stream (Actor.lead 1 hl) v = v := by
  apply row_ext; intro i
  rw [stream,row_lace,Actor.lead_one,Matrix.one_mulVec]

lemma stream_mul {a : S.Actor l A} (ha : a.Fits 0) (b : S.Actor l A) (v : Vec S A) :
    stream ((a*b).lead hl) v = stream (a.lead hl) (stream (b.lead hl) v) := by
  apply row_ext; intro i
  simp only [stream,row_lace,Matrix.mulVec_mulVec,ha.mul_lead]

lemma lag_map (φ : A ⟶ B) (t) (i) :
    (core.map R.p φ).hom (lag f t i) = lag f (R.line.map φ t) i := by
  unfold lag
  rw [map_mul,map_pow,sprout_map]
  exact congrArg₂ (· * ·) (f.gnat_map ..) rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma gust_map (φ : A ⟶ B) (t) (u : S.Animator l A) (v : Vec S A) :
    (R.meadow S.Rung).map φ (gust hl f t u v) =
      gust hl f (R.line.map φ t) (Animator.map φ u) ((R.meadow S.Rung).map φ v) := by
  let p := (core.map R.p φ).hom.toRingHom
  refine row_ext fun i => funext fun j => ?_
  change p (row (gust hl f t u v) i j) = _
  rw [gust_row,gust_row,← f.gnat_map,← Animator.mat_map]
  have eq : p (lag f t i) = lag f (R.line.map φ t) i := lag_map ..
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,
    eq,RingHom.map_mulVec]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma stream_map (φ : A ⟶ B) (a : S.Actor l A) (v) :
    (R.meadow S.Rung).map φ (stream (a.lead hl) v) =
      stream ((Actor.map φ a).lead hl) ((R.meadow S.Rung).map φ v) := by
  refine row_ext fun i => funext fun j => ?_
  change (core.map R.p φ).hom.toRingHom (row (stream (a.lead hl) v) i j) = _
  rw [stream,stream,row_lace,row_lace,← Actor.map_lead,RingHom.map_mulVec]
  rfl

lemma light_map (φ : A ⟶ B) (a : S.Actor l A) (w) :
    Animator.map φ (light a w) = light (Actor.map φ a) ((R.meadow S.Rung).map φ w) :=
  Animator.ext rfl (funext fun _ => map_zero (core.map R.p φ).hom.toRingHom.mapMatrix) rfl

lemma light_row (t) (a : S.Actor l A) (w v) (i) :
    row (gust hl f t (light a w) v) i = a.lead hl i *ᵥ row v i + lag f t i • row w i := by
  simp [gust_row,Animator.mat,light,Splice.fix]

lemma light_okay [PerfectRing A R.p] [IsLocalRing A]
    (T : Trait S) (N : Precision S) {t : R.Coord A} (ht : ¬ IsUnit (core.proj R.p A t))
    {a : S.Actor l A} {e} (ha : a.Fits (T.adjust N t e)) (w) :
    (light a w).Okay hl (f.gnat t) (T.adjust N t e) := by
  let p : R.Coord A ≃+* A := RingEquiv.ofBijective (core.proj R.p A).hom.toRingHom
    (ConcreteCategory.bijective_of_isIso (core.proj R.p A))
  let g := (IsLocalRing.residue A).comp p.toRingHom
  have hz : g t = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr ht
  have h0 : g (f.gnat t) = 0 := by
    by_contra ne
    apply pow_ne_zero (R.p ^ f.g) ne
    rw [← map_pow,f.gnat_pow,hz]
  let : IsLocalHom p.toRingHom := ⟨fun x h => (isUnit_map_iff p x).mp h⟩
  refine ⟨ha, fun i => ?_⟩
  simp only [Animator.mat,light,Splice.fix,Pi.zero_apply,smul_zero,add_zero]
  rw [Matrix.isUnit_iff_isUnit_det,← isUnit_map_iff g,g.map_det,← Matrix.isUnit_iff_isUnit_det]
  refine IsUnit.of_mul_eq_one (g.mapMatrix (a⁻¹.lead hl i)) ?_
  have k := ha.lead_mul hl a⁻¹ (f.gnat_sq_dvd_adjust T N t e) i
  rw [mul_inv_cancel,Actor.lead_one] at k
  rw [← map_mul,← g.mapMatrix.map_one]
  ext j s
  apply sub_eq_zero.mp
  have z := map_dvd g (Splice.cut_eq.mp k j s)
  rw [map_sub,map_mul,h0,zero_mul,zero_dvd_iff] at z
  exact z

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
