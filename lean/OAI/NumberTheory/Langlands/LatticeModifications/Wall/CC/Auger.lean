module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Breeze
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Activate

/-!
# Small vector errors are gust-adjustable
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}


open _root_.CategoryTheory AG
open scoped Matrix

variable {A B : R.Alg} {l : ℕ∞} (hl : 0 < l)

def proj {G : Ground} (A : G.Alg) : G.Coord A →+* A :=
  (core.proj G.p A).hom.toRingHom

lemma proj_map (φ : A ⟶ B) (x) :
    proj B (R.line.map φ x) = φ (proj A x) :=
  ConcreteCategory.congr_hom (core.map_proj R.p φ) x

lemma proj_inj [PerfectRing A R.p] : Function.Injective (proj A) :=
  (ConcreteCategory.bijective_of_isIso (core.proj R.p A)).1

lemma proj_lead (a : S.Actor ⊤ A) (i : S.Panel) :
    (proj A).mapMatrix ((Actor.lower le_top a).lead hl i) =
      (edge i).rim (Gauge.map WittVector.constantCoeff
        (Gauge.map (R.unjet A) (socket a i))) := by
  have eq : (proj A).comp (JetRing.residue (hl.trans_le le_top)) =
      WittVector.constantCoeff.comp (R.unjet A) := by
    ext v : 1
    obtain ⟨w,rfl⟩ := JetRing.of_surjective v
    rw [RingHom.comp_apply,RingHom.comp_apply,JetRing.residue_of,R.unjet_of]; simp; rfl
  rw [Actor.lead_lower,Actor.lead,RingHom.mapMatrix_apply,Step.map_rim]
  exact congrArg (fun g => (edge i).rim (Gauge.map g (socket a i))) eq

variable {f : Fan S} {e : Season f F} {T : Trait S} {N : Precision S}

def oil (e : Season f F) (i : S.Panel) : unitBall F.K :=
  proj F.ring (lag f (F.coord e.t) i)

def oilBase (e : Season f F) : unitBall F.K :=
  proj F.ring (f.gnat (F.coord e.t))

lemma oilBase_norm (h : e.Active T N) :
    ‖oilBase e‖ = Real.exp (-(f.δ * e.L)) := by
  have eq : oilBase e ^ (R.p ^ f.g) = e.t := by
    refine Eq.trans (map_pow (proj F.ring) _ _).symm ?_
    rw [f.gnat_pow]
    exact F.proj_coord _
  have p : R.p ^ f.g ≠ 0 := pow_ne_zero _ (Nat.Prime.ne_zero Fact.out)
  rw [← pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le p,
    ← norm_pow,eq,h.exp,← Real.exp_nat_mul,mul_neg,Fan.δ,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr p)]

lemma oil_norm (h : e.Active T N) (i) :
    Real.exp (-(e.L/2)) ≤ ‖oil e i‖ := by
  let p : R.Coord F.ring →+* unitBall F.K := proj F.ring
  have eq : oil e i = oilBase e * (f.sprout e.t)^(f.b i:ℕ) := by
    refine Eq.trans (map_mul p _ _) ?_
    rw [map_pow,sprout_map, show p (F.coord e.t) = e.t from F.proj_coord _]; rfl
  rw [eq,norm_mul,oilBase_norm h,norm_pow,h.sprout,← Real.exp_nat_mul,
    ← Real.exp_add,Real.exp_le_exp]
  have bound : f.δ + (f.b i:ℕ) * f.step < 1/2 := by
    linarith [f.δ_small, f.step_small, f.b_mul_small i]
  nlinarith [mul_le_mul_of_nonneg_right bound.le h.L_pos.le]

lemma gust_correct [PerfectRing A R.p] (φ : F.ring ⟶ A) {t}
    (ht : proj A t = φ e.t)
    (a : S.Actor l A) (v : Vec S A) (z : S.Rung → A)
    (hz : ∀ i j, ∃ c : F.ring, row z i j -
      ((proj A).mapMatrix (a.lead hl i) *ᵥ (proj A ∘ row v i)) j = φ (oil e i) * φ c) :
    ∃ w : Vec S F.ring, ∀ r,
      proj A (gust hl f t (light a ((R.meadow S.Rung).map φ w)) v r) = z r := by
  choose c hc using hz
  let w := lace (fun i j => F.coord (c i j))
  refine ⟨w,fun r => ?_⟩
  obtain ⟨i,j,rfl⟩ := each_peg r
  have et : t = R.line.map φ (F.coord e.t) := proj_inj
    (ht.trans (((proj_map ..).trans (congrArg φ (F.proj_coord _))).symm))
  have oil' : proj A (lag f t i) = φ (oil e i) := by
    rw [et,← lag_map]; exact proj_map ..
  have cu : proj A (row ((R.meadow S.Rung).map φ w) i j) = φ (c i j) := by
    refine (proj_map φ (row w i j)).trans (congrArg φ ?_)
    unfold w; erw [row_lace]; exact F.proj_coord _
  change proj A (row (gust hl f t _ v) i j) = row z i j
  erw [light_row,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,cu,oil',
    ← hc,RingHom.map_mulVec]
  exact add_sub_cancel ..

lemma gust_site (h : e.Active T N)
    {x y : Cradle e} (hy : x.second.strings = y.second.strings)
    {q : S.inputs F.ring} (hq : e.C.At (Scene.qVal q))
    {a : S.Actor ⊤ F.ring} (ha : a.Fits q)
    (act : x.x.act ((e.C.clutch hq).changeActor ha) = y.x)
    {t} (ht : proj F.ring t = e.t) (v : Vec S F.ring)
    (hv : ∀ r, proj F.ring (v r) = x.vec r) :
    ∃ w, ∀ r, proj F.ring (gust hl f t (light (Actor.lower le_top a) w) v r) = y.vec r := by
  have tr : Transfer x.x y.x (Changes.map (R.unjet F.ring) a) :=
    ⟨Changes.Fit.map ha _ (fun _ => (e.C.clutch hq).unjet ..), fun i => congrFun act i⟩
  suffices hz : ∀ i j, oil e i ∣ row y.vec i j -
      ((proj F.ring).mapMatrix ((Actor.lower le_top a).lead hl i) *ᵥ
        ((proj F.ring) ∘ row v i)) j by
    obtain ⟨w,hw⟩ := gust_correct hl (e:=e) (𝟙 _) ht _ v _ hz
    exact ⟨_,hw⟩
  intro i j
  refine dvd_trans (ball_dvd (h.exp.le.trans ((Real.exp_le_exp.mpr
    (by linarith [h.L_pos])).trans (oil_norm h i)))) ?_
  rw [proj_lead,show (proj F.ring) ∘ row v i = row x.vec i from funext fun _ => hv _]
  exact vec_transfer h tr hy i j

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
