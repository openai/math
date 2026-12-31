module

public import OAI.NumberTheory.Langlands.AG.GD.Pane
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Lead
public import OAI.NumberTheory.Langlands.LatticeModifications.Residual

/-!
# Residual panel bundles

At level 1. Pull to any higher level via `Shape.forgetMap`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open CategoryTheory AG

namespace Ground

variable (G : Ground) {A B : G.Alg}

/-- Read the residue of a level one jet. -/
def res₁ (A : G.Alg) : G.Jet 1 A →+* A :=
  (core.proj G.p A).hom.toRingHom.comp (JetRing.residue zero_lt_one)

lemma map_res₁ (φ : A ⟶ B) :
    φ.hom.toRingHom.comp (G.res₁ A) = (G.res₁ B).comp (G.jetMap 1 φ) := by
  apply RingHom.ext
  rintro x
  obtain ⟨x,rfl⟩ := JetRing.of_surjective x
  rw [res₁, res₁, jetMap]
  simp only [RingHom.comp_apply, JetRing.residue_of, JetRing.map_of, WittVector.map_coeff]
  exact congrArg (fun z : G.Coord A ⟶ B => z (x.coeff 0)) (core.map_proj G.p φ).symm

lemma res₁_twist (A : G.Alg) :
    (G.res₁ A).comp (G.twist 1 A) = (pfrob A G.p).comp (G.res₁ A) := by
  apply RingHom.ext
  intro x
  obtain ⟨x,rfl⟩ := JetRing.of_surjective x
  simp only [res₁,twist,RingHom.comp_apply, JetRing.residue_of, JetRing.map_of, WittVector.map_coeff]
  exact map_pow _ _ _

variable {n : ℕ} {E : Type}

def redMat (e : E) : Gauge n E (G.Jet 1 A) →* Matrix (Fin n) (Fin n) A where
  toFun x := (Gauge.map (G.res₁ A) x e).val
  map_one' := by rw [map_one]; rfl
  map_mul' _ _ := by rw [map_mul]; rfl

lemma map_redMat (φ : A ⟶ B) (e : E) (x : Gauge n E (G.Jet 1 A)) :
    (G.redMat e x).map φ.hom = G.redMat e (Gauge.map (G.jetMap 1 φ) x) :=
  congrArg (fun z => (Gauge.map z x e).val) (G.map_res₁ φ)

end Ground

namespace Shape

variable {R : Roster} (S : Shape R) {n : ℕ} {E : Type} {A : R.Alg}

/-- Residue bundle of a frame. -/
def Lead.coin {S : Shape R} (v : S.Lead n E) (e : E) : (S.gd 1).Coin (Fin n) where
  mat g := R.redMat e (v.act g.actor)
  map φ g := by rw [Ground.map_redMat, v.map]; rfl
  comp _ _ _ := by rw [← map_mul, ← map_mul]; rfl
  unit _ := (Group.isUnit _).map _

variable (i : R.I) (j : (S.profile i).Panel)

def vertexCoin (v : (S.profile i).Vertex) (e : R.E) := (S.vertexLead i v).coin e

private lemma residue_across (g : (S.gd 1).arr A) :
    ((S.profile i).step j).Across 0
      (fun e => ((S.srcLead i j).coin e).mat g)
      (fun e => ((S.dstLead i j).coin e).mat g) := by
  have h := ((Changes.Fit.actor g.fits i).edge j).across.map (R.res₁ _)
  have e : R.res₁ A (S.tags 1 0 ⟨i,j⟩) = 0 := by
    change R.res₁ A (R.tag 1 0) = _
    simp [Ground.tag]
    exact ZeroCast.eq_zero ..
  rw [← e]
  exact h

/-- Residue pane in each factor of a step. -/
def pane (e : (S.profile i).Factors j) :
    (S.gd 1).Pane (((S.profile i).step j).High e) where
  src := (S.srcLead i j).coin e
  dst := (S.dstLead i j).coin e
  src_zero g r hr c hc := by
    simpa [hr,hc] using
      ((Step.across_iff_entries _).mp (S.residue_across i j g) e r c).2
  dst_zero g r hr c hc := by
    simpa [hr,hc] using
      ((Step.across_iff_entries _).mp (S.residue_across i j g) e r c).1
  match_diag g r c h := by
    have e' := (Step.across_iff_entries _).mp (S.residue_across i j g) e r c
    by_cases t : ((S.profile i).step j).High e c
    · simpa [h,t] using e'.2
    · simpa [h,t] using e'.1.symm

/-- Panel line: determinant of the high part in the moving factor.
In rational classes this is also minus the low determinant (shown later). -/
@[instance_reducible] def panelLine (j' : S.Panel) : ELine (S.gd 1) :=
  (S.pane j'.1 j'.2 (((S.profile j'.1).step j'.2).factor)).high.line

def srcLift (e : (S.profile i).Factors j) :
    (S.pane i j e).src.Lift ((S.prevLead i j).coin e) where
  mat x := R.redMat e ((x i).before j)
  map _ _ := Ground.map_redMat ..
  act g := by
    have h := congrArg (R.redMat e) (S.pass_before i j g.fits g.src)
    rw [map_mul, map_mul] at h
    exact h.symm

def endLift (e : R.E) :
    ((S.endLead i).coin e).Lift (S.vertexCoin i (Fin.last _) e) where
  mat x := R.redMat e (x i).last
  map _ _ := Ground.map_redMat ..
  act g := by
    have h := congrArg (R.redMat e) (S.pass_last i g.fits g.src)
    rw [map_mul, map_mul] at h
    exact h.symm

lemma unit_srcLift (e : (S.profile i).Factors j) (x : S.atlas 1 A) :
    IsUnit ((S.srcLift i j e).mat x) :=
  (Group.isUnit ((x i).before j)).map (R.redMat e)

lemma unit_endLift (e : R.E) (x : S.atlas 1 A) : IsUnit ((S.endLift i e).mat x) :=
  (Group.isUnit (x i).last).map (R.redMat e)

instance (e : (S.profile i).Factors j) : IsIso (S.srcLift i j e).hom :=
  (S.srcLift i j e).isIso_hom (fun _ => S.unit_srcLift i j e)

instance (e : R.E) : IsIso (S.endLift i e).hom :=
  (S.endLift i e).isIso_hom (fun _ => S.unit_endLift i e)

lemma vertexCoin_succ (t : (S.profile i).Leg) (e : R.E) :
    S.vertexCoin i t.succ e = (S.pane i (.inl t) e).dst := rfl

lemma vertexCoin_zero_mat (e : R.E) (g : (S.gd 1).arr A) :
    (S.vertexCoin i 0 (R.σ e)).mat g =
      (((S.endLead i).coin e).mat g).map (pfrob A R.p) := by
  ext r c
  let x := (S.endLead i).act g.actor
  change R.res₁ A (R.twist 1 A ((x (R.σ.symm (R.σ e))).val r c)) =
    pfrob A R.p (R.res₁ A ((x e).val r c))
  rw [Equiv.symm_apply_apply]
  exact DFunLike.congr_fun (R.res₁_twist A) _

lemma coin_one (e : E) : (1 : S.Lead n E).coin e = 1 :=
  GD.Coin.ext fun _ => map_one _

end Shape
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
