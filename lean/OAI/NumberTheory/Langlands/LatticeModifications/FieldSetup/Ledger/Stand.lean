module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.Encore
public import OAI.NumberTheory.Langlands.LatticeModifications.Pose
public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics

/-! Pose trajectories in ledger coordinates. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger

open Tori ArithmeticShtukas.Pulse Matrix
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {J : Type}
local notation "R" => FrameC p

lemma ord_red_p (x : R) (k : ℤ)
    (hx : Witt.Frame.red _ _ x = ((Witt.Laurent.pu _ _) ^ k).val) :
    Fr.ord x = k := by
  rw [Fr.ord, hx]
  change sInf {i | (Witt.Laurent.pz p (resField (Tilt p (Cp p))) k).digit i ≠ 0} = _
  rw [←mul_one (Witt.Laurent.pz _ _ _)]
  simp only [Witt.Laurent.digit_pz_mul, Witt.Laurent.digit_one]
  simp [sub_eq_zero]

lemma vertexDeg_powv (y : DVec S.n S.Emb Rˣ) (d : Cochar S.n S.Emb)
    (h : vmap red y = powv (Witt.Laurent.pu _ _) d) :
    Scope.vertexDeg (dg y) = trace d := by
  have hh (σ : S.Emb) : Fr.deg (dg y σ) = ∑ j, d σ j := by
    apply ord_red_p
    change Witt.Frame.red _ _ (Matrix.det (gdiag (y σ)).val) = _
    rw [val_gdiag, det_diagonal, map_prod, zpow_finset_sum]
    change _ = Units.coeHom _ (∏ j, _)
    rw [map_prod]
    exact Finset.prod_congr rfl (fun j _ => congrArg Units.val (congrFun (congrFun h σ) j))
  simp only [Scope.vertexDeg, hh]
  exact Equiv.sum_comp S.idxEmb (fun σ => ∑ j, d σ j)

/-- Diagonal twist law, phrased using `FF`. -/
def Refracts (l : S.Scope p) : Prop :=
  ∀ (k : ℤ) (x y : DVec S.n S.Emb Rˣ),
    let f := vfrob (l.perm ^ k) (FF ^ k)
    Coil.twist p k (l.combine (dg x, dg y)) = l.combine (dg (f x), dg (f y))

lemma combine_dg (x y : DVec S.n S.Emb Rˣ) :
    l.combine (dg x, dg y) = l.stripes (S.wd x y) := by
  change l.Bf⁻¹ * S.splitW _ * (l.Bf⁻¹)⁻¹ = _
  rw [splitW_diag, inv_inv, l.stripes_eq]

variable (L : S.Ledger J) (T : l.Stop J)
variable (Z : S.clock.Panel → (FrameC p)ˣ)
variable (aux : (i : S.clock.Aux) → Fr p (Fin (S.aux.dim i + 1)))

/-- Explicit plate, suitable also for families. -/
def stand : l.Plate T.a T.s where
  h := L.shifted T.x
  z := Z
  vertex v := dg (L.path T (Z ∘ Sum.inl) (L.tip T (Z ∘ Sum.inl)) v)
  aux := aux

variable {L} {B : Finset Nat.Primes}

lemma stand_degree [DiagLaw] (h : L.OK B) (hz : Clean (Z ∘ Sum.inl)) :
    (L.stand T Z aux).degree = trace (-L.D T) := by
  unfold Scope.Plate.degree stand
  dsimp only
  rw [path, passed_final, vertex_final]
  exact vertexDeg_powv _ _ (tip_isEnd T h hz).image

lemma stand_at (hr : Refracts l) (d' u) :
    (L.stand T Z aux).mainAt (Cursor.main (T.a.arr T.s) p d' u) =
      l.stripes (L.nonscalar T FF (Z ∘ Sum.inl) (L.tip T (Z ∘ Sum.inl)) d' u) := by
  unfold Scope.Plate.mainAt stand
  dsimp only
  rw [hr, combine_dg]
  rfl

theorem stand_path [ReflexLaws] [DiagLaw] (hr : Refracts l) (h : L.OK B)
    (hz : Clean (Z ∘ Sum.inl)) {d d'} (hat : L.At T d d') (j) :
    (L.stand T Z aux).path d' none j = (L.track T d d' (Z ∘ Sum.inl)).shift j := by
  let X := L.stand T Z aux
  have ha : X.adjust d' = L.adjust d := by
    dsimp only [X, Scope.Plate.adjust]
    rw [stand_degree _ _ _ h hz]
    exact adjust_folded h hat
  have e : X.main d' = L.track T d d' (Z ∘ Sum.inl) := by
    rw [Scope.Plate.main, track]
    congr 1
    · rw [Scope.Plate.mainΛ, ha]
      rfl
    · funext u
      rw [Scope.Plate.mainM, mul_assoc]
      have he : L.tone T d' (Z ∘ Sum.inl) u =
          (fun _ => Coil.main d' X.z u) *
            L.nonscalar T FF (Z ∘ Sum.inl) (L.tip T (Z ∘ Sum.inl)) d' u := rfl
      rw [he, map_mul, l.stripes_const]
      dsimp only [X]
      rw [stand_at _ _ _ hr]
      rfl
  rw [←e]
  rfl

lemma fits (h : L.OK B) (hat : L.reads T) : l.Fits T.a (L.c T) (L.D T) where
  steps i := by
    rw [hat i]
    exact (h.steps i).map _
  degree := goodD T h

open MGL

theorem track_pose [ReflexLaws] [DiagLaw] [HaveKinematics]
    (hr : Refracts l) (h : L.OK B) {d d'} (hat : L.At T d d')
    (q : l.Quake) (hs : q.shape = T.a)
    (A : Stave S.aux ℤ) (x : q.Pair)
    (hx : q.IsPose (L.c T) (L.D T) A (toAuto (L.shifted T.x)) x) (j) :
    ((L.track T d d' q.z).shift j).Fully ((x.site T.s).path d' none j) 1 := by
  obtain ⟨a,tag⟩ := q
  change a = _ at hs
  subst a
  let q : l.Quake := ⟨T.a, tag⟩
  let Z := fun i => (q.tag i).z
  let b := fun i => q.diagAux A i ()
  have ht := stand_path T Z b hr h q.clean hat j
  change ((L.track T d d' (Z ∘ Sum.inl)).shift j).Fully _ _
  rw [←ht]
  apply l.kinematics.repr (q := q)
  · constructor
    · exact fun _ => rfl
    · exact fun v => (hx.lat _ v).symm
    · exact fun i => (hx.aux _ i).symm
  · exact hx.label.symm

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger
