module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.XRule
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XRelative

/-!
# The lattice model of H¹ on cells

`bettiRule` for a single algebraic group;
`Labels.bettiRule` for a relative cell.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open Cell Betti
variable [ExpTheory]

section Single

variable {S : Scheme.{0}} {G H : AGp S} {s : S.pt ℂ}

/-- The single-cell identification of cohomology, landing on `G.pt`. -/
abbrev singlePt (G : AGp S) (s : S.pt ℂ) (R : Type) [Ring R] (n : ℤ) :
    (single G.alg).HB s R n ≃ₗ[R] cohom R (G.pt s) n :=
  singleB s R n G.alg

omit [ExpTheory] in
lemma singlePt_pull {R : Type} [Ring R] (f : G ⟶ H) (n : ℤ) (c) :
    G.singlePt s R n (pullB s R n (singleMap f.alg) c) =
    pullH R ⟨_, continuous_pt f s⟩ n (H.singlePt s R n c) := by
  let F : C(G.pt s, H.pt s) := f.alg.an s
  have he : (⟨_, continuous_pt f s⟩ : C(G.pt s, H.pt s)) = F :=
    ContinuousMap.ext fun x => (alg_pt f (G.rawEquiv s x)).symm
  rw [he]
  exact singleB_pullB ..

omit [ExpTheory] in
lemma singlePt_post {R T : Type} [Ring R] [Ring T] (f : R →+ T) (n : ℤ)
    (c : (single G.alg).HB s R n) :
    G.singlePt s T n ((single G.alg).postS (SFT.anFunctor s) n f c) =
    (post _ f).H n (G.singlePt s R n c) :=
  singleS_postS (SFT.anFunctor s) _ f c

def bettiRule (G : AGp S) (s : S.pt ℂ) [PreconnectedSpace (G.pt s)] :
    BettiRule s (single G.alg) (G.incQ s) where
  baseChange := G.incQ_baseChange s
  Z {R} _ := G.singlePt s R 1 ≪≫ₗ (G.hBetti s (A := R)).toLinearEquiv (R := R) hBetti_smul
  Z_post {R T} _ _ f c v := by
    change G.hBetti s (G.singlePt s T 1 _) v = f (G.hBetti s (G.singlePt s R 1 c) v)
    rw [singlePt_post, hBetti_post]

variable [PreconnectedSpace (G.pt s)] {R : Type} [Ring R]

lemma Z_bettiRule (c : (single G.alg).HB s R 1) :
    (G.bettiRule s).Z c = G.hBetti s (G.singlePt s R 1 c) := rfl

lemma Q_bettiRule [Algebra ℚ R] (c : (single G.alg).HB s R 1) :
    (G.bettiRule s).Q c = G.hBettiQ s (G.singlePt s R 1 c) := rfl

lemma bettiRule_comm [PreconnectedSpace (H.pt s)] (f : G ⟶ H) :
    (G.bettiRule s).Comm (H.bettiRule s) (singleMap f.alg) (f.dZ s) := by
  intro R _ c v
  rw [Z_bettiRule, Z_bettiRule, singlePt_pull]
  exact hBetti_pull_pt ..

/-- Cohomology basis dual to a marking. -/
def Mark.betti {ι : Type*} [DecidableEq ι] [Finite ι] (m : G.Mark s ι) :
    Module.Basis ι ℚ ((single G.alg).HB s ℚ 1) :=
  (G.bettiRule s).basis m.basisRat

lemma Mark.betti_eval {ι : Type*} [DecidableEq ι] [Finite ι] (m : G.Mark s ι) (i : ι)
    (x : G.latticeQ s) :
    G.hBettiQ s (G.singlePt s ℚ 1 (m.betti i)) x = m.basisRat.repr x i := by
  rw [← Q_bettiRule, betti, BettiRule.Q_basis_apply]

end Single

namespace Labels
open scoped TensorProduct
open SFT
variable {k : Type} [CommRing k] {G H : AGp (Sp k)}
variable {ι : Type} [DecidableEq ι] [Finite ι]
variable (L : Labels ι) (j : (ι → ℤ) →+ G.ratPt) (s : (Sp k).pt ℂ)

abbrev cell := G.alg.markCell (L.markers j)

abbrev cellIn : single G.alg ⟶ L.cell j :=
  inCone (singleMap (markMap (L.markers j)))

/-- The pair-cell identification of cohomology, landing on `G.pt`. -/
abbrev pairAn (R : Type) [Ring R] (n : ℤ) :
    (L.cell j).HB s R n ≃ₗ[R] relCohom R (L.an j s) n :=
  pairB s R n (markMap (L.markers j))

omit [ExpTheory] in
lemma pairAn_post {R T : Type} [Ring R] [Ring T] (f : R →+ T) (n : ℤ)
    (c : (L.cell j).HB s R n) :
    L.pairAn j s T n ((L.cell j).postS (anFunctor s) n f c) =
    (relPost _ f).H n (L.pairAn j s R n c) :=
  pairS_postS (anFunctor s) _ _ f c

omit [ExpTheory] in
lemma singlePt_pull_cellIn {R : Type} [Ring R] (n : ℤ) (c : (L.cell j).HB s R n) :
    G.singlePt s R n (pullB s R n (L.cellIn j) c) =
    πH R (L.an j s) n (L.pairAn j s R n c) :=
  (πH_pairB s R _ _ c).symm

variable [PreconnectedSpace (G.pt s)]

def bettiRule : BettiRule s (L.cell j) (TensorProduct.mk ℤ ℚ (G.Lambda j s) 1) where
  baseChange := TensorProduct.isBaseChange ..
  Z {R} _ := L.pairAn j s R 1 ≪≫ₗ (L.hRel j s (A := R)).toLinearEquiv (R := R) (L.hRel_smul j s)
  Z_post {R T} _ _ f c x := by
    change L.hRel j s (L.pairAn j s T 1 _) x = f (L.hRel j s (L.pairAn j s R 1 c) x)
    rw [pairAn_post, hRel_post]

variable {R : Type} [Ring R]

lemma Z_bettiRule (c : (L.cell j).HB s R 1) :
    (L.bettiRule j s).Z c = L.hRel j s (L.pairAn j s R 1 c) := rfl

lemma comm_cellIn :
    (G.bettiRule s).Comm (L.bettiRule j s) (L.cellIn j) (Lambda.incl G j s) := by
  intro R _ c v
  rw [AGp.Z_bettiRule, Z_bettiRule, singlePt_pull_cellIn]
  exact (L.hRel_incl j s _ v).symm

lemma comm_markCellMap [PreconnectedSpace (H.pt s)] (j' : (ι → ℤ) →+ H.ratPt)
    (f : G ⟶ H) (hf : ∀ a, L.markers j a ≫ f.alg = L.markers j' (id a))
    (d : G.Lambda j s →ₗ[ℤ] H.Lambda j' s)
    (hd : ∀ x, (d x).log = f.d s x.log)
    (hu : ∀ x, (d x).u = x.u) :
    (L.bettiRule j s).Comm (L.bettiRule j' s) (markCellMap f.alg id hf) d := by
  let F : C(G.pt s, H.pt s) := f.alg.an s
  have hF (x) : F x = f.pt s x := alg_pt f (G.rawEquiv s x)
  let g : C(Points ι s, Points ι s) := (markReindex _ id).an s
  have hg (a) : g a = a := by unfold g; rw [markReindex_id]; rfl
  have w : F.comp (L.an j s) = (L.an j' s).comp g :=
    SFT.Hom.anSquare s (markMap_square _ _ hf)
  intro R _ c x
  have eq : L.pairAn j s R 1 (pullB s R 1 (markCellMap f.alg id hf) c) =
      (relPull R (L.an j s) (L.an j' s) F g w).H 1 (L.pairAn j' s R 1 c) :=
    pairB_pullB s R 1 _ _ _ _ (markMap_square _ _ hf) c
  rw [Z_bettiRule, Z_bettiRule, eq]
  induction x using L.induction j s with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | @path a b p =>
    let q : Path (L.an j' s (g a)) (L.an j' s (g b)) :=
      (p.map F.continuous).cast (DFunLike.congr_fun w.symm a) (DFunLike.congr_fun w.symm b)
    have h : d (L.lam j s p) = L.lam j' s q := by
      apply Lambda.ext
      · rw [hd, log_lam, log_lam, ← pathLog_pt]
        exact pathLog_congr fun _ => (hF _).symm
      · rw [hu, u_lam, u_lam, hg, hg]
    rw [h, hRel_lam, hRel_lam]
    exact relValue_pull _ _ _ _ _ p q (fun _ => rfl) _

end Labels

end OAI.NumberTheory.Transcendence.AGp

namespace OAI.NumberTheory.Transcendence.OneMotive

variable {k : Type} [Field k]

/-- Labels giving `M.markers`, also the vector extension markers. -/
def labels (M : OneMotive k) : AGp.Labels (Fin M.r) where
  index := M.index
  index_none := rfl
  index_some _ := rfl

end OAI.NumberTheory.Transcendence.OneMotive
