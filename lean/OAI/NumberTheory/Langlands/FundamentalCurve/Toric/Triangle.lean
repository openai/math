module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Screen
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Three-variable bracket passage

* V-U bracket and V-H Frobenius bracket imply U-H Frobenius bracket.

Here H is the wider (high) factor. All assertions in probe filters,
hence transferable on arbitrary subobjects, not just product cuts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

namespace Triangle

open OC Filter AddMonoidAlgebra

variable {s : Scale} {R : Type} [CommRing R]

abbrev Three := PairN × Two

def vVar : R[Three] × R[Three] := pairMap injL vars
def uVar : R[Three] × R[Three] := pairMap injR leftV
def hVar : R[Three] × R[Three] := pairMap injR rightV

abbrev cube (s : Scale) (a b c : ℝ) := (line s a).tensor (plane s b c)

def cb (s : Scale) (a b c : ℝ) : Box (cube s a b c) Three :=
  rect (seg s a) (rect (seg s b) (seg s c))

section
variable (X Y Z : Space s)

def regroup : Mat (X.tensor (Y.tensor Z)) ((X.tensor Y).tensor Z) R :=
  Mat.ofFn (fun _ => (Equiv.prodAssoc ..).symm)

lemma regroup_eq : regroup (R := R) X Y Z = Mat.transpose (Mat.assoc X Y Z) := by
  classical
  ext i ⟨⟨x, y⟩, z⟩ ⟨x', y', z'⟩
  simp [regroup, Mat.transpose, Mat.assoc, Mat.ofFn_apply]

  simp [eq_comm, and_assoc]

def switch : Mat (X.tensor (Y.tensor Z)) (X.tensor (Z.tensor Y)) R :=
  Mat.ofFn (fun _ => (Equiv.refl _).prodCongr (Equiv.prodComm ..))

lemma switch_eq : switch (R := R) X Y Z = Mat.tensor (Mat.id X) (Mat.braid Y Z) := by
  classical
  ext i ⟨x, z, y⟩ ⟨x', y', z'⟩
  simp [switch, Mat.braid, Mat.ofFn_apply, Mat.tensor_apply, Mat.id_apply, Matrix.one_apply]
  by_cases e : x = x'
  · simp [e, eq_comm]
  · simp [e, Ne.symm e]

end

variable {a b c a' b' c' t : ℝ} {q : ℕ}

/-- Act on V,U. -/
def vu (A : Mat (plane s a b) (plane s a' b') R) :
    Mat (cube s a b c) ((plane s a' b').tensor (line s c)) R :=
  Mat.seq (regroup _ _ _) (Mat.tensor A (Mat.id _))

/-- Act on V,H. -/
def vh (A : Mat (plane s a c) (plane s a' c') R) :
    Mat (cube s a b c) ((plane s a' c').tensor (line s b)) R :=
  Mat.seq (switch _ _ _) (vu A)

/-- Act on U,H. -/
def uh (A : Mat (plane s b c) (plane s b' c') R) :
    Mat (cube s a b c) (cube s a b' c') R :=
  Mat.tensor (Mat.id _) A

private def regroupE : Two × PairN ≃+ Three := AddEquiv.prodAssoc
private def switchE : Three ≃+ Three :=
  (AddEquiv.refl _).prodCongr AddEquiv.prodComm

private lemma pair_mk {S : Type} [CommRing S] (σ : R →+* S) (x y : R) :
    pairMap σ (x, y) = (σ x, σ y) := rfl

private lemma regroupE_v :
    pairMap (mapDomainRingHom R regroupE.toAddMonoidHom) (pairMap injL leftV) = vVar := by
  simp only [leftV, vVar, vars, pair_mk, injL_single, embed_single]
  rfl

private lemma regroupE_u :
    pairMap (mapDomainRingHom R regroupE.toAddMonoidHom) (pairMap injL rightV) = uVar := by
  simp only [uVar, leftV, rightV, vars, pair_mk, injL_single, injR_single, embed_single]
  rfl

private lemma switchE_v :
    pairMap (mapDomainRingHom R switchE.toAddMonoidHom) vVar = vVar := by
  simp only [vVar, vars, pair_mk, injL_single, embed_single]
  rfl

private lemma switchE_h :
    pairMap (mapDomainRingHom R switchE.toAddMonoidHom) uVar = hVar := by
  simp only [uVar, hVar, leftV, rightV, vars, pair_mk, injL_single, injR_single, embed_single]
  rfl

lemma vu_code (ht : 0 ≤ t) (ha : a - t = a') (hb : b - q * t = b') :
    ∃ B, Codes (cb s a b c) B (vu (brM s a b a' b' q t))
      (bar s (vVar (R := R)) (uVar ^ q) t) := by
  rw [← regroupE_v, ← regroupE_u, ← map_pow, ← map_pow]
  unfold vu regroup
  exact ((br_code (R := R) ht ha hb).bar_left (seg s c)).bar_perm (c := cb s a b c) regroupE
    (fun _ => (Equiv.prodAssoc ..).symm) (by intros; rfl)

lemma vh_code (ht : 0 ≤ t) (ha : a - t = a') (hc : c - q * t = c') :
    ∃ B, Codes (cb s a b c) B (vh (brM s a c a' c' q t))
      (bar s (vVar (R := R)) (hVar ^ q) t) := by
  obtain ⟨B, hB⟩ := vu_code (R := R) (c := b) (s := s) ht ha hc
  rw [← switchE_v, ← switchE_h, ← map_pow]
  unfold vh switch
  exact hB.bar_perm (c := cb s a b c) switchE
    (fun _ => (Equiv.refl _).prodCongr (Equiv.prodComm ..)) (by intros; rfl)

lemma uh_code (ht : 0 ≤ t) (hb : b - t = b') (hc : c - q * t = c') :
    Codes (cb s a b c) (cb s a b' c') (uh (brM s b c b' c' q t))
      (bar s (uVar (R := R)) (hVar ^ q) t) := by
  rw [hVar, ← map_pow]
  exact (br_code ht hb hc).bar_right (seg s a)

variable {L : Type} [Preorder L] [Bot L] {P : Lab (cube s a b c) R L} {U : L}
variable {d e : ℝ}

/-- Pass from V-U and V-H to U-H. -/
lemma bridge (hd : 0 ≤ d) (he : 0 ≤ e) (ht : d + e ≤ t) (ha : t < a)
    (hvu : P.Sees U (cb s a b c) (bar s vVar uVar d))
    (hvh : P.Sees U (cb s a b c) (bar s vVar (hVar ^ q) e)) :
    P.Sees U (cb s a b c) (bar s uVar (hVar ^ q) t) := by
  have ht0 : 0 ≤ t := (add_nonneg hd he).trans ht
  refine hvu.flip.through hvh hd he ht (uh_code ht0 rfl rfl) ?_
  exact (Room.seg ha ht0).left _

abbrev board (s : Scale) (a b c : ℝ) := Wire.pair (bin s a) (pair s b c)
abbrev flat (s : Scale) (a b c : ℝ) := Wire.pair (pair s a b) (bin s c)

end Triangle

namespace Screen

open OC Triangle

variable {s : Scale} {R : Type} [CommRing R] {C : Ac} [Abel C]
  (P : Screen s R C) {a b c : ℝ}

def mask12 (c : ℝ) (U : Sb (P.obj (pair s a b))) : Sb (P.obj (board s a b c)) :=
  (P.mp _ (flat s a b c) (regroup _ _ _)).pull (P.lft _ _ U)

def mask13 (b : ℝ) (U : Sb (P.obj (pair s a c))) : Sb (P.obj (board s a b c)) :=
  (P.mp _ (board s a c b) (switch _ _ _)).pull (P.mask12 b U)

lemma vu_kernel {a' b' : ℝ} {A : Mat (plane s a b) (plane s a' b') R} (h : P.ok A) :
    P.ok (vu (c := c) A) ∧
    P.mask12 c (P.mp (pair s a b) (pair s a' b') A).ker =
      (P.mp (board s a b c) (flat s a' b' c) (vu A)).ker := by
  have ho : P.ok (regroup (line s a) (line s b) (line s c)) := by
    unfold regroup
    apply P.admission.ofFn
    rfl
  have ha := P.admission.tensor h (P.ok_id (line s c))
  refine ⟨P.admission.seq ho ha, ?_⟩
  rw [mask12, ← P.ker_lft _ _ _ h, ← Mor.ker_seq, vu,
    P.seq _ (flat s a b c) _ ho ha]

lemma vh_kernel {a' c' : ℝ} {A : Mat (plane s a c) (plane s a' c') R} (h : P.ok A) :
    P.ok (vh (b := b) A) ∧
    P.mask13 b (P.mp (pair s a c) (pair s a' c') A).ker =
      (P.mp (board s a b c) (flat s a' c' b) (vh A)).ker := by
  have ho : P.ok (switch (line s a) (line s b) (line s c)) := by
    unfold switch
    apply P.admission.ofFn
    rfl
  obtain ⟨ha, he⟩ := P.vu_kernel (c := b) h
  refine ⟨P.admission.seq ho ha, ?_⟩
  rw [mask13, he, ← Mor.ker_seq, vh, P.seq _ (board s a c b) _ ho ha]

lemma mask_bridge {q : ℕ} {d e t : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (ht : d + e ≤ t) (ha : t < a) :
    P.mask12 c (P.brace a b 1 d) ⊓ P.mask13 b (P.brace a c q e) ≤
      P.rgt (bin s a) (pair s b c) (P.brace b c q t) := by
  unfold brace chop₂
  have ht0 := (add_nonneg hd he).trans ht
  rw [← P.ker_rgt _ _ _ (P.okBr _ _ _ _ _ ht0)]
  apply ((P.test (board s a b c) (board s a (b - t) (c - q * t))
    (P.admission.tensor (P.ok_id _) (P.okBr _ _ _ _ _ ht0))).test
      (uh_code ht0 rfl rfl)).mpr
  refine bridge hd he ht ha ?_ ?_
  · obtain ⟨_, h⟩ := vu_code (s := s) (R := R) (a := a) (b := b) (c := c)
      (q := 1) hd rfl rfl
    rw [pow_one] at h
    obtain ⟨ho, h'⟩ := P.vu_kernel (c := c)
      (P.okBr a b (a - d) (b - ((1 : ℕ) : ℝ) * d) 1 hd)
    exact ((P.test _ (flat s _ _ c) ho).test h).mp (inf_le_left.trans_eq h')
  · obtain ⟨_, h⟩ := vh_code (s := s) (R := R) (a := a) (b := b) (c := c)
      (q := q) he rfl rfl
    obtain ⟨ho, h'⟩ := P.vh_kernel (b := b)
      (P.okBr a c (a - e) (c - q * e) q he)
    exact ((P.test _ (flat s _ _ b) ho).test h).mp (inf_le_right.trans_eq h')

end Screen

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
