module

public import OAI.NumberTheory.Langlands.OC.MatBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Global
public import OAI.NumberTheory.Langlands.OC.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
public import OAI.NumberTheory.Langlands.PlacesBasic
public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB.Local.HBLocal

/-!
# Horizontal local law
-/

@[expose] public section

noncomputable section

/-! ## Window matrix screen -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open OC ArithmeticIntersections Filter

section

open Matrix

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]

lemma right_inv_rank {K : Type} [Field K] (A : Matrix m n K)
    (h : A.rank = Fintype.card m) : ∃ C : Matrix n m K, A * C = 1 := by
  have hu : Function.Surjective A.mulVecLin :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (h.trans (by simp)))
  choose x hx using hu
  let B : Matrix m m K := 1
  exact ⟨.of fun i j => x (B.col j) i, Matrix.ext fun i j => congrFun (hx (B.col j)) i⟩

open IsLocalRing

lemma right_inv_residue {R : Type} [CommRing R] [IsLocalRing R] (A : Matrix m n R)
    (h : (A.map (residue R)).rank = Fintype.card m) : ∃ C : Matrix n m R, A * C = 1 := by
  obtain ⟨C,hC⟩ := right_inv_rank _ h
  choose x hx using residue_surjective (R := R)
  let B := C.map x
  have e : B.map (residue R) = C := Matrix.ext fun _ _ => hx _
  have d : IsUnit (A * B).det := by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det]
    change ((A * B).map (residue R)).det ≠ 0
    rw [Matrix.map_mul, e, hC, det_one]
    exact one_ne_zero
  exact ⟨B * (A * B)⁻¹, by rw [← Matrix.mul_assoc, mul_nonsing_inv _ d]⟩

end

variable {s : Scale} {B : Base} {F : LField}

abbrev RingV (v : FinPlace F) := ↥(integers v.Comp)

def castV (v : FinPlace F) : RingV v →+* v.Comp := (integers v.Comp).toSubring.subtype

lemma norm_castV {v : FinPlace F} (x : RingV v) : ‖castV v x‖ ≤ 1 := x.prop

lemma cast_bound {X Y : Space s} {v : FinPlace F} (A : Mat X Y (RingV v)) :
    (A.map (castV v)).AtMost 0 :=
  fun _ ht => Eventually.of_forall fun i _ _ =>
    (norm_castV _).trans (Real.one_le_exp (mul_nonneg ht.le (s.cast_K_pos i).le))


variable [RawAPI] [WinAPI] [B.Valid]
  (r : Realization s B) (v : FinPlace F) (l u : ℝ)

local notation "w" => B.place F v.toPlace

@[implicit_reducible]
def vLect : Lectern s (RingV v) B.R.C where
  obj X := (w).reduce l u (r.obj X).obj
  ok {X Y} _ := X.grade = Y.grade
  admission :=
    ⟨fun h => h, fun h _ => h, fun h => h, fun h _ => h,
      fun h _ => h, fun h => h, Eq.symm, Eq.trans, congrArg₂ Nat.add⟩
  mp X Y A := r.win v.toPlace l u X Y (A.map (castV v))
  congr X Y A D h he := by
    refine (r.win_law _ _ _).congr X Y h (cast_bound _) ?_
    refine (Mat.atMost_zero _).congr (he.mono fun i hi => ?_)
    simp [Mat.map_apply, hi]
  id X := by rw [Mat.map_id]; exact (r.win_law ..).id X
  seq X Y Z A D h k := by
    rw [Mat.map_seq]
    exact (r.win_law ..).seq X Y Z h k (cast_bound _) (cast_bound _)
  add X Y A D h _ := by
    rw [Mat.map_add]
    exact (r.win_law ..).add X Y h (cast_bound _) (cast_bound _)
  len _ U := B.R.deg U.obj
  dur := (w).weight * Arith.width l u
  total X := by
    rw [B.R.deg_top, (w).deg_reduce, ← RawAPI.rank r X]
    rw [Arith.rk, B.R.rank_iso (r.obj X).iso]
    rfl
  bottom _ := B.R.deg_bot _
  strictly _ := B.R.deg_strictMono
  push f U := by rw [B.R.deg_push, sub_add_cancel]


open IsLocalRing
open scoped Ac

@[implicit_reducible]
def vView : Screen s (RingV v) B.R.C where
  toLectern := vLect r v l u
  tested := (vLect r v l u).tested_all (fun _ h => h)
  okLin _ _ _ _ := rfl
  okBr _ _ _ _ _ _ _ := rfl
  k := ResidueField (RingV v)
  residue := residue _
  onto X Y A h hr := by
    classical
    let V := vLect r v l u
    let D : Mat Y.space X.space (RingV v) :=
      fun i => Classical.epsilon fun d => A i * d = 1
    have hd : V.ok D := Eq.symm h
    have he : ∀ᶠ i in s.U, D.seq A i = Mat.id Y.space i := by
      refine hr.mono fun i hi => ?_
      rw [Mat.seq_apply, Mat.id_apply]
      exact Classical.epsilon_spec (right_inv_residue (A i) hi)
    have k := Mor.range_seq_le (V.mp Y X D) (V.mp X Y A)
    rw [← V.seq Y X Y hd h, V.congr Y Y rfl he, V.id, Mor.range_aid] at k
    exact top_unique k
  lft X Y := (w).lft l u (r.obj X) (r.obj Y)
  rgt X Y := (w).rgt l u (r.obj X) (r.obj Y)
  ker_lft X Y Z A h := by
    change (r.win _ l u (X.pair Z) (Y.pair Z) _).ker = _
    rw [Mat.map_tensor, Mat.map_id]
    exact (r.win_law ..).ker_lft X Y Z h (cast_bound _)
  ker_rgt X Y Z A h := by
    change (r.win _ l u (X.pair Y) (X.pair Z) _).ker = _
    rw [Mat.map_tensor, Mat.map_id]
    exact (r.win_law ..).ker_rgt X Y Z h (cast_bound _)


local notation "V" => vView r v l u

section

variable (z : Arith.Specialization (B.place F v.toPlace)) [z.Good] (X Y : Wire s)
  {M : Mat X.space Y.space F} {A : Mat X.space Y.space (RingV v)}

lemma win_cast (e : A.map (castV v) = M.atPlace v.toPlace) :
    (V).mp X Y A = r.win v.toPlace l u X Y (M.atPlace v.toPlace) :=
  congrArg (r.win v.toPlace l u X Y) e

lemma push_v_le (h : M.Admissible) (e : A.map (castV v) = M.atPlace v.toPlace) (U) :
    ((V).mp X Y A).push (z.sp l u (r.obj X) U) ≤
      z.sp l u (r.obj Y) ((r.map X Y M).push U) := by
  rw [win_cast r v l u X Y e]
  exact (r.win_law ..).sp z X Y h (e ▸ cast_bound A) U

lemma sp_ker_le (h : M.Admissible) (e : A.map (castV v) = M.atPlace v.toPlace) :
    z.sp l u (r.obj X) (r.map X Y M).ker ≤ ((V).mp X Y A).ker := by
  have k := push_v_le r v l u z X Y h e (r.map X Y M).ker
  rwa [Mor.push_ker, z.sp_bot, Mor.push_le_iff, Mor.pull_bot] at k


lemma v_len_sp (U : (r.obj X).Cut) :
    (V).len X (z.sp l u (r.obj X) U) = (V).dur * (gView r F).len X U :=
  z.deg_sp ..

lemma sp_ker (h : M.Admissible) (e : A.map (castV v) = M.atPlace v.toPlace)
    (k : ((V).mp X Y A).range = ⊤) :
    z.sp l u (r.obj X) (r.map X Y M).ker = ((V).mp X Y A).ker := by
  have ey := push_v_le r v l u z X Y h e ⊤
  rw [z.sp_top, Mor.push_top, Mor.push_top, k] at ey
  refine (V).eq_of_le (sp_ker_le r v l u z X Y h e) ?_
  apply add_left_cancel (a := (V).len Y ((V).mp X Y A).range)
  rw [(V).len_range_ker, k, ← top_unique ey,
    v_len_sp r v l u z Y, v_len_sp r v l u z X, ← mul_add,
    (gView r F).len_range_ker]
  rw [show (gView r F).dur = 1 from rfl, one_mul]

end


lemma silence (X : Wire s) (c : s.ι → RingV v)
    (hc : ∀ t > l - u, ∀ᶠ i in s.U, ‖castV v (c i)‖ ≤ Real.exp (t * s.K i)) :
    ((V).lab X).Silence c := by
  classical
  let D : Mat X.space X.space (RingV v) := fun i => c i • Mat.id X.space i
  have h : (D.map (castV v)).AtMost (l - u) := by
    intro t ht
    refine (hc t ht).mono fun i hi x y => ?_
    simp only [D, Mat.map_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      Mat.id_apply, Matrix.one_apply]
    split
    · simpa
    · simpa using (Real.exp_pos _).le
  have h' : (D.map (castV v)).AtMost (-Arith.width l u) := by
    rcases le_total l u with he|he
    · rwa [Arith.width, max_eq_left (sub_nonneg.mpr he), neg_sub]
    · rw [Arith.width, max_eq_right (sub_nonpos.mpr he), neg_zero]
      exact cast_bound _
  have e : (V).mp X X D = 0 := (r.win_law ..).zero X X rfl h'
  intro U
  exact ((V).test X X (A := D) rfl U).mp (by rw [e, Mor.ker_zero]; exact le_top)


lemma silence_wid (X : Wire s) (c : RingV v) {d h : ℝ} (hd : 0 ≤ d)
    (hc : ‖castV v c‖ ≤ Real.exp (-h)) (he : u - l ≤ d * h) :
    ((V).lab X).Silence (fun i => c ^ wid s i d) := by
  refine silence r v l u X _ fun t ht => ?_
  have h' : max d 0 * (-h) < t := by rw [max_eq_left hd]; linarith
  filter_upwards [((wid_tends' s d).mul_const (-h)).eventually (gt_mem_nhds h')] with i hi
  rw [map_pow, norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) hc _).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp, ← div_le_iff₀ (s.cast_K_pos i), mul_div_right_comm]
  exact hi.le

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric

/-! ## Packet contact on finite windows -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open OC ArithmeticIntersections ArithmeticIntersections.Toric _root_.NumberField

section

variable {F : LField} (v : FinPlace F)

def ringV : 𝓞 F →+* RingV v :=
  ((algebraMap F v.Comp).comp (algebraMap (𝓞 F) F)).codRestrict (integers v.Comp)
    (fun x => (v.toPlace.norm_algebraMap x).le.trans (v.abv_int_le_one x))

def vxy (P : Site) : RingV v × RingV v :=
  (ringV v (P.den' F), ringV v (P.num' F))

lemma irr_vxy {P : Site} (h : P.Over F) : irr (vxy v P) = ⊤ :=
  irr_eq_top.mpr (h.isCoprime.symm.map (ringV v))

lemma norm_detB (P Q : Site) :
    ‖castV v (detB (vxy v P) (vxy v Q))‖ = Site.dist v P Q := by
  have h : detB (vxy v P) (vxy v Q) = ringV v (P.det' F Q) := by
    simp [detB, vxy, Site.det', mul_comm]
  rw [h]
  exact v.toPlace.norm_algebraMap _


end

variable [RawAPI] [WinAPI] [Arith.HaveCanSpec]
  {s : Scale} {B : Base} [B.Valid] (r : Realization s B)
  {F : LField} (v : FinPlace F) (l u : ℝ)

local notation "z" => Arith.Place.canSpec (B.place F v.toPlace)
local notation "V" => vView r v l u

variable {a b t : ℝ}

lemma sp_jet {p : F × F} {p' : RingV v × RingV v}
    (e : pairMap (castV v) p' = pairMap (algebraMap F v.Comp) p)
    (h : irr p' = ⊤) :
    (z).sp l u (shelf r a) (jet r a p t) = (V).jet a p' t := by
  refine sp_ker r v l u z (bin s a) (bin s (a - max t 0)) (fair_lin p).adm ?_
    ((V).chop_onto h (le_max_right ..) rfl)
  rw [linM_map, e]
  exact (linM_map _ _).symm

lemma sp_pkt {P : Site} (h : P.Over F) :
    (z).sp l u (axes r a).E ((axes r a).pkt P t) = (V).jet a (vxy v P) t := by
  rw [pkt_jet r h]
  exact sp_jet r v l u rfl (irr_vxy v h)


lemma sp_br (q : ℕ) (ht : 0 ≤ t) :
    (z).sp l u ((axes r a).E.tensor (axes r b).E) (brackets r a b q t) =
      (V).brace a b q t := by
  rw [br_view r F q ht]
  refine sp_ker r v l u z (pair s a b) (pair s (a - t) (b - q * t))
    ((paid_br q ht).adm) ?_ ((V).chop₂_onto ht rfl rfl)
  rw [brM_map]
  exact (brM_map _).symm

lemma contact {P Q : Site} (hP : P.Over F) (hQ : Q.Over F)
    {t'} (ht : 0 ≤ t) (he : t ≤ t') (hc : u - l ≤ (t' - t) * Site.contact v P Q) :
    (z).sp l u (axes r a).E ((axes r a).pkt P t) ≤
      (z).sp l u (axes r a).E ((axes r a).pkt Q t') := by
  rw [sp_pkt r v l u hP, sp_pkt r v l u hQ]
  by_cases h : P = Q
  · subst Q; exact (V).mono_jet _ _ he
  rw [← add_sub_cancel t t']
  refine (V).contact ht (sub_nonneg.mpr he) (irr_vxy v hP)
    (silence_wid r v l u _ _ (sub_nonneg.mpr he) ?_ hc)
  rw [norm_detB, Site.contact, neg_neg, Real.exp_log (hP.dist_pos v hQ h)]


lemma local_fill {ι : Type} [Fintype ι] (P : ι → Site) (d : ι → ℝ)
    (h : ∀ i, (P i).Over F)
    (hd : Pairwise fun i j => Site.dist v (P i) (P j) = 1)
    (hr : ∀ i, 0 ≤ d i) (he : ∑ i, d i = a) :
    Finset.univ.sup (fun i =>
      (z).sp l u (axes r a).E ((axes r a).pkt (P i) (d i))) = ⊤ := by
  refine Eq.trans ?_ ((V).fill (fun i => vxy v (P i)) d
    (fun i => irr_vxy v (h i)) hr ?_ he)
  · exact Finset.sup_congr rfl fun i _ => sp_pkt r v l u (h i)
  · exact fun i j ne =>
      integers.isUnit_iff.mpr ((norm_detB v (P i) (P j)).trans (hd ne))

theorem axes_local (a : ℝ) : Comp.HB.Local B (axes r a) where
  fill v' l' u' _ _ P d := local_fill r v' l' u' P d
  contact := by
    intro F' v' l' u' P Q t t' hp hq ht he _ hc
    exact contact r v' l' u' hp hq ht he hc

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
