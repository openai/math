module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Family
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CycleSpec
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced

/-!
# Family coordinates, translations and projection

We construct the map to ℙ¹ by interpolation on the analytically
parametrized points. Near infinity we write a point as (translated
point)−(mark), to have regular expressions for the map by the chord law.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry UpperHalfPlane PSpace PeriodPair

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

section Interpolation

variable {X : Scheme.{0}} (π : X ⟶ Sp ℚ) [Smooth π]
include π

/-- Test open inclusion on geometric points. -/
lemma cover_test {U : X.Opens} {Good : X → Prop} (ho : IsOpen {x | Good x})
    (h : ∀ x : X.pt ℂ, x.support ∈ U → Good x.support) (x : X) (hx : x ∈ U) : Good x := by
  by_contra he
  obtain ⟨p,hp⟩ := π.exists_geom_of_locallyClosed Qc (U := U ∩ {x | Good x}ᶜ) ⟨x,hx,he⟩
    (U.isOpen.isLocallyClosed.inter ho.isClosed_compl.isLocallyClosed)
  exact hp.2 (h p.val hp.1)

lemma reg_test {U : X.Opens} {r : X.Raw}
    (h : ∀ x : X.pt ℂ, x.support ∈ U → X.RegAt x.support r) : X.RegOn U r :=
  cover_test π (isOpen_iff_mem_nhds.mpr fun _ hx => Scheme.RegAt.eventually hx) h

lemma unit_test {U : X.Opens} {r : X.Raw}
    (h : ∀ x : X.pt ℂ, x.support ∈ U → X.RegAt x.support r ∧ x.eval r ≠ 0) (x : X) (hx : x ∈ U) :
    X.RegAt x r ∧ IsUnit (r x) := by
  refine ⟨reg_test π (fun y hy => (h y hy).1) _ hx, Scheme.isUnit_of_mem_unitOpen
    (cover_test π (Good := (· ∈ X.unitOpen r)) (X.unitOpen r).isOpen (fun y hy => ?_) x hx)⟩
  obtain ⟨hr,hn⟩ := h y hy
  exact hr.mem_unitOpen.mpr ((isUnit_map_iff y.evalOs _).mp hn.isUnit)

lemma eq_test {U : X.Opens} {r s : X.Raw} (hr : X.RegOn U r) (hs : X.RegOn U s)
    (h : ∀ x : X.pt ℂ, x.support ∈ U → x.eval r = x.eval s) (x : X) (hx : x ∈ U) :
    r x = s x := by
  have e : U.ι.rawMap r = U.ι.rawMap s := by
    apply Cubic.reg_ext (U.ι ≫ π) Qc
    · exact fun y _ => (hr _ y.2).map U.ι y
    · exact fun y _ => (hs _ y.2).map U.ι y
    · intro y; rw [← Scheme.pt.eval_pt,← Scheme.pt.eval_pt]; apply h; rw [Scheme.pt.support_pt]; exact y.val.support.2
  exact (U.ι.bijective_mapOs ⟨x,hx⟩).1 (congrFun e _)

lemma interp_test {Y : Scheme.{0}} [IsSeparated (terminal.from Y)] (F : X.pt ℂ → Y.pt ℂ)
    (h : ∀ x : X.pt ℂ, ∃ U : X.Opens, x.support ∈ U ∧
      ∃ f : U.toScheme ⟶ Y, ∀ y, f.pt y = F (U.ι.pt y)) :
    ∃ f : X ⟶ Y, ∀ x, f.pt x = F x := by
  choose U hU g hg using h
  have cov : ⨆ i, U i = ⊤ := by
    refine eq_top_iff.mpr (fun x hx => cover_test π (U := ⊤) (Good := (· ∈ ⨆ i, U i))
      (iSup U).isOpen (fun y _ => le_iSup U y (hU y)) x hx)
  let C := X.openCoverOfIsOpenCover U cov
  let f (i : C.I₀) : C.X i ⟶ Y := g i
  have hf (i) (y) : (f i).pt y = F ((C.f i).pt y) := hg i y
  have he (i j) : pullback.fst (C.f i) (C.f j) ≫ f i = pullback.snd _ _ ≫ f j := by
    let p := pullback.fst (C.f i) (C.f j) ≫ C.f i ≫ π
    have : Smooth p := by unfold p; infer_instance
    have := Smooth.isReduced p
    apply Scheme.Hom.ext_geom (terminal.from Y) (Subsingleton.elim ..) p Qc
    intro x
    rw [Scheme.pt.pt_comp,Scheme.pt.pt_comp,hf,hf,
      ← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, pullback.condition]
  refine ⟨C.glueMorphisms f he,fun x => ?_⟩
  obtain ⟨i,y,rfl⟩ := C.exists_pt x
  rw [← Scheme.pt.pt_comp, C.ι_glueMorphisms, hf]

omit π in
lemma cross₂ {v w : Fin 2 → ℂ} {x y : (PSpace (Fin 2)).pt ℂ} (hv : Rep x v) (hw : Rep y w) :
    x = y ↔ v 0 * w 1 = v 1 * w 0 := by
  rw [hv.eq_iff_cross hw]
  exact ⟨fun h => h 0 1, fun h i j => by fin_cases i <;> fin_cases j <;> first |rfl|exact h|exact h.symm⟩

lemma interp_line (v : X.pt ℂ → Fin 2 → ℂ) (hv : ∀ x, Unimod (v x))
    (h : ∀ x : X.pt ℂ, ∃ (U : X.Opens) (r s : X.Raw), x.support ∈ U ∧ X.RegOn U r ∧ X.RegOn U s ∧
      (x.eval r ≠ 0 ∨ x.eval s ≠ 0) ∧
      ∀ y : X.pt ℂ, y.support ∈ U → y.eval r * v y 1 = y.eval s * v y 0) :
    ∃ f : X ⟶ PSpace (Fin 2), ∀ x : X.pt ℂ, Rep (f.pt x) (v x) := by
  let F x := ofVec (v x) (hv x)
  refine (interp_test π F ?_).imp fun f hf x => by rw [hf]; exact rep_ofVec ..
  intro x
  obtain ⟨U,r,s,hx,hr,hs,ne,e⟩ := h x
  let W := U ⊓ (X.unitOpen r ⊔ X.unitOpen s)
  refine ⟨W, ⟨hx,?_⟩,?_⟩
  · exact ne.imp (fun n => (hr _ hx).mem_unitOpen.mpr ((isUnit_map_iff x.evalOs _).mp n.isUnit))
      (fun n => (hs _ hx).mem_unitOpen.mpr ((isUnit_map_iff x.evalOs _).mp n.isUnit))
  have g : (1 : W.toScheme.Line).Generates ![W.ι.rawMap r,W.ι.rawMap s] := by
    constructor
    · intro i y
      fin_cases i
      · exact ((hr _ y.2.1).map W.ι y).line
      · exact ((hs _ y.2.1).map W.ι y).line
    · intro y
      rcases y.2.2 with hyr | hys
      · exact ⟨0,(W.ι.isUnit_rawMap r y).mpr (Scheme.isUnit_of_mem_unitOpen hyr)⟩
      · exact ⟨1,(W.ι.isUnit_rawMap s y).mpr (Scheme.isUnit_of_mem_unitOpen hys)⟩
  obtain ⟨f,hf⟩ := PSpace.exists_hom g
  refine ⟨f,fun y => (cross₂ (hf.rep _) (rep_ofVec ..)).mpr ?_⟩
  simpa only [Scheme.pt.eval_pt] using! e (W.ι.pt y) (by
    rw [Scheme.pt.support_pt]; exact y.support.2.1)

end Interpolation

namespace CurvePackage

variable {M : ℕ} (S : CurvePackage M)

abbrev E := S.C.space.X
abbrev π := S.C.space.π
abbrev flatπ := S.π ≫ S.Y.π

instance : Smooth S.flatπ := by
  have := LocallyOfFiniteType.isLocallyNoetherian S.Y.π
  unfold flatπ π; infer_instance

lemma e_surj (p : S.E.pt ℂ) : ∃ z t, p = S.e z t := by
  obtain ⟨z,hz⟩ := S.surj_base (S.π.pt p)
  obtain ⟨u,hu⟩ := S.C.surj_e p hz.symm
  refine ⟨z,u / S.w z,?_⟩
  rw [e,mul_div_cancel₀ _ (S.w_ne z), hu]

variable (d : S.C.Law)
variable {z : ℍ} {t u : ℂ}

abbrev P (b : ZMod M) : S.Y.X ⟶ S.E := (S.model d).P b

lemma P_base (z) (n : ℤ) : (S.P d n).pt (S.base z) = S.e z (n*z) := by
  refine ((S.model d).P_u n z).trans ((S.e_eq _ _ _).mpr ?_)
  simpa [sub_mul] using (zmul_mlat S.hM z (((n : ZMod M).val : ℤ) - n)).mpr (by
    have := S.neZero
    simp)

lemma P_π (b) : S.P d b ≫ S.C.space.π = 𝟙 _ := (S.model d).P_π _

def deltaSection (n : ℤ) : S.C.space ⟶ S.C.space :=
  ⟨S.π ≫ S.P d n, by
    rw [Category.assoc,S.P_π,Category.comp_id]⟩

/-- Shift by a multiple of the marking. -/
def move (n : ℤ) : S.E ⟶ S.E :=
  ((SFT.pair (𝟙 S.C.space) (S.deltaSection d (-n))) ≫ d.sub).hom

lemma move_e (n : ℤ) (z : ℍ) (t : ℂ) :
    (S.move d n).pt (S.e z t) = S.e z (t+n*z) := by
  let x := S.C.epi (S.base z) (S.w z * t)
  have hr : (S.deltaSection d (-n)).pt x =
      S.C.epi (S.base z) (S.w z * (((-n:ℤ):ℂ)*z)) := by
    apply Subtype.ext
    change (S.π ≫ S.P d (↑(-n:ℤ))).pt (S.e z t) = S.e z _
    rw [Scheme.pt.pt_comp,S.e_base,S.P_base]
  suffices ((SFT.pair (𝟙 S.C.space) (S.deltaSection d (-n))) ≫ d.sub).pt x =
      S.C.epi (S.base z) (S.w z * (t+n*z)) from congrArg Subtype.val this
  rw [SFT.pt_comp,SFT.pair_pt,SFT.pt_id,hr,d.sub_pt,Int.cast_neg]
  congr 1
  ring

/-! ## Evaluated coordinates (off the lattice unless noted) -/

def wx (z : ℍ) (t : ℂ) := (S.e z t).eval S.C.x
def wy (z : ℍ) (t : ℂ) := (S.e z t).eval S.C.y

lemma wx_eq (ht : t ∉ mlat M z) :
    S.wx z t = ℘[stdPair (times M z)] t / S.w z ^ 2 := by
  rw [wx,S.e_x ht,weierX,div_div,w,mul_pow]

lemma wy_eq (ht : t ∉ mlat M z) :
    S.wy z t = ℘'[stdPair (times M z)] t / S.w z ^ 3 := by
  rw [wy,S.e_y ht,weierY,div_div,w,mul_pow]

lemma wx_eq_of_mem (h : t - u ∈ mlat M z) : S.wx z t = S.wx z u := by
  rw [wx,(S.e_eq ..).mpr h]; rfl

lemma wy_eq_of_mem (h : t - u ∈ mlat M z) : S.wy z t = S.wy z u := by
  rw [wy,(S.e_eq ..).mpr h]; rfl

lemma wx_iff (ht : t ∉ mlat M z) (hu : u ∉ mlat M z) :
    S.wx z t = S.wx z u ↔ t - u ∈ mlat M z ∨ t + u ∈ mlat M z := by
  rw [S.wx_eq ht, S.wx_eq hu, div_left_inj' (pow_ne_zero _ (S.w_ne z)), X_eq_iff ht hu]

lemma wx_neg (z t) : S.wx z (-t) = S.wx z t := by
  by_cases ht : t ∈ mlat M z
  · exact S.wx_eq_of_mem (sub_mem (neg_mem ht) ht)
  exact (S.wx_iff (by simpa) ht).mpr (.inr (by simp))

lemma surj_wx (z : ℍ) (x : ℂ) : ∃ t, t ∉ mlat M z ∧ S.wx z t = x := by
  obtain ⟨t,ht,e⟩ := surj_X (stdPair (times M z)) (x * S.w z ^ 2)
  exact ⟨t,ht,by rw [S.wx_eq ht,e,mul_div_cancel_right₀ _ (pow_ne_zero _ (S.w_ne z))]⟩

lemma wy_neg (ht : t ∉ mlat M z) : S.wy z (-t) = - S.wy z t := by
  rw [S.wy_eq (by simpa), S.wy_eq ht, derivWeierstrassP_neg, neg_div]

lemma wy_ne (h : 2*t ∉ mlat M z) : S.wy z t ≠ 0 := by
  have ht : t ∉ mlat M z := fun ht => h ((two_mul t).symm ▸ add_mem ht ht)
  rw [S.wy_eq ht]
  exact div_ne_zero ((Y_zero _ _).not.mpr h) (pow_ne_zero _ (S.w_ne z))

lemma wy_mark (z : ℍ) : S.wy z z ≠ 0 := S.wy_ne (twice_off S.hM z)

lemma cubic_w (ht : t ∉ mlat M z) :
    S.wy z t ^ 2 =
      4 * S.wx z t ^ 3 - (S.base z).eval S.p * S.wx z t - (S.base z).eval S.q := by
  have h := S.C.cubic_eval (S.aff_e.mpr ht)
  rw [e_base] at h
  exact h

lemma deriv_w (ht : t ∉ mlat M z) : HasDerivAt (S.wx z) (S.w z * S.wy z t) t :=
  S.deriv_x ht

lemma wx_sum (ht : t ∉ mlat M z) (hu : u ∉ mlat M z) (hv : t + u ∉ mlat M z) :
    4*(S.wx z t - S.wx z u)^2*(S.wx z (t+u) + S.wx z t + S.wx z u) =
      (S.wy z t - S.wy z u)^2 := by
  obtain ⟨m,h⟩ := exists_chord ht hu hv
  have g := h.scale (S.w_ne z)
  rw [S.wx_eq ht,S.wx_eq hu,S.wx_eq hv,S.wy_eq ht,S.wy_eq hu,g.X,g.slope]
  ring

/-! ## Regular functions from the marking -/

def marker : S.Y.X ⟶ S.E := S.mark_exists.choose

lemma marker_base (z : ℍ) : S.marker.pt (S.base z) = S.e z z :=
  S.mark_exists.choose_spec.2 z

def a : S.Y.X.Raw := S.marker.rawMap S.C.x
def b : S.Y.X.Raw := S.marker.rawMap S.C.y

lemma marker_aff (x : S.Y.X) : S.marker x ∈ S.C.aff := by
  refine cover_test S.Y.π (Good := (· ∈ S.marker ⁻¹ᵁ S.C.aff)) (U := ⊤)
    (S.marker ⁻¹ᵁ S.C.aff).isOpen (fun p _ => ?_) x trivial
  obtain ⟨z,rfl⟩ := S.surj_base p
  have h := S.aff_e.mpr (mark_off S.hM z)
  rw [← S.marker_base, Scheme.pt.support_pt] at h
  exact h

lemma ra : S.Y.X.RegOn Set.univ S.a :=
  fun x _ => (S.C.reg_x _ (S.marker_aff x)).map S.marker x

lemma rb : S.Y.X.RegOn Set.univ S.b :=
  fun x _ => (S.C.reg_y _ (S.marker_aff x)).map S.marker x

lemma eval_a (z : ℍ) : (S.base z).eval S.a = S.wx z z := by
  rw [a,← Scheme.pt.eval_pt,S.marker_base]; rfl

lemma eval_b (z : ℍ) : (S.base z).eval S.b = S.wy z z := by
  rw [b,← Scheme.pt.eval_pt,S.marker_base]; rfl

/-- The basic function with zeros at the mark and its negative. -/
def hinge : S.E.Raw := S.C.x - S.π.rawMap S.a

lemma reg_hinge : S.E.RegOn S.C.aff S.hinge :=
  S.C.reg_x.sub (fun x _ => (S.ra _ trivial).map S.π x)

lemma hinge_eval (z : ℍ) (t : ℂ) : (S.e z t).eval S.hinge = S.wx z t - S.wx z z := by
  rw [hinge,map_sub,← Scheme.pt.eval_pt, e_base, eval_a]; rfl

/-! ## Projection -/

structure Projects (f : S.E ⟶ PSpace (Fin 2)) : Prop where
  aff {z : ℍ} {t : ℂ} (ht : t ∉ mlat M z) :
    Rep (f.pt (S.e z t)) ![S.wx z t - S.wx z z,1]
  inf {z : ℍ} {t : ℂ} (ht : t ∈ mlat M z) :
    Rep (f.pt (S.e z t)) ![1,0]


include d in
lemma exists_projects : ∃ f, S.Projects f := by
  classical
  let v (x : S.E.pt ℂ) := if x.support ∈ S.C.aff then ![x.eval S.hinge,1] else ![1,0]
  have uv (x) : Unimod (v x) := by
    unfold v
    split
    · exact unimod_iff.mpr ⟨1,isUnit_one⟩
    · exact unimod_iff.mpr ⟨0,isUnit_one⟩
  refine (interp_line S.flatπ v uv ?_).imp fun f hf => ⟨?_,?_⟩
  rotate_left
  · intro z t ht
    simpa only [v,S.aff_e.mpr ht,↓reduceIte,hinge_eval] using hf (S.e z t)
  · intro z t ht
    simpa only [v,S.aff_e,ht,not_true_eq_false,↓reduceIte] using hf (S.e z t)
  -- Translate by mark to cover infinity.
  let g := S.move d 1
  have hg (z t) : g.pt (S.e z t) = S.e z (t+z) := by simpa [g] using S.move_e d 1 z t
  let U := g ⁻¹ᵁ S.C.aff
  have mem (z t) : (S.e z t).support ∈ U ↔ t+z ∉ mlat M z := by
    rw [← S.aff_e, ← hg,Scheme.pt.support_pt]; rfl
  let a := S.π.rawMap S.a
  let b := S.π.rawMap S.b
  let x := g.rawMap S.C.x
  let s := 4 * (g.rawMap S.hinge)^2
  let r := (g.rawMap S.C.y + b)^2 - s * (x+a+a)

  have rs : S.E.RegOn U s := Scheme.RegOn.mul (ofNat_mem (S.E.regOnSubring U) _)
    (Cubic.reg_pow (S.reg_hinge.map g) 2)
  have rr : S.E.RegOn U r := by
    have ha : S.E.RegOn U a := fun p _ => (S.ra _ trivial).map S.π p
    have hb : S.E.RegOn U b := fun p _ => (S.rb _ trivial).map S.π p
    exact (Cubic.reg_pow ((S.C.reg_y.map g).add hb) 2).sub
      (rs.mul (((S.C.reg_x.map g).add ha).add ha))
  have es (z t) : (S.e z t).eval s = 4 * (S.wx z (t+z) - S.wx z z)^2 := by
    simp only [s,map_mul,map_ofNat,map_pow,← Scheme.pt.eval_pt,hg,hinge_eval]
  have er (z t) : (S.e z t).eval r =
      (S.wy z (t+z) + S.wy z z)^2 - (S.e z t).eval s * (S.wx z (t+z) + S.wx z z + S.wx z z) := by
    simp only [r,x,a,b,map_sub,map_add,map_mul,map_pow,
      ← Scheme.pt.eval_pt,hg,e_base,eval_a,eval_b]
    rfl
  have si {z t} (ht : t ∈ mlat M z) : (S.e z t).eval s = 0 := by
    rw [es, S.wx_eq_of_mem (show t+z-z ∈ mlat M z from by simpa)]
    simp
  intro p
  by_cases hp : p.support ∈ S.C.aff
  · exact ⟨_,_,1,hp,S.reg_hinge,one_mem (S.E.regOnSubring _),
      .inr (by simp),fun y hy => by simp [v,hy]⟩
  obtain ⟨z,t,rfl⟩ := S.e_surj p
  rw [aff_e, not_not] at hp
  refine ⟨U,r,s,(mem z t).mpr ?_,rr,rs,.inl ?_,fun y hy => ?_⟩
  · rw [add_comm]; exact off_add (mark_off S.hM z) hp
  · rw [er, si hp, zero_mul, sub_zero,
      S.wy_eq_of_mem (show t+z-z ∈ mlat M z from by simpa), ← two_mul]
    exact pow_ne_zero _ (mul_ne_zero (by norm_num) (S.wy_mark z))
  · obtain ⟨w,u,rfl⟩ := S.e_surj y
    by_cases hu : u ∈ mlat M w
    · simp [v,S.aff_e,hu,si hu]
    have hw := mark_off S.hM w
    have eq := S.wx_sum ((mem _ _).mp hy) (off_neg hw) (by simpa)
    rw [add_neg_cancel_right,wx_neg,S.wy_neg hw, sub_neg_eq_add] at eq
    simp only [v,S.aff_e.mpr hu,↓reduceIte,hinge_eval,er,es,←eq,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    ring

local notation "Line" => PSpace (Fin 2)
variable {f : S.E ⟶ Line}

lemma proj_iff (hf : S.Projects f) :
    f.pt (S.e z t) = f.pt (S.e z u) ↔ S.e z t = S.e z u ∨ S.e z t = S.e z (-u) := by
  rw [e_eq,e_eq,sub_neg_eq_add]
  by_cases ht : t ∈ mlat M z <;> by_cases hu : u ∈ mlat M z
  · exact iff_of_true (congrArg f.pt ((S.e_eq ..).mpr (sub_mem ht hu))) (.inl (sub_mem ht hu))
  · rw [cross₂ (hf.inf ht) (hf.aff hu)]
    refine iff_of_false (by simp) (not_or.mpr ⟨fun h => hu ?_,fun h => hu ?_⟩)
    · simpa using sub_mem ht h
    · simpa using sub_mem h ht
  · rw [cross₂ (hf.aff ht) (hf.inf hu)]
    refine iff_of_false (by simp) (not_or.mpr ⟨fun h => ht ?_,fun h => ht ?_⟩)
    · simpa using add_mem h hu
    · simpa using sub_mem h hu
  · rw [cross₂ (hf.aff ht) (hf.aff hu), ← S.wx_iff ht hu]
    simp

lemma proj_surj (hf : S.Projects f) (z : ℍ) : Function.Surjective (fun t => f.pt (S.e z t)) := by
  intro p
  obtain ⟨v,hv⟩ := exists_rep p
  by_cases h : v 1 = 0
  · exact ⟨0, (cross₂ (hf.inf (zero_mem _)) hv).mpr (by simp [h])⟩
  obtain ⟨t,ht,he⟩ := S.surj_wx z (v 0 / v 1 + S.wx z z)
  exact ⟨t,(cross₂ (hf.aff ht) hv).mpr (by simp [he,h])⟩

lemma safe_iff (hf : S.Projects f) :
    f (S.e z t).support ∈ chart 0 ↔ t+z ∉ mlat M z ∧ t-z ∉ mlat M z := by
  have hz := mark_off S.hM z
  rw [← Scheme.pt.support_pt, ← inChart_iff]
  by_cases ht : t ∈ mlat M z
  · rw [(hf.inf ht).inChart_iff,add_comm,sub_eq_add_neg,add_comm t]
    exact iff_of_true isUnit_one ⟨off_add hz ht,off_add (off_neg hz) ht⟩
  rw [(hf.aff ht).inChart_iff]
  change IsUnit (_ - _) ↔ _
  rw [isUnit_iff_ne_zero, sub_ne_zero,Ne,S.wx_iff ht hz, not_or,and_comm]

include S in
lemma shift_branch (ht : 2*t ∈ mlat M z) : 2*(t+z) ∉ mlat M z := by
  rw [mul_add,add_comm]
  exact off_add (twice_off S.hM z) ht

lemma safe_branch (hf : S.Projects f) (ht : 2*t ∈ mlat M z) :
    f (S.e z t).support ∈ chart 0 := by
  refine (S.safe_iff hf).mpr ⟨fun h => S.shift_branch ht ?_,fun h => twice_off S.hM z ?_⟩
  · rw [two_mul]; exact add_mem h h
  · rw [show 2*(z:ℂ)=2*t-((t-z)+(t-z)) by ring]
    exact sub_mem ht (add_mem h h)

/-! ## The quartic equation -/

def quartic {R : Type} [CommRing R] (A B p q v : R) :=
  B^2 * v * (4 * (1+A*v)^3 - p * (1+A*v) * v^2 - q*v^3)

def rhsQuartic : (S.Y.X ⨯ Line).Raw :=
  quartic ((prod.fst : S.Y.X ⨯ Line ⟶ _).rawMap S.a) ((prod.fst : S.Y.X ⨯ Line ⟶ _).rawMap S.b)
    ((prod.fst : S.Y.X ⨯ Line ⟶ _).rawMap S.p) ((prod.fst : S.Y.X ⨯ Line ⟶ _).rawMap S.q)
    ((prod.snd : S.Y.X ⨯ Line ⟶ Line).rawMap ((Line).rawOf _ (ratio 0 1)))

lemma reg_rhsQuartic :
    (S.Y.X ⨯ Line).RegOn ((prod.snd : S.Y.X ⨯ Line ⟶ Line) ⁻¹ᵁ chart 0) S.rhsQuartic := by
  let X := S.Y.X ⨯ Line
  let R := X.regOnSubring ((prod.snd : S.Y.X ⨯ Line ⟶ Line) ⁻¹ᵁ chart 0)
  have pull {r : S.Y.X.Raw} (hr : S.Y.X.RegOn Set.univ r) :
      (prod.fst : S.Y.X ⨯ Line ⟶ _).rawMap r ∈ R := fun x _ => (hr _ trivial).map prod.fst x
  have v : (prod.snd : S.Y.X ⨯ Line ⟶ Line).rawMap ((Line).rawOf _ (ratio 0 1)) ∈ R :=
    ((Line).regOn_rawOf _ _).map (prod.snd : S.Y.X ⨯ Line ⟶ Line)
  have h := R.add_mem R.one_mem (R.mul_mem (pull S.ra) v)
  exact R.mul_mem (R.mul_mem (R.pow_mem (pull S.rb) 2) v)
    (R.sub_mem (R.sub_mem (R.mul_mem (ofNat_mem R _) (R.pow_mem h 3))
      (R.mul_mem (R.mul_mem (pull S.reg_p) h) (R.pow_mem v _)))
      (R.mul_mem (pull S.reg_q) (R.pow_mem v _)))

def swing : S.E.Raw :=
  (S.move d 1).rawMap S.C.x - (S.move d (-1)).rawMap S.C.x

lemma eval_swing (z : ℍ) (t : ℂ) :
    (S.e z t).eval (S.swing d) = S.wx z (t+z) - S.wx z (t-z) := by
  simp [swing,← Scheme.pt.eval_pt,S.move_e,wx,sub_eq_add_neg]

lemma reg_swing (hf : S.Projects f) : S.E.RegOn (f ⁻¹ᵁ chart 0) (S.swing d) := by
  apply reg_test S.flatπ
  intro p hp
  obtain ⟨z,t,rfl⟩ := S.e_surj p
  obtain ⟨h₁,h₂⟩ := (S.safe_iff hf).mp hp
  apply Scheme.RegAt.sub
  · apply Scheme.RegAt.map; apply S.C.reg_x
    change _ ∈ S.C.aff
    rwa [← Scheme.pt.support_pt,S.move_e,S.aff_e,Int.cast_one,one_mul]
  · apply Scheme.RegAt.map; apply S.C.reg_x
    change _ ∈ S.C.aff
    rwa [← Scheme.pt.support_pt,S.move_e,S.aff_e,Int.cast_neg,Int.cast_one,neg_one_mul,
      ← sub_eq_add_neg]

lemma swing_zero (hf : S.Projects f) (hs : f (S.e z t).support ∈ chart 0) :
    (S.e z t).eval (S.swing d) = 0 ↔ 2*t ∈ mlat M z := by
  obtain ⟨h₁,h₂⟩ := (S.safe_iff hf).mp hs
  rw [eval_swing,sub_eq_zero,S.wx_iff h₁ h₂, show t+z-(t-z) = 2*z by ring,
    show t+z+(t-z) = 2*t by ring, or_iff_right (twice_off S.hM z)]

lemma deriv_swing (hf : S.Projects f) (ht : 2*t ∈ mlat M z) :
    deriv (fun v => (S.e z v).eval (S.swing d)) t ≠ 0 := by
  simp_rw [eval_swing]
  obtain ⟨h₁,h₂⟩ := (S.safe_iff hf).mp (S.safe_branch hf ht)
  have he : t-z - -(t+z) ∈ mlat M z := by
    rw [show t-z - -(t+z) = 2*t by ring]; exact ht
  rw [(((S.deriv_w h₁).comp_add_const t z).fun_sub ((S.deriv_w h₂).comp_sub_const t z)).deriv,
    S.wy_eq_of_mem he, S.wy_neg h₁,mul_neg,sub_neg_eq_add, ← two_mul]
  exact mul_ne_zero (by norm_num) (mul_ne_zero (S.w_ne z) (S.wy_ne (S.shift_branch ht)))


lemma quartic_eval (hf : S.Projects f) (hs : f (S.e z t).support ∈ chart 0) :
    ((S.e z t).eval (S.swing d))^2 = quartic (S.wx z z) (S.wy z z)
      ((S.base z).eval S.p) ((S.base z).eval S.q) (normVec 0 (f.pt (S.e z t)) 1) := by
  have hi : InChart (f.pt (S.e z t)) 0 := by rwa [inChart_iff,Scheme.pt.support_pt]
  by_cases ht : t ∈ mlat M z
  · have v := (hf.inf ht).mul_normVec hi 1
    simp at v
    rw [(S.swing_zero d hf hs).mpr (by rw [two_mul]; exact add_mem ht ht),v]
    simp [quartic]
  obtain ⟨h₁,h₂⟩ := (S.safe_iff hf).mp hs
  have hz := mark_off S.hM z
  have hp := S.wx_sum ht hz h₁
  have hm := S.wx_sum ht (off_neg hz) (by rwa [← sub_eq_add_neg])
  rw [wx_neg,S.wy_neg hz,← sub_eq_add_neg] at hm
  have dif : (S.wx z t - S.wx z z)^2 * ((S.e z t).eval (S.swing d)) =
      -(S.wy z t * S.wy z z) := by
    rw [eval_swing]
    linear_combination (hp-hm)/4
  set v := normVec 0 (f.pt (S.e z t)) 1
  have i : (S.wx z t - S.wx z z) * v = 1 := (hf.aff ht).mul_normVec hi 1
  have e : (S.e z t).eval (S.swing d) = v^2 * (-(S.wy z t * S.wy z z)) := by
    rw [← dif, ← mul_assoc, ← mul_pow, mul_comm v (S.wx z t - S.wx z z), i, one_pow, one_mul]
  rw [e,mul_pow,neg_sq,mul_pow,S.cubic_w ht,quartic,
    show 1+S.wx z z*v = S.wx z t*v by linear_combination -i]
  ring

lemma swing_sq (hf : S.Projects f) :
    ∀ p, f p ∈ chart 0 → S.swing d p ^ 2 =
      (prod.lift S.π f).rawMap S.rhsQuartic p := by
  refine eq_test S.flatπ (Cubic.reg_pow (S.reg_swing d hf) 2)
    (s := (prod.lift S.π f).rawMap S.rhsQuartic) ?_ ?_
  · intro p hp
    apply Scheme.RegAt.map
    apply S.reg_rhsQuartic
    change (prod.snd : S.Y.X ⨯ Line ⟶ Line) ((prod.lift S.π f) p) ∈ chart 0
    rwa [← Scheme.Hom.comp_apply,prod.lift_snd]
  intro p hp
  obtain ⟨z,t,rfl⟩ := S.e_surj p
  have hi : InChart (f.pt (S.e z t)) 0 := by rwa [inChart_iff,Scheme.pt.support_pt]
  rw [map_pow,S.quartic_eval d hf hp, hi.normVec_eq_eval]
  simp only [rhsQuartic,quartic,map_mul,map_sub,map_add,map_pow,map_one,map_ofNat,
    ← Scheme.pt.eval_pt,← Scheme.pt.pt_comp,prod.lift_fst,prod.lift_snd,e_base,eval_a,eval_b]

lemma branch_iff : -(S.exponential d z t) = S.exponential d z t ↔ 2*t ∈ mlat M z := by
  rw [two_mul, ← S.ker d, map_add, add_eq_zero_iff_neg_eq]

lemma kummer : Nonempty (KummerChart (S.model d)) := by
  obtain ⟨f,hf⟩ := S.exists_projects d
  exact .intro {
    xi := f
    xi_eq_iff := by
      intro y x x'
      change S.Y.X.pt ℂ at y
      obtain ⟨z,rfl⟩ := S.surj_base y
      change d.group.pt (S.base z) at x x'
      change f.pt x.val = f.pt x'.val ↔ x = x' ∨ x = -x'
      obtain ⟨t,rfl⟩ := S.exponential_surj d z x
      obtain ⟨u,rfl⟩ := S.exponential_surj d z x'
      rw [← map_neg]
      exact (S.proj_iff hf).trans (or_congr
        ⟨fun h => AGp.pt.ext h,congrArg AGp.pt.val⟩ ⟨fun h => AGp.pt.ext h,congrArg AGp.pt.val⟩)
    xi_surj := by
      intro y p
      obtain ⟨z,rfl⟩ := S.surj_base y
      obtain ⟨t,h⟩ := S.proj_surj hf z p
      exact ⟨S.exponential d z t,h⟩
    safe := chart 0
    mem_safe := by
      intro y x
      obtain ⟨z,rfl⟩ := S.surj_base y
      obtain ⟨t,rfl⟩ := S.exponential_surj d z x
      exact fun hx => S.safe_branch hf ((S.branch_iff d).mp hx)
    g := S.rhsQuartic
    t := S.swing d
    reg_g := S.reg_rhsQuartic
    reg_t := S.reg_swing d hf
    t_sq := S.swing_sq d hf
    t_odd := by
      intro y x _
      obtain ⟨z,rfl⟩ := S.surj_base y
      obtain ⟨t,rfl⟩ := S.exponential_surj d z x
      change (-(S.exponential d z t)).val.eval (S.swing d) = -(S.exponential d z t).val.eval (S.swing d)
      rw [← map_neg,exponential_val,exponential_val,eval_swing,eval_swing,
        show -t+z = -(t-z) by ring,show -t-z = -(t+z) by ring,
        wx_neg,wx_neg,neg_sub]
    t_zero := by
      intro y x
      obtain ⟨z,rfl⟩ := S.surj_base y
      obtain ⟨t,rfl⟩ := S.exponential_surj d z x
      exact fun h => (S.swing_zero d hf h).trans (S.branch_iff d).symm
    deriv_t := fun _ _ h => S.deriv_swing d hf ((S.branch_iff d).mp h)
  }

end CurvePackage

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
