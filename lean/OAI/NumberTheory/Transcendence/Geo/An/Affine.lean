module

public import OAI.NumberTheory.Transcendence.Geo.An.Eval
public import OAI.NumberTheory.Transcendence.Geo.An.Polynomial
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine

/-! # Affine space on complex points -/

@[expose] public section
noncomputable section

open Filter Topology CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Transcendence.Analytic

namespace AlgebraicGeometry.AffineSpace

variable {n : Type} {S : Scheme.{0}} {k : Reg}
  {T : Type*} [TopologicalSpace T] [Plots T] {t : T}

@[fun_prop]
theorem regAt_ptCoord (z : 𝔸(n; S).pt ℂ) : RegAt k ptCoord z := by
  rw [regAt_pi']
  refine Eventually.of_forall fun z i => ?_
  simp only [← eval_raw]
  exact Scheme.pt.regAt_eval (regAt_raw _ _)

@[fun_prop]
theorem regAt_pt {a : T → S.pt ℂ} {v : T → n → ℂ}
    (ha : RegAt k a t) (hv : RegAt k v t) :
    RegAt k (fun x => pt (a x) (v x)) t := by
  rw [(isPullback_map (n := n) (terminal.from S)).regAt_pt_iff]
  simp only [pt_over]
  refine ⟨?_, ha⟩
  let b : (⊤_ Scheme).pt (MvPolynomial n ℂ) := ⟨terminal.from _⟩
  refine (((pt b MvPolynomial.X).hom.regAt_pt _).comp hv.pt_mvEval).congr ?_
  refine Eventually.of_forall fun x => ?_
  rw [Function.comp_apply, Scheme.pt.pt_hom]
  apply pt_ext (Scheme.pt.ext (Subsingleton.elim ..))
  intro i
  rw [ptCoord_pt_map, ptCoord_map, ptCoord_pt, ptCoord_pt, MvPolynomial.eval_X]

theorem regAt_iff {p : T → 𝔸(n; S).pt ℂ} :
    RegAt k p t ↔
    RegAt k (fun x => (𝔸(n; S) ↘ S).pt (p x)) t ∧ RegAt k (ptCoord ∘ p) t :=
  ⟨fun h => ⟨(Scheme.Hom.regAt_pt _ _).comp h, (regAt_ptCoord _).comp h⟩,
   fun h => (regAt_pt h.1 h.2).congr (.of_forall fun _ => pt_ptCoord _)⟩

def ptHomeomorph (n : Type) (S : Scheme.{0}) :
    𝔸(n; S).pt ℂ ≃ₜ S.pt ℂ × (n → ℂ) where
  toFun p := ((𝔸(n; S) ↘ S).pt p, ptCoord p)
  invFun w := pt w.1 w.2
  left_inv := pt_ptCoord
  right_inv _ := Prod.ext (pt_over ..) (ptCoord_pt ..)
  continuous_toFun :=
    (Scheme.Hom.continuous_pt _).prodMk <|
      continuous_iff_continuousAt.mpr fun z => (regAt_ptCoord (k := .hol) z).continuousAt
  continuous_invFun := continuous_iff_continuousAt.mpr fun _ =>
    (regAt_pt (k := .hol) regAt_fst regAt_snd).continuousAt

theorem ptHomeomorph_apply (p : 𝔸(n; S).pt ℂ) :
    ptHomeomorph n S p = ((𝔸(n; S) ↘ S).pt p, ptCoord p) := rfl

theorem ptHomeomorph_symm_apply (w : S.pt ℂ × (n → ℂ)) :
    (ptHomeomorph n S).symm w = pt w.1 w.2 := rfl

theorem regAt_ptHomeomorph (p : 𝔸(n; S).pt ℂ) : RegAt k (ptHomeomorph n S) p :=
  (Scheme.Hom.regAt_pt _ p).prodMk (regAt_ptCoord _)

theorem regAt_ptHomeomorph_symm (w : S.pt ℂ × (n → ℂ)) :
    RegAt k (ptHomeomorph n S).symm w :=
  regAt_pt regAt_fst regAt_snd

def ptChart (n : Type) (S : Scheme.{0}) :
    Chart (𝔸(n; S).pt ℂ) (S.pt ℂ × (n → ℂ)) :=
  RegChart.ofHomeomorph _ regAt_ptHomeomorph regAt_ptHomeomorph_symm

@[simp] theorem ptChart_source : (ptChart n S).source = Set.univ := rfl
@[simp] theorem ptChart_target : (ptChart n S).target = Set.univ := rfl
@[simp] theorem coe_ptChart : ⇑(ptChart n S) = ptHomeomorph n S := rfl
@[simp] theorem coe_ptChart_symm : ⇑(ptChart n S).symm = (ptHomeomorph n S).symm := rfl

variable {s : S.pt ℂ}

def anHomeomorph (n : Type) (s : S.pt ℂ) :
    (𝔸(n; S) ↘ S).An s ≃ₜ (n → ℂ) where
  toFun p := ptCoord p.1
  invFun v := ⟨pt s v, pt_over ..⟩
  left_inv p := Subtype.ext ((congrArg (pt · (ptCoord p.1)) p.2.symm).trans (pt_ptCoord p.1))
  right_inv _ := ptCoord_pt ..
  continuous_toFun := ((ptHomeomorph n S).continuous.comp continuous_subtype_val).snd
  continuous_invFun :=
    ((ptHomeomorph n S).symm.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _

theorem anHomeomorph_apply (p : (𝔸(n; S) ↘ S).An s) :
    anHomeomorph n s p = ptCoord p.1 := rfl

theorem anHomeomorph_symm_val (v : n → ℂ) :
    ((anHomeomorph n s).symm v).1 = pt s v := rfl

theorem regAt_anHomeomorph (p : (𝔸(n; S) ↘ S).An s) :
    RegAt k (anHomeomorph n s) p :=
  (regAt_ptCoord _).comp regAt_subtype_val

theorem regAt_anHomeomorph_symm (s : S.pt ℂ) (v : n → ℂ) :
    RegAt k (anHomeomorph n s).symm v :=
  regAt_subtype.mpr (regAt_pt regAt_const regAt_id)

def anChart (n : Type) (s : S.pt ℂ) :
    Chart ((𝔸(n; S) ↘ S).An s) (n → ℂ) :=
  RegChart.ofHomeomorph _ regAt_anHomeomorph (regAt_anHomeomorph_symm s)

@[simp] theorem anChart_source : (anChart n s).source = Set.univ := rfl
@[simp] theorem anChart_target : (anChart n s).target = Set.univ := rfl
@[simp] theorem coe_anChart : ⇑(anChart n s) = anHomeomorph n s := rfl
@[simp] theorem coe_anChart_symm : ⇑(anChart n s).symm = (anHomeomorph n s).symm := rfl

end AlgebraicGeometry.AffineSpace
