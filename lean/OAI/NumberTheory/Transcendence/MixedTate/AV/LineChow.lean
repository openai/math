module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.LineHol
public import OAI.NumberTheory.Transcendence.Geo.An.ChowSpec
import OAI.NumberTheory.Transcendence.MixedTate.AV.CodeDesc
import OAI.NumberTheory.Transcendence.MixedTate.AV.LineMult
import Mathlib.Analysis.Complex.Liouville

/-!
# Rigidity and algebraization of frames

Holomorphic frames on an AV admit conjugation. If normalized at
zero they descend.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp
open Analytic

variable {k : Type} [Field k] {s : (Sp k).pt ℂ}
    {Y : SFT (Sp k)} {A : AGp (Sp k)}

section
variable [ExpTheory] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

lemma eq_periodic (h : A.AbVar) {f : A.Lie s → F} (hf : Differentiable ℂ f)
    (per : ∀ z, ∀ v ∈ A.lattice s, f (z+v) = f z) (z z') :
    f z = f z' :=
  have := h.compact s
  hf.apply_eq_apply_of_bounded
    (isCompact_periodic hf.continuous (fun z v => per z v v.property)).isBounded z z'

lemma eq_hol (h : A.AbVar) {f : A.pt s → ℂ} (hf : ∀ x, HolAt f x) (x x') :
    f x = f x' := by
  obtain ⟨z,rfl⟩ := h.toGood.exp_surjective _ x
  obtain ⟨w,rfl⟩ := h.toGood.exp_surjective _ x'
  refine eq_periodic h (f := fun z => f (A.exp s z))
    (fun z => ((hf _).comp (regAt_exp z)).analyticAt.differentiableAt)
    (fun z v hv => by rw [map_add,mem_lattice.mp hv,add_zero]) z w

lemma frame_rigid (h : A.AbVar) {M : Y.X.Line} {y : A.pt s → Y.pt s}
    {a b : A.pt s → ℂˣ}
    (ha : ∀ x, LineHol Y M y a x) (hb : ∀ x, LineHol Y M y b x)
    {x₀} (e : a x₀ = b x₀) : a = b := by
  funext x
  have eq : a x / b x = a x₀ / b x₀ :=
    Units.ext (eq_hol h
      (fun x => regAt_complexUnits_iff.mp ((ha x).ratio (hb x))) x x₀)
  simpa [e,div_eq_one] using eq

lemma frame_comp_exp_iff {M : Y.X.Line} {y : A.pt s → Y.pt s}
    {a : A.pt s → ℂˣ} {z : A.Lie s} :
    LineHol Y M (fun w => y (A.exp s w)) (fun w => a (A.exp s w)) z ↔
      LineHol Y M y a (A.exp s z) := by
  refine ⟨fun h => ?_,fun h => h.comp (regAt_exp _)⟩
  obtain ⟨u,hu⟩ := M.exists_frame' (y (A.exp s z)).val.support
  rw [LineHol.frame_iff (regAt_comp_exp_iff.mp h.hol) hu,← regAt_comp_exp_iff]
  exact (LineHol.frame_iff h.hol hu).mp h

lemma hol_expAlg (z : A.Lie s) : HolAt (A.expAlg s) z :=
  (regAt_rawEquiv _).comp (regAt_exp z)

lemma descend_frame (h : A.AbVar) {M : Y.X.Line} {y : A.pt s → Y.pt s}
    {p : A.Lie s → ℂˣ}
    (hp : ∀ z, LineHol Y M (fun w => y (A.exp s w)) p z)
    (per : ∀ z, ∀ v ∈ A.lattice s, p (z+v) = p z) :
    ∃ a, (∀ x, LineHol Y M y a x) ∧ ∀ z, a (A.exp s z) = p z := by
  choose l hl using h.toGood.exp_surjective s
  have e (z) : p (l (A.exp s z)) = p z := by
    simpa using per z (l (A.exp s z) - z) (by simp [mem_lattice,hl])
  refine ⟨fun x => p (l x), fun x => ?_, e⟩
  obtain ⟨z,rfl⟩ := h.toGood.exp_surjective _ x
  rw [← frame_comp_exp_iff]
  simpa only [e] using hp z

end

variable [AlgebraizeMap]

/-- Holomorphicity survives field conjugation, even for a frame over
a possibly moving map into an ambient space carrying the line. -/
lemma conjugate_frame (h : A.AbVar) [IsQuasiProjective Y.π] {M : Y.X.Line}
    {y y' : A.pt s → Y.pt s} {p : A.pt s → ℂˣ}
    (hp : ∀ x, LineHol Y M y p x)
    (σ : ℂ ≃+* ℂ) (e : s.map σ.toRingHom = s)
    (hy : ∀ x, y' (A.map _ e x) = transferPt Y _ e (y x)) :
    ∃ q, (∀ x, LineHol Y M y' q x) ∧
      ∀ x, q (A.map _ e x) = Units.map σ.toRingHom (p x) := by
  have := gm_affine k
  have := h.projective
  have := h.smooth
  obtain ⟨z,b,hb,hz,hv⟩ := (lineCode_zlt Y M).conjugate
    (fun x => ((hp _).comp (regAt_rawEquiv_symm x)).lift) _ e
  have yz (t) : z t = y' ((A.rawEquiv s).symm t) := by
    obtain ⟨t,rfl⟩ := transfer_surjective A.alg σ e t
    obtain ⟨x,rfl⟩ := (A.rawEquiv s).surjective t
    rw [hz,transferPt_rawEquiv,Equiv.symm_apply_apply,Equiv.symm_apply_apply,hy]
  refine ⟨fun x => gmUnit (b (A.rawEquiv _ x)),fun x => ?_,fun x => ?_⟩
  · simpa [LineHol,yz] using (hb _).comp (regAt_rawEquiv x)
  · beta_reduce
    rw [← transferPt_rawEquiv,hv]
    simp

variable [ExpTheory]

lemma frame_conjugacy (h : A.AbVar) [IsQuasiProjective Y.π] {M : Y.X.Line}
    {y y' : A.pt s → Y.pt s} {p q : A.pt s → ℂˣ}
    (hp : ∀ x, LineHol Y M y p x) (hq : ∀ x, LineHol Y M y' q x)
    (σ : ℂ ≃+* ℂ) (e : s.map σ.toRingHom = s)
    (hy : ∀ x, y' (A.map _ e x) = transferPt Y _ e (y x))
    (o : q 0 = Units.map σ.toRingHom (p 0)) (x) :
    q (A.map _ e x) = Units.map σ.toRingHom (p x) := by
  obtain ⟨r,hr,er⟩ := conjugate_frame h hp σ e hy
  rw [frame_rigid h hq hr (x₀ := 0) (by rw [o,← er,map_zero]),er]

lemma algebraize_frame (h : A.AbVar) {L : A.alg.X.Line}
    {p : A.pt s → ℂˣ}
    (hp : ∀ x, LineHol A.alg L (A.rawEquiv s) p x) (o : p 0 = 1) :
    ∃ u : A.alg.X.Rawˣ, L.Reg u.val ∧ ∀ x : A.pt s, x.val.evalU u = p x := by
  have := gm_affine k
  have := h.projective
  have := h.smooth
  have := IsProjective.isQuasiProjective A.alg.π
  let a (x : A.alg.pt s) := gmOf s (p ((A.rawEquiv s).symm x))
  have ha (x) : (lineCode A.alg L).HolLift id a x := by
    simpa [a] using! ((hp _).comp (regAt_rawEquiv_symm x)).lift
  obtain ⟨b,hb,e⟩ := (lineCode_zlt _ _).algebraize_galois ha (by
    intro σ e x
    obtain ⟨x,rfl⟩ := (A.rawEquiv s).surjective x
    have eq := frame_conjugacy h hp hp σ e (fun _ => (transferPt_rawEquiv ..).symm)
      (by simp [o]) x
    simp only [transferPt_rawEquiv,a,Equiv.symm_apply_apply,eq]
    simp)
  refine ⟨b.unit,section_unit hb, fun x => ?_⟩
  simpa [e,a] using (locality_line hb).unit_eval (A.rawEquiv s x)

lemma trivial_frame (h : A.AbVar) {L : A.alg.X.Line}
    {p : A.Lie s → ℂˣ} (hp : ∀ z, LineHol A.alg L (A.expAlg s) p z)
    (per : ∀ z, ∀ v ∈ A.lattice s, p (z+v) = p z) :
    L.Isomorphic 1 := by
  obtain ⟨a,ha,-⟩ := descend_frame h (y := A.rawEquiv s) hp per
  obtain ⟨u,hu,-⟩ := algebraize_frame h
    (p := fun x => a x / a 0) (fun x => (ha x).div_fun regAt_const) (by simp)
  exact (lineCode_split (X := A.alg)).mp ⟨_,unitCochain_section hu⟩

end OAI.NumberTheory.Transcendence.AGp
