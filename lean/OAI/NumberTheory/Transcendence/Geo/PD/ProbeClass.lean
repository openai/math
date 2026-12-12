module

public import OAI.NumberTheory.Transcendence.Geo.PD.ThomAPI
public import OAI.NumberTheory.Transcendence.Geo.PD.Line
public import OAI.NumberTheory.Transcendence.Geo.Betti.Normal
import OAI.NumberTheory.Transcendence.Geo.An.Eval
import OAI.NumberTheory.Transcendence.Geo.Betti.CupFlip
import OAI.NumberTheory.Transcendence.Geo.Betti.SubExcise
import OAI.NumberTheory.Transcendence.Geo.Point.ProdProperty
import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import Mathlib.Analysis.Convex.Contractible

/-! # The probe class

The orientation of the origin on the product of projective lines,
forgotten to ordinary cohomology, is the product of the generators
normalized by the positive loop via the projective-line comparison.
-/

@[expose] public section
noncomputable section

open CategoryTheory Set OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti OAI.NumberTheory.Transcendence.Analytic

namespace AlgebraicGeometry.SFT

variable {S : Scheme.{0}} {D U X Y : SFT S} {i : D ⟶ X} {j : U ⟶ X} {r : ℕ}
  {s : S.pt ℂ}

lemma holIsoAt_prodPtHomeo (x : (X.prod Y).pt s) :
    HolIsoAt (prodPtHomeo X Y s) x :=
  let e := (prod_pb X Y).anProdHomeomorph (s := s) (fst X Y).over
  ⟨(prod_pb X Y).regAt_anProdHomeomorph (fst X Y).over x, e.symm,
   (prod_pb X Y).regAt_anProdHomeomorph_symm (fst X Y).over _,
   .of_forall fun _ => e.symm_apply_apply _, .of_forall fun _ => e.apply_symm_apply _⟩

lemma range_an_section (i : base S ⟶ X) (s : S.pt ℂ) :
    range (i.an s) = {i.an s (basePt s)} :=
  have : Nonempty ((base S).pt s) := ⟨basePt s⟩
  range_eq_singleton fun _ => congrArg (i.an s) (Subsingleton.elim ..)

variable [Purity] [AnRegular]

set_option backward.isDefEq.respectTransparency.types false in
lemma ThomPair.relPullH_stdTheta (h : ThomPair i j r) (R : Type) [CommRing R]
    (f : C(X.pt s, Fin r → ℂ)) (g : C(U.pt s, StdTheta.punct r))
    (w : f.comp (j.an s) = (subVal _).comp g)
    (hn : ∀ x ∈ range (i.an s), NormalCoord (range (i.an s)) x f) :
    relPullH R _ _ _ _ w _ (stdTheta R r) = h.theta s R := by
  have hf : MapsTo f (range (i.an s))ᶜ {0}ᶜ := by
    rw [← h.range_an]
    rintro _ ⟨x,rfl⟩
    exact (show f _ = (g x).val from DFunLike.congr_fun w x) ▸ (g x).property
  rw [theta, ← (h.pureSupport s).subPull_stdTheta R f hf hn,
      TruePair.supportEquiv, subEquiv_apply, subPull_def, relPullH_comp_apply]
  have e : (subMap f hf).comp (subRep _ _ (h.range_an s)) = g :=
    ContinuousMap.ext fun x => Subtype.ext (DFunLike.congr_fun w x)
  simp only [e, ContinuousMap.comp_id]

section

variable {k : Type} [CommRing k] (s : (Sp k).pt ℂ) (R : Type) [CommRing R]

namespace PlineH

set_option backward.isDefEq.respectTransparency.types false in
lemma theta_toA1 :
    (thomPair_toA1 k).theta s R = boundary s R ((loopEquiv s R).symm 1) := by
  let e := A1.ptEquiv s
  let f : C((A1 k).pt s, Fin 1 → ℂ) :=
    ⟨fun x _ => e x, continuous_pi fun _ => (A1.anHomeomorph s).continuous⟩
  have c (x) : f ((Gm.toA1 k).an s x) 0 = (Gm.anHomeomorph s x : ℂ) :=
    Gm.ptEquiv_toA1_pt x
  let g : C((Gm k).pt s, StdTheta.punct 1) :=
    ⟨fun x => ⟨f ((Gm.toA1 k).an s x), fun hx =>
      (Gm.anHomeomorph s x).ne_zero ((c x).symm.trans
        (congrFun (mem_singleton_iff.mp hx) 0))⟩, by fun_prop⟩
  have hc : StdTheta.first.comp g = Gm.anHomeomorph s :=
    ContinuousMap.ext fun x => Units.ext (c x)
  rw [← (thomPair_toA1 k).relPullH_stdTheta R f g rfl,
    relPull_stdTheta_one, hc, boundary_apply]
  · change _ = δH R _ _ ((Gm.bettiEquiv s).symm 1)
    rw [Gm.bettiEquiv_symm_apply]
    rfl
  · rw [range_an_section]
    rintro x (rfl : x = _)
    apply NormalCoord.singleton
    · refine ⟨regAt_pi.mpr (fun _ => A1.regAt_ptEquiv _), fun z => e.symm (z 0),
        (A1.regAt_ptEquiv_symm s _).comp (regAt_apply 0),
        .of_forall (fun _ => e.symm_apply_apply _), .of_forall fun z => ?_⟩
      exact funext fun j => (e.apply_symm_apply (z 0)).trans (congrArg z (Subsingleton.elim ..))
    · exact funext fun _ => (A1.ptEquiv_sectionOf_pt ..).trans (map_zero _)

lemma generator_one_eq :
    generator s R 1 = πH R _ _ ((thomPair_plineChart k).theta s R) := by
  have e := (thomPair_toA1 k).relPullH_theta (thomPair_plineChart k) s R
    (pline_zero_sq k) (pline_overlap k).w
  rw [generator, LinearEquiv.trans_apply]
  exact ofGm_of_boundary s R (e.trans (theta_toA1 s R))

end PlineH

end
/-! ## Orientation of products -/

lemma ThomPair.πH_theta_prod {E V Z W : SFT S} {k : E ⟶ Y} {l : V ⟶ Y}
    {a : Z ⟶ X.prod Y} {b : W ⟶ X.prod Y} {t d : ℕ}
    (h : ThomPair i j r) (h' : ThomPair k l t) (hp : ThomPair a b d)
    (hd : d = r+t)
    (he : prodPtHomeo X Y s ⁻¹' (range (i.an s) ×ˢ range (k.an s)) = range (a.an s))
    (R : Type) [CommRing R] :
    πH R _ _ (hp.theta s R) =
      cupH (by omega)
        (pullH R ((X.fst Y).an s) _ (πH R _ _ (h.theta s R)))
        (pullH R ((X.snd Y).an s) _ (πH R _ _ (h'.theta s R))) := by
  subst d
  let f : C((X.prod Y).pt s, X.pt s × Y.pt s) := prodPtHomeo X Y s
  have hx := h.pureSupport s
  have hy := h'.pureSupport s
  have hf := (hx.prod hy).normal.transverse (f := f) he fun _ _ => holIsoAt_prodPtHomeo _
  rw [πH_theta, πH_theta, πH_theta,
    ← (hp.pureSupport s).subPull_theta R (hx.prod hy) hf, πH_subPull, Purity.prod R hx hy,
    pullH_cupH, ← pullH_comp_apply, ← pullH_comp_apply]
  rfl

lemma ThomPair.πH_theta_zero (h : ThomPair i j 0) (he : range (i.an s) = univ)
    (R : Type) [CommRing R] :
    πH R _ _ (h.theta s R) = constClass _ 1 := by
  let f : C(X.pt s, Fin 0 → ℂ) := .const _ 0
  have hf : MapsTo f (range (i.an s))ᶜ {0}ᶜ := by rw [he, compl_univ]; exact mapsTo_empty _ _
  have hn : ∀ x ∈ range (i.an s), NormalCoord (range (i.an s)) x f := by
    rw [he]
    exact fun _ _ => .of_mem_nhds Filter.univ_mem
  rw [πH_theta, ← (h.pureSupport s).subPull_stdTheta R f hf hn, πH_subPull, πH_stdTheta_zero]
  exact pullH_constClass ..

omit [Purity] [AnRegular] in
lemma prodPtHomeo_preimage_pair (a : base S ⟶ X) (b : base S ⟶ Y) (s : S.pt ℂ) :
    prodPtHomeo X Y s ⁻¹' (range (a.an s) ×ˢ range (b.an s)) =
      range ((pair a b).an s) := by
  rw [range_an_section, range_an_section, range_an_section, singleton_prod_singleton]
  have e : prodPtHomeo X Y s ((pair a b).an s (basePt s)) =
      (a.an s (basePt s), b.an s (basePt s)) :=
    Prod.ext (DFunLike.congr_fun ((comp_an ..).symm.trans (by rw [pair_fst])) _)
      (DFunLike.congr_fun ((comp_an ..).symm.trans (by rw [pair_snd])) _)
  rw [← e]
  exact Set.ext fun _ => (prodPtHomeo X Y s).injective.eq_iff

/-! ## Orientation of the probe -/

def probeClass [IsLocallyNoetherian S] (s : S.pt ℂ) (R : Type) [CommRing R] (a : ℕ) :
    cohom R ((probe S a).pt s) (2*a) :=
  πH R _ _ ((thomPair_probeZero S a).theta s R)

lemma probeClass_zero [IsLocallyNoetherian S] (s : S.pt ℂ) (R : Type) [CommRing R] :
    probeClass s R 0 = constClass _ 1 := by
  apply ThomPair.πH_theta_zero
  exact eq_univ_of_forall fun x => ⟨basePt s, (inferInstance :
    (Subsingleton ((base S).pt s))).allEq _ _⟩

lemma probeClass_succ {k : Type} [CommRing k] [IsLocallyNoetherian (Sp k)]
    (s : (Sp k).pt ℂ) (R : Type) [CommRing R] (a : ℕ) :
    probeClass s R (a+1) =
      cupH (by omega)
        (pullH R ((fst _ (probe (Sp k) a)).an s) 2 (PlineH.generator s R 1))
        (pullH R ((snd (pline (Sp k)) _).an s) _ (probeClass s R a)) := by
  rw [PlineH.generator_one_eq]
  exact (thomPair_plineChart k).πH_theta_prod (thomPair_probeZero _ _)
    (thomPair_probeZero _ _) (Nat.add_comm ..)
    ((prodPtHomeo_preimage_pair _ _ s).trans (by erw [probeZero_succ])) R

/-! ## Detecting coefficients after forgetting support

No field requirement. On `P¹ × Y`, the product with the
orientation of `P¹` is injective, by the Thom isomorphism
for `{0} × Y` and surjectivity of restriction to `A¹ × Y`.
Iterate along the factors of the probe.
-/

variable (s) (R : Type) [CommRing R]

omit [Purity] [AnRegular] in
lemma bijective_pullH_snd [ContractibleSpace (X.pt s)] (n : ℤ) :
    Function.Bijective (pullH R ((X.snd Y).an s) n) :=
  pullH_bijective_triv R _ ((prodPtHomeo X Y s).trans (.prodComm _ _)) (fun _ => rfl) n

omit [Purity] [AnRegular] in
lemma injective_πH_prodMap [ContractibleSpace (U.pt s)] (n : ℤ) :
    Function.Injective (πH R ((prodMap j (𝟙 Y)).an s) n) := by
  let e := Cx.fiber.les (pull R ((prodMap j (𝟙 Y)).an s))
  have w := sub_add_cancel n 1
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := (e.left w x).mp hx
  apply (e.right w y).mpr
  obtain ⟨z,rfl⟩ := (bijective_pullH_snd s R _).surjective y
  refine ⟨pullH R ((X.snd Y).an s) _ z, ?_⟩
  change pullH R ((prodMap j (𝟙 Y)).an s) _ (pullH R _ _ z) = _
  rw [← pullH_comp_apply, ← comp_an, prodMap_snd, Category.comp_id]

lemma ThomPair.injective_cup_theta_prod (h : ThomPair i j r)
    [ContractibleSpace (D.pt s)] [ContractibleSpace (U.pt s)] [Smooth Y.π]
    {m n : ℤ} (hm : 2*(r : ℤ)+m=n) :
    Function.Injective (fun x =>
      cupH hm
        (pullH R ((X.fst Y).an s) _ (πH R _ _ (h.theta s R)))
        (pullH R ((X.snd Y).an s) m x)) := by
  have sq := isPullback_of_hom (isPullback_prodMap_id i Y)
  have op := isPullback_of_hom (isPullback_prodMap_id j Y)
  have hp := h.of_pullback_smooth sq op
  have hπ : πH R _ _ (hp.theta s R) =
      pullH R ((X.fst Y).an s) _ (πH R _ _ (h.theta s R)) := by
    rw [← hp.relPullH_theta h s R sq op.w, πH_relPullH]
  have w : m+2*(r : ℤ) = n := (add_comm ..).trans hm
  have e (x) : hp.thom s R w (pullH R ((D.snd Y).an s) m x) =
      relCupRightH w (pullH R ((X.snd Y).an s) m x) (hp.theta s R) := by
    rw [← hp.thom_pullH, ← pullH_comp_apply, ← comp_an, prodMap_snd, Category.comp_id]
  intro x y hxy
  apply (bijective_pullH_snd (X := D) s R _).injective
  apply (hp.thom s R w).injective
  apply injective_πH_prodMap s R
  rw [e, e, πH_relCupRightH, πH_relCupRightH, hπ]
  dsimp only at hxy
  rw [cupH_comm w, cupH_comm w, hxy]

set_option backward.isDefEq.respectTransparency.types false in
lemma injective_smul_probeClass {k : Type} [CommRing k] [IsLocallyNoetherian (Sp k)]
    (s : (Sp k).pt ℂ) (R : Type) [CommRing R] (a : ℕ) :
    Function.Injective (fun c : R => c • probeClass s R a) := by
  have : Nonempty ((base (Sp k)).pt s) := ⟨basePt s⟩
  induction a with
  | zero =>
    rw [probeClass_zero]
    intro c d h
    change c • constClass _ (1 : R) = d • constClass _ (1 : R) at h
    have e := congrArg (value (X := (probe (Sp k) 0).pt s) (basePt s)) h
    simpa only [value_smul, value_constClass, smul_eq_mul, mul_one] using e
  | succ a ih =>
    have : ContractibleSpace ((A1 k).pt s) := (A1.anHomeomorph s).contractibleSpace
    intro c d h
    dsimp only at h
    rw [probeClass_succ, PlineH.generator_one_eq] at h
    apply ih
    apply (thomPair_plineChart k).injective_cup_theta_prod s R
      (n := 2*((a+1 : ℕ) : ℤ)) (by omega)
    dsimp only
    rw [map_smul, map_smul, map_smul, map_smul]
    exact h

lemma probe_injective {k : Type} [CommRing k] [IsLocallyNoetherian (Sp k)]
    (s : (Sp k).pt ℂ) (R : Type) [CommRing R] (a : ℕ) :
    Function.Injective (πH R ((probeZero (Sp k) a).offImm.an s) (2*a)) := by
  have : Nonempty ((base (Sp k)).pt s) := ⟨basePt s⟩
  have h := (thomPair_probeZero _ a).bijective_smul_theta s R
  intro x y e
  obtain ⟨x,rfl⟩ := h.surjective x
  obtain ⟨y,rfl⟩ := h.surjective y
  rw [map_smul, map_smul] at e
  rw [injective_smul_probeClass s R a e]

end AlgebraicGeometry.SFT
