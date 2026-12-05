module

public import OAI.Yamabe.Degree.ParameterRegularity
import OAI.Yamabe.Fredholm.ColumnStabilization
import OAI.Yamabe.Gauge.Conjugation
import OAI.Yamabe.Gauge.Slice
import OAI.Yamabe.Manifolds.Lie.Basic
import OAI.Yamabe.Degree.Linearization
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.LocallyConvex.HahnBanach

namespace OAI

set_option autoImplicit false

noncomputable section

namespace Yamabe.Degree.SliceCharts

/-!
## Sliced: IFT chart criterion for a local presentation by sliced zeros

Auxiliary lemma for regular gauge moduli spaces: `M` embeds into `Q`; around `m`,
present it as the image of the zeros of a submersion `F : Z → T` near `z` under
an open quotient map `q : Z → Q`. Then invariant smooth observations on `Z`
with derivative detecting tangent directions (iso on `ker F'`) define charts,
with transition derivative computed in that fixed slice/presentation.

Only `C¹` is used. The coordinate target `E` will be finite-dimensional.
-/

section Sliced

open Filter Topology Set Asymptotics

theorem chart_if
    {M Q E : Type*} [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace E]
    {h : M → Q} (hh : IsEmbedding h) {m : M}
    {e : M → E} (he : ∀ᶠ n in 𝓝 m, ContinuousAt e n)
    (d : E → Q) (hleft : ∀ᶠ n in 𝓝 m, d (e n) = h n)
    (hd : ∀ᶠ y in 𝓝 (e m), ContinuousAt d y)
    (hright : ∀ᶠ y in 𝓝 (e m), ∃ n, h n = d y ∧ e n = y) :
    ∃ U : Set M, IsOpen U ∧ m ∈ U ∧ IsOpenEmbedding (U.domRestrict e) := by
  have ht := he.self_of_nhds
  have ho : ∀ᶠ n in 𝓝 m, 𝓝 (e n) ≤ map e (𝓝 n) := by
    filter_upwards [hleft, ht.eventually hd, ht.eventually hright.eventually_nhds]
      with n hn hc hr
    have hc' : Tendsto d (𝓝 (e n)) (𝓝 (h n)) := hn ▸ hc
    apply le_map_iff.mpr
    intro s hs
    rw [hh.nhds_eq_comap] at hs
    obtain ⟨t, ht, hs⟩ := mem_comap.mp hs
    filter_upwards [hr, hc'.eventually_mem ht] with y hy hy'
    obtain ⟨n', hn', rfl⟩ := hy
    exact ⟨n', hs (show h n' ∈ t from hn'.symm ▸ hy'), rfl⟩
  obtain ⟨U, hU, hUo, hm⟩ := mem_nhds_iff.mp (he.and (hleft.and ho))
  refine ⟨U, hUo, hm, isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨continuous_iff_continuousAt.mpr fun n => ?_, ?_, isOpenMap_iff_nhds_le.mpr fun n => ?_⟩⟩
  · exact (hU n.2).1.comp continuous_subtype_val.continuousAt
  · intro n n' eqn
    exact Subtype.ext (hh.injective <| (hU n.2).2.1.symm.trans <|
      (congrArg d eqn).trans (hU n'.2).2.1)
  · change _ ≤ map (e ∘ Subtype.val) _
    rw [← map_map, hUo.isOpenEmbedding_subtypeVal.map_nhds_eq]
    exact (hU n.2).2.2

variable {Z T E : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem strict_cont {f : Z → T} {f' : Z →L[ℝ] T} {z : Z}
    (hf : HasStrictFDerivAt f f' z) : ∀ᶠ x in 𝓝 z, ContinuousAt f x := by
  obtain ⟨_, s, hs, hl⟩ := hf.exists_lipschitzOnWith
  exact (eventually_eventually_nhds.mpr hs).mono fun _ hx => hl.continuousOn.continuousAt hx

variable {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]

structure Sliced (q : Z → Q) (F : Z → T) (D : Z →L[ℝ] T)
    (h : M → Q) (z : Z) (m : M) : Prop where
  cont : Continuous q
  isOpen : IsOpenMap q
  embedding : IsEmbedding h
  base : h m = q z
  zero : F z = 0
  deriv : HasStrictFDerivAt F D z
  surj : Function.Surjective D
  toRange : ∀ᶠ x in 𝓝 z, F x = 0 → q x ∈ range h
  lift : ∀ s ∈ 𝓝 z, ∀ᶠ n in 𝓝 m, ∃ x ∈ s, F x = 0 ∧ h n = q x

variable [CompleteSpace Z] [CompleteSpace T] [CompleteSpace E]
  {q : Z → Q} {F : Z → T} {D : Z →L[ℝ] T}
  {h : M → Q} {z : Z} {m : M}

theorem pair_iso {C : Z →L[ℝ] E} (a : D.ker ≃L[ℝ] E)
    (hs : Function.Surjective D) (ha : ∀ x : D.ker, a x = C x) :
    ∃ g : Z ≃L[ℝ] T × E, g.toContinuousLinearMap = D.prod C := by
  have hb : Function.Bijective (D.prod C) := by
    rw [ContinuousLinearMap.bijective_prod_iff]
    exact ⟨hs, (show (fun x : D.ker => C x) = a from (funext ha).symm).symm ▸ a.bijective⟩
  exact ⟨ContinuousLinearEquiv.ofBijective (D.prod C) (LinearMap.ker_eq_bot.mpr hb.1)
    (LinearMap.range_eq_top.mpr hb.2), rfl⟩

variable {k : Q → E} {C : Z →L[ℝ] E}

theorem Sliced.exists_lift (s : Sliced q F D h z m)
    (hk : HasStrictFDerivAt (k ∘ q) C z)
    (a : D.ker ≃L[ℝ] E) (ha : ∀ x : D.ker, a x = C x) :
    ∃ l : E → Z, HasStrictFDerivAt l (D.ker.subtypeL ∘L a.symm) (k (h m)) ∧
      l (k (h m)) = z ∧
      (∀ᶠ n in 𝓝 m, q (l (k (h n))) = h n) ∧
      (∀ᶠ y in 𝓝 (k (h m)), ∃ n, h n = q (l y) ∧ k (h n) = y) := by
  obtain ⟨g, hg⟩ := pair_iso a s.surj ha
  let G (x : Z) := (F x, k (q x))
  have hG : HasStrictFDerivAt G (g : Z →L[ℝ] T × E) z :=
    (s.deriv.prodMk hk).congr_fderiv hg.symm
  let i := ContinuousLinearMap.inr ℝ T E
  have hi : i (k (h m)) = G z := Prod.ext s.zero.symm (congrArg k s.base)
  have hit : Tendsto i (𝓝 (k (h m))) (𝓝 (G z)) := hi ▸ i.continuous.tendsto _
  let l := hG.localInverse G g z ∘ i
  refine ⟨l, ?_, ?_, ?_, ?_⟩
  · have ht := hG.to_localInverse
    rw [← hi] at ht
    refine (ht.comp _ i.hasStrictFDerivAt).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun y => g.injective ?_
    change g (g.symm (i y)) = g (a.symm y)
    rw [g.apply_symm_apply]
    change i y = g.toContinuousLinearMap (a.symm y)
    rw [hg]
    exact Prod.ext (show 0 = D _ from Eq.symm (a.symm y).2)
      (((ha _).symm.trans (a.apply_symm_apply y)).symm)
  · change hG.localInverse G g z (i _) = _
    rw [hi]
    exact hG.localInverse_apply_image
  · filter_upwards [s.lift _ hG.eventually_left_inverse] with n hn
    obtain ⟨x, hx, hz, hq⟩ := hn
    have hix : i (k (h n)) = G x := Prod.ext hz.symm (congrArg k hq)
    unfold l
    rw [Function.comp_apply, hix]
    exact (congrArg q hx).trans hq.symm
  · have hl : Tendsto l (𝓝 (k (h m))) (𝓝 z) := hG.localInverse_tendsto.comp hit
    filter_upwards [hit.eventually hG.eventually_right_inverse,
      hl.eventually s.toRange] with y hy ht
    obtain ⟨n, hn⟩ := ht (congrArg Prod.fst hy)
    exact ⟨n, hn, (congrArg k hn).trans (congrArg Prod.snd hy)⟩

omit [CompleteSpace Z] [CompleteSpace E] [CompleteSpace T] in
theorem Sliced.eventually_cont (s : Sliced q F D h z m)
    (hk : HasStrictFDerivAt (k ∘ q) C z) :
    ∀ᶠ n in 𝓝 m, ContinuousAt (k ∘ h) n := by
  have : ∀ᶠ y in 𝓝 (h m), ContinuousAt k y := by
    rw [s.base, ← s.isOpen.map_nhds_eq s.cont.continuousAt, eventually_map]
    filter_upwards [strict_cont hk] with x hx
    rw [ContinuousAt, ← s.isOpen.map_nhds_eq s.cont.continuousAt, tendsto_map'_iff]
    exact hx
  filter_upwards [(s.embedding.continuous.tendsto m).eventually this] with n hn
  exact hn.comp s.embedding.continuous.continuousAt

theorem Sliced.chart (s : Sliced q F D h z m)
    (hk : HasStrictFDerivAt (k ∘ q) C z)
    (a : D.ker ≃L[ℝ] E) (ha : ∀ x : D.ker, a x = C x) :
    ∃ U : Set M, IsOpen U ∧ m ∈ U ∧ IsOpenEmbedding (U.domRestrict (k ∘ h)) := by
  obtain ⟨l, hl, _, hleft, hright⟩ := s.exists_lift hk a ha
  refine chart_if s.embedding (s.eventually_cont hk) (q ∘ l) hleft ?_ hright
  exact (strict_cont hl).mono fun _ hn => s.cont.continuousAt.comp hn

theorem Sliced.compare (s : Sliced q F D h z m)
    (hk : HasStrictFDerivAt (k ∘ q) C z)
    (a : D.ker ≃L[ℝ] E) (ha : ∀ x : D.ker, a x = C x)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {k' : Q → E'} {C' : Z →L[ℝ] E'}
    (hk' : HasStrictFDerivAt (k' ∘ q) C' z)
    (a' : D.ker ≃L[ℝ] E') (ha' : ∀ x : D.ker, a' x = C' x) :
    (fun n => k' (h n) - k' (h m) - a' (a.symm (k (h n) - k (h m)))) =o[𝓝 m]
      fun n => k (h n) - k (h m) := by
  obtain ⟨l, hl, hz, hleft, _⟩ := s.exists_lift hk a ha
  rw [← hz] at hk'
  refine ((hk'.comp _ hl).hasFDerivAt.isLittleO.comp_tendsto
    ((s.eventually_cont hk).self_of_nhds)).congr' ?_ .rfl
  filter_upwards [hleft] with n hn
  simp only [Function.comp_apply, hn, hleft.self_of_nhds, ha']
  rfl

end Sliced

/-!
## Frame: Framing an oriented kernel

On a regular slice, we orient the kernel of a surjective Fredholm operator `D`.
A positive chart will be characterized by a linear map `R` on the ambient space
(derivative of an invariant observable) satisfying `Frames D d R o`: it induces
an isomorphism on the kernel carrying its orientation to `o`.
-/

section Frame

open Filter Topology Function
open Yamabe.Fredholm

variable {Z T E : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Frames (D : Z →L[ℝ] T) (d : DetOrientation D) (R : Z →L[ℝ] E)
    (o : LinearOrientation E) : Prop where
  bij : Bijective (DetOrientation.row D R)
  pos : LinearOrientation.fmap (DetOrientation.row D R) (DetOrientation.kernelOrientation D d) = o

variable {D : Z →L[ℝ] T} {R : Z →L[ℝ] E} {d : DetOrientation D} {o : LinearOrientation E}

theorem Frames.exists_equiv [FiniteDimensional ℝ D.ker] (h : Frames D d R o) :
    ∃ a : D.ker ≃L[ℝ] E,
      (∀ x : D.ker, a x = R x) ∧ LinearOrientation.map a.toLinearEquiv (DetOrientation.kernelOrientation D d) = o := by
  refine ⟨(LinearEquiv.ofBijective _ h.bij).toContinuousLinearEquiv, fun _ => rfl, ?_⟩
  have hh := h.pos
  rw [LinearOrientation.fmap_of_bijective h.bij] at hh
  exact hh

theorem Frames.map (h : Frames D d R o) (hs : Surjective D)
    {Z' T' : Type} [NormedAddCommGroup Z'] [NormedSpace ℝ Z']
    [NormedAddCommGroup T'] [NormedSpace ℝ T']
    {D' : Z' →L[ℝ] T'} {R' : Z' →L[ℝ] E}
    {p : Z →L[ℝ] Z'} {q : T →L[ℝ] T'}
    (hq : D.IsQuasiIso D' p q) (hp : ∀ z, R' (p z) = R z) :
    Frames D' (DetOrientation.map D D' p q d) R' o := by
  have hc : (DetOrientation.row D' R').comp (D.kerMap D' p).toLinearMap = DetOrientation.row D R := by
    apply LinearMap.ext
    intro x
    change R' (D.kerMap D' p x) = R x
    rw [ContinuousLinearMap.kerMap_apply hq.comm, hp]
  have hb := h.bij
  rw [← hc] at hb
  have hb' := (hq.ker_bijective.of_comp_iff (DetOrientation.row D' R')).mp hb
  refine ⟨hb', ?_⟩
  rw [DetOrientation.kernelOrientation_map hs, ← LinearOrientation.fmap_comp_apply hb', hc, h.pos]
  exact hq.ker_bijective

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {C : P →L[ℝ] T} {pOri : LinearOrientation P} {K : (Z × P) →L[ℝ] E}

def FramesAug (D : Z →L[ℝ] T) (d : DetOrientation D) (C : P →L[ℝ] T) (pOri : LinearOrientation P)
    (K : (Z × P) →L[ℝ] E) (o : LinearOrientation E) : Prop :=
  Frames (D.coprod C) (DetOrientation.augment D C d pOri) K o

theorem Frames.aug (h : Frames D d R o)
    (hf : D.IsFredholm) (hs : Surjective D) (C : P →L[ℝ] T) (pOri : LinearOrientation P) :
    Frames (D.coprod C) (DetOrientation.augment D C d pOri)
      (R.prodMap (.id ℝ P)) (LinearOrientation.prod o pOri) := by
  have hb : Bijective (D.prod R) := (ContinuousLinearMap.bijective_prod_iff R).mpr ⟨hs, h.bij⟩
  refine ⟨DetOrientation.bijective_row (DetOrientation.augment_border hb C), ?_⟩
  rw [DetOrientation.frameOrientation_kernelOrientation hf hb, h.pos]

theorem FramesAug.parameter (hb : Bijective D) (d : DetOrientation D) (C : P →L[ℝ] T)
    (pOri : LinearOrientation P) :
    FramesAug D d C pOri (.snd ℝ Z P) ((d /ₛ DetOrientation.plus D) • pOri) := by
  have hf := ContinuousLinearMap.isFredholm_of_bijective hb
  have : Subsingleton D.ker := by
    rw [show D.ker = ⊥ from LinearMap.ker_eq_bot.mpr hb.1]
    infer_instance
  -- A trivial frame.
  let R : Z →L[ℝ] D.ker := 0
  have hz : Frames D d R (DetOrientation.kernelOrientation D d) := by
    have hi : DetOrientation.row D R = LinearMap.id := LinearMap.ext fun _ => Subsingleton.elim _ _
    exact ⟨by rw [hi]; exact bijective_id, by rw [hi, LinearOrientation.fmap_id]; rfl⟩
  -- Extend and drop the zero factor.
  have ha := hz.aug hf hb.2 C pOri
  let snd := LinearMap.snd ℝ D.ker P
  have bs : Bijective snd :=
    ⟨fun _ _ h => Prod.ext (Subsingleton.elim ..) h, fun p => ⟨(0, p), rfl⟩⟩
  refine ⟨bs.comp ha.bij, ?_⟩
  change LinearOrientation.fmap (snd.comp (DetOrientation.row _ (R.prodMap (.id ℝ P)))) _ = _
  have hsg : DetOrientation.kernelOrientation D d = (d /ₛ DetOrientation.plus D) • LinearOrientation.pos D.ker := by
    rw [← DetOrientation.kernelOrientation_plus, ← SignEquiv.map_smul, sdiv_smul]
  rw [LinearOrientation.fmap_comp_apply bs ha.bij, ha.pos, hsg, SignEquiv.map_smul, SignEquiv.smul_apply,
    SignEquiv.map_smul, LinearOrientation.fmap_snd]

theorem FramesAug.map_of_bijective (h : FramesAug D d C pOri K o)
    (hf : D.IsFredholm) (hs : Surjective (D.coprod C))
    {P' : Type} [NormedAddCommGroup P'] [NormedSpace ℝ P']
    {D' : Z →L[ℝ] T} {C' : P' →L[ℝ] T} {K' : (Z × P') →L[ℝ] E}
    {p : Z →L[ℝ] Z} {q : T →L[ℝ] T} (hq : D.IsQuasiIso D' p q)
    (r : P →L[ℝ] P') (hr : Bijective r)
    (hc : ∀ v, C' (r v) = q (C v)) (hk : ∀ z v, K' (p z, r v) = K (z, v)) :
    FramesAug D' (DetOrientation.map D D' p q d) C' (LinearOrientation.fmap r.toLinearMap pOri) K' o := by
  unfold FramesAug
  rw [← DetOrientation.map_augment hf hq hr hc]
  exact Frames.map h hs (hq.coprod hr hc) (fun w => hk w.1 w.2)

theorem FramesAug.map (h : FramesAug D d C pOri K o)
    (hf : D.IsFredholm) (hs : Surjective (D.coprod C))
    {D' : Z →L[ℝ] T} {C' : P →L[ℝ] T} {K' : (Z × P) →L[ℝ] E}
    {p : Z →L[ℝ] Z} {q : T →L[ℝ] T} (hq : D.IsQuasiIso D' p q)
    (hc : ∀ v, C' v = q (C v)) (hk : ∀ z v, K' (p z, v) = K (z, v)) :
    FramesAug D' (DetOrientation.map D D' p q d) C' pOri K' o := by
  have hh := h.map_of_bijective hf hs hq (.id ℝ P) bijective_id hc hk
  simpa using hh

/-- Enlarging a parameter augmentation: if the new columns restrict to the old ones
and the new readout appends projection onto the new parameters, the new readout
frames with product orientation. -/
theorem FramesAug.extend (h : FramesAug D d C pOri K o)
    (hf : D.IsFredholm) (hs : Surjective (D.coprod C))
    {S P' : Type}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup P'] [NormedSpace ℝ P']
    (sOri : LinearOrientation S) (e : (P × S) ≃L[ℝ] P')
    {C' : P' →L[ℝ] T} {K' : (Z × P') →L[ℝ] E × S}
    (hc : ∀ v, C' (e (v, 0)) = C v)
    (hk : ∀ z v s, K' (z, e (v, s)) = (K (z, v), s)) :
    FramesAug D d C' (LinearOrientation.map e.toLinearEquiv (LinearOrientation.prod pOri sOri)) K' (LinearOrientation.prod o sOri) := by
  let r := (e : (P × S) →L[ℝ] P')
  let B : S →L[ℝ] T := C' ∘L r ∘L .inr ℝ P S
  let K₀ := K' ∘L (ContinuousLinearMap.id ℝ Z).prodMap r
  -- First augment as two steps, then reassociate.
  have hass := DetOrientation.quasi_assoc D C B
  have hs' : Surjective ((D.coprod C).coprod B) := by
    intro y
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨(x, 0), by simp⟩
  have h₀ : FramesAug D d (C.coprod B) (LinearOrientation.prod pOri sOri) K₀ (LinearOrientation.prod o sOri) := by
    unfold FramesAug
    rw [← DetOrientation.augment_assoc hf]
    exact (Frames.aug h (hf.coprod C) hs B sOri).map hs' hass
      (fun z => hk z.1.1 z.1.2 z.2)
  -- Change coordinates on parameter space.
  rw [← LinearOrientation.fmap_toLinearMap, ← DetOrientation.map_refl D d]
  refine h₀.map_of_bijective hf (hass.surjective_iff.mp hs') (.refl _) r e.bijective ?_ (fun _ _ => rfl)
  rintro ⟨p, s⟩
  change C' (e (p, s)) = C p + C' (e (0, s))
  rw [← hc, ← map_add, ← map_add]
  simp

variable [CompleteSpace Z] [CompleteSpace T]

theorem FramesAug.eventually (h : FramesAug D d C pOri K o)
    (hs : Surjective (D.coprod C))
    {ι : Type} {l : Filter ι}
    {Ds : ι → Z →L[ℝ] T} {ds : ∀ i, DetOrientation (Ds i)}
    {Cs : ι → P →L[ℝ] T} {Ks : ι → (Z × P) →L[ℝ] E}
    (hd : DeterminantLimit l Ds ds D d)
    (hc : Tendsto Cs l (𝓝 C)) (hk : Tendsto Ks l (𝓝 K)) :
    ∀ᶠ i in l, FramesAug (Ds i) (ds i) (Cs i) pOri (Ks i) o := by
  let := FiniteDimensional.complete ℝ P
  unfold FramesAug at h
  filter_upwards [((hd.aug hc pOri).kernel hs).eventually_readout
    (rs := fun i => DetOrientation.row _ (Ks i)) h.bij
    (fun _ _ hx => tendsto_applyL hk hx)] with i hi
  exact ⟨hi.1, hi.2.trans h.pos⟩

end Frame

/-!
## Presentation: Slice presentation and existence of positive charts

Definition of the observation criterion at a representative.
Sliced zeros present the moduli space in the sense of `Sliced`.
Positive observations exist by projecting to the kernel in the slice.
-/

open Filter Topology Function Set
open Yamabe.Fredholm Yamabe.Gauge Yamabe.Manifolds Yamabe.Cohomology.AlexanderSpanier
open scoped ContDiff

variable {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {M : Type} [TopologicalSpace M]

variable {a : AffineAction G X} {b : SmoothRepresentation G Y} {f : P → X → Y}
  {h : M → P × a.OrbitSpace} {o : ∀ p, OrientationField a (f p)} {i d : ℤ}

variable {p : P} {x : X} {m : M}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {pOri : LinearOrientation P} {oE : LinearOrientation E} {k : P × a.OrbitSpace → E}

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

section Presentation

def verticalMatrix (L : OperatorPair H X Y) := L.augment L.leftInverse

def verticalDet (L : OperatorPair H X Y) : L.Orientation →ₛ DetOrientation (verticalMatrix L) :=
    L.viaRow L.leftInverse

def orbit (a : AffineAction G X) (z : X × P) : P × a.OrbitSpace := (z.2, a.orbitProjection z.1)

variable (G) in
/-- Parameter column for the augmented linearization. -/
def col (f : P → X → Y) (p : P) (x : X) : P →L[ℝ] Y × Lie G :=
  (fderiv ℝ (fun p' => f p' x) p).prod 0

/-- Gauge-sliced total linearization: append parameter columns to gauge-augmented
vertical linearization. The gauge row is chosen continuously at free zeros. -/
def matrix (a : AffineAction G X) (f : P → X → Y) (p : P) (x : X) : (X × P) →L[ℝ] Y × Lie G :=
  let L := linearization a (f p) x
  (verticalMatrix L).coprod (col G f p x)

def det (o : ∀ p, OrientationField a (f p)) (pOri : LinearOrientation P) (p : P) (x : X) :
    DetOrientation (matrix a f p x) :=
  let L := linearization a (f p) x
  DetOrientation.augment (verticalMatrix L) (col G f p x) (verticalDet L (o p x)) pOri

/-- Criterion on a gauge-invariant observable `k` at representative `p, x`:
it is C¹ there, with derivative a positive readout on the kernel of the matrix.
Defined independently of the topology/model for the set of solutions. -/
structure OrientsChart (o : ∀ p, OrientationField a (f p)) (pOri : LinearOrientation P) (p : P)
    (x : X)
    (k : P × a.OrbitSpace → E) (oE : LinearOrientation E) : Prop where
  sm : ContDiffAt ℝ 1 (k ∘ orbit a) (x, p)
  frame : Frames (matrix a f p x) (det o pOri p x)
    (fderiv ℝ (k ∘ orbit a) (x, p)) oE

omit [LieGroup G] [CompleteSpace X] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
theorem orbit_open : IsOpenMap (orbit (P := P) a) :=
  (IsOpenMap.id.prodMap a.isOpenMap_q).comp (Homeomorph.prodComm X P).isOpenMap

omit [CompleteSpace X] [CompleteSpace Y] [FiniteDimensional ℝ P] in
theorem param_deriv (hd : DifferentiableAt ℝ (uncurry f) (p, x)) :
    HasFDerivAt (fun q => f q x)
      (fderiv ℝ (uncurry f) (p, x) ∘L ContinuousLinearMap.inl ℝ P X) p := by
  have hp : HasFDerivAt (fun q => (q, x)) (ContinuousLinearMap.inl ℝ P X) p :=
    (hasFDerivAt_id p).prodMk (hasFDerivAt_const _ _)
  exact hd.hasFDerivAt.comp p hp

omit [CompleteSpace X] [CompleteSpace Y] [FiniteDimensional ℝ P] in
theorem matrix_apply (hd : DifferentiableAt ℝ (uncurry f) (p, x)) (v : X) (w : P) :
    matrix a f p x (v, w) =
      (fderiv ℝ (uncurry f) (p, x) (w, v), (linearization a (f p) x).leftInverse v) := by
  have hv : HasFDerivAt (fun y => (p, y)) (ContinuousLinearMap.inr ℝ P X) x :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id x)
  have hdv : HasFDerivAt (f p)
      (fderiv ℝ (uncurry f) (p, x) ∘L ContinuousLinearMap.inr ℝ P X) x :=
    hd.hasFDerivAt.comp x hv
  refine Prod.ext ?_ (add_zero _)
  change fderiv ℝ (f p) x v + fderiv ℝ (fun q => f q x) p w = _
  rw [hdv.fderiv, (param_deriv hd).fderiv]
  simp [← map_add]

/-- A representative over the moduli space. -/
def Over (_r : RegularFamily a b f i h) (p : P) (x : X) : Prop := (p, a.orbitProjection x) ∈ range h

variable {r : RegularFamily a b f i h}

namespace Over

variable (w : Over r p x)
include w

omit [CompleteSpace X] [CompleteSpace Y] [FiniteDimensional ℝ P] in
theorem reg : RegularParameterAt a f i h p x := r.reg p x w

omit [CompleteSpace X] [CompleteSpace Y] [FiniteDimensional ℝ P] in
theorem diff : DifferentiableAt ℝ (uncurry f) (p, x) :=
  w.reg.sm.differentiableAt (by simp)

omit [FiniteDimensional ℝ P] [CompleteSpace X] [CompleteSpace Y] in
theorem free : (linearization a (f p) x).Free :=
  (r.equiv p).free r.aGood w.reg.fredholm w.reg.zero w.reg.free

omit [FiniteDimensional ℝ P] [CompleteSpace X] [CompleteSpace Y] in
theorem left : (linearization a (f p) x).IsLeftInverse (linearization a (f p) x).leftInverse :=
    w.free.lift

omit [FiniteDimensional ℝ P] in
theorem aug_fredholm : (verticalMatrix (linearization a (f p) x)).IsFredholm :=
  w.reg.fredholm.augmentation_fredholm w.left.adm

omit [FiniteDimensional ℝ P] in
theorem aug_index : (verticalMatrix (linearization a (f p) x)).index = i :=
  (w.reg.fredholm.index_augment w.left.adm).trans w.reg.index

theorem fred : (matrix a f p x).IsFredholm :=
  w.aug_fredholm.coprod _

omit [FiniteDimensional ℝ P] [CompleteSpace X] [CompleteSpace Y] in
theorem surj : Surjective (matrix a f p x) := by
  rintro ⟨y, u⟩
  obtain ⟨⟨v, z⟩, rfl⟩ := w.reg.surj y
  have hL (t : Lie G) : matrix a f p x ((linearization a (f p) x).L t, 0) = (0, t) := by
    unfold matrix
    rw [ContinuousLinearMap.coprod_apply, map_zero, add_zero]
    exact Prod.ext (w.free.is_complex t) (w.left t)
  refine ⟨(z, v) + ((linearization a (f p) x).L (u - (linearization a (f p) x).leftInverse z), 0), ?_⟩
  rw [map_add, hL, matrix_apply w.diff]
  exact Prod.ext (add_zero _) (add_sub_cancel _ _)

theorem ker_dim :
    (Module.finrank ℝ (matrix a f p x).ker : ℤ) = i + Module.finrank ℝ P := by
  rw [← ContinuousLinearMap.index_of_surjective w.surj]
  unfold matrix
  rw [w.aug_fredholm.index_coprod, w.aug_index]

omit [FiniteDimensional ℝ P] [CompleteSpace X] [CompleteSpace Y] in
theorem section_exists :
    ∃ σ : a.OrbitSpace → X, RightInverse σ a.orbitProjection ∧ σ (a.orbitProjection x) = x ∧
      ContDiffAt ℝ 1 (σ ∘ a.orbitProjection) x ∧
      (∀ᶠ y in 𝓝 x, (linearization a (f p) x).leftInverse (σ (a.orbitProjection y) - x) = 0) ∧
      ∀ v, (linearization a (f p) x).leftInverse v = 0 → fderiv ℝ (σ ∘ a.orbitProjection) x v = v := by
  obtain ⟨s⟩ := r.aGood.exists_slice (B := (linearization a (f p) x).leftInverse) w.reg.free
    (ContinuousLinearMap.ext w.left)
  choose out hout using a.surjective_q
  -- Descend the gauge projection to an observable on quotient configurations.
  let σ := s.proj ∘ out
  have he : σ ∘ a.orbitProjection =ᶠ[𝓝 x] s.proj := by
    filter_upwards [s.mem_nhds] with y hy
    obtain ⟨g, hg⟩ := a.q_eq_q.mp (hout (a.orbitProjection y)).symm
    change s.proj (out (a.orbitProjection y)) = _
    rw [← hg, s.proj_act g hy]
  refine ⟨σ, fun u => (s.q_proj _).trans (hout u), he.self_of_nhds.trans s.proj_self,
    ?_, ?_, fun v hv => ?_⟩
  · exact ((s.smoothOn_proj.smoothAt s.mem_nhds).contDiffAt.of_le (by simp)).congr_of_eventuallyEq he
  · filter_upwards [s.mem_nhds, he] with y hy he'
    rw [Function.comp_apply] at he'
    rw [he', s.proj_aligned hy]
  · rw [he.fderiv_eq, s.fderiv_proj]
    simp [hv]

omit [FiniteDimensional ℝ P] [CompleteSpace X] [CompleteSpace Y] in
theorem lifts (hm : h m = (p, a.orbitProjection x)) (t : Set (X × P))
    (ht : t ∈ 𝓝 (x, p)) :
    ∀ᶠ n in 𝓝 m, ∃ z ∈ t, (linearization a (f p) x).leftInverse (z.1 - x) = 0 ∧ h n = orbit a z := by
  obtain ⟨σ, hσ, hσx, hc, he, _⟩ := w.section_exists
  have hs : Tendsto (fun z : X × P => (σ (a.orbitProjection z.1), z.2)) (𝓝 (x, p)) (𝓝 (x, p)) := by
    have hx : Tendsto (σ ∘ a.orbitProjection) (𝓝 x) (𝓝 x) := by
      simpa only [ContinuousAt, Function.comp_apply, hσx] using hc.continuousAt
    exact (hx.comp (continuous_fst.tendsto (x, p))).prodMk_nhds (continuous_snd.tendsto (x, p))
  have hh : Tendsto h (𝓝 m) (map (orbit a) (𝓝 (x, p))) := by
    have hh' := r.embedding.continuous.tendsto m
    rw [hm] at hh'
    exact hh'.mono_right (isOpenMap_iff_nhds_le.mp orbit_open (x, p))
  have : ∀ᶠ u in map (orbit a) (𝓝 (x, p)),
      ∃ z ∈ t, (linearization a (f p) x).leftInverse (z.1 - x) = 0 ∧ u = orbit a z := by
    rw [eventually_map]
    filter_upwards [hs.eventually_mem ht,
      (continuous_fst.tendsto (x, p)).eventually he] with z hz hz'
    exact ⟨(σ (a.orbitProjection z.1), z.2), hz, hz', Prod.ext rfl (hσ _).symm⟩
  exact hh.eventually this

omit [FiniteDimensional ℝ P] [CompleteSpace X] [CompleteSpace Y] in
theorem sliced (hm : h m = (p, a.orbitProjection x)) :
    Sliced (orbit a)
      (fun z => (f z.2 z.1, (linearization a (f p) x).leftInverse (z.1 - x)))
      (matrix a f p x) h (x, p) m where
  cont := continuous_snd.prodMk (a.continuous_q.comp continuous_fst)
  isOpen := orbit_open
  embedding := r.embedding
  base := hm
  zero := by simp only [w.reg.zero, sub_self, map_zero]; rfl
  deriv := by
    have hd := w.reg.sm.hasStrictFDerivAt (by simp)
    let e := ContinuousLinearEquiv.prodComm ℝ X P
    have h1 := hd.comp (x, p) e.hasStrictFDerivAt
    have h2 := (linearization a (f p) x).leftInverse.hasStrictFDerivAt.comp (x, p)
      ((ContinuousLinearMap.fst ℝ X P).hasStrictFDerivAt.sub_const x)
    refine (h1.prodMk h2).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun z => (matrix_apply w.diff z.1 z.2).symm
  surj := w.surj
  toRange := by
    have he : Tendsto Prod.swap (𝓝 (x, p)) (𝓝 (p, x)) :=
      continuous_swap.tendsto _
    filter_upwards [he.eventually w.reg.isol] with z hz
    exact fun hz0 => hz (congrArg Prod.fst hz0)
  lift t ht := by
    filter_upwards [w.lifts hm t ht] with n hn
    obtain ⟨z, hz, hz0, hzn⟩ := hn
    have wr : Over r z.2 z.1 := ⟨n, hzn⟩
    exact ⟨z, hz, Prod.ext wr.reg.zero hz0, hzn⟩

/-- To construct a chart, use an observable valued in the matrix kernel itself,
oriented using the determinant orientation of the matrix. Take a continuous linear
projection onto this finite-dimensional subspace, composed with gauge projection
to the slice; on the kernel its derivative is the identity. -/
theorem exists_reads (o : ∀ p, OrientationField a (f p)) (pOri : LinearOrientation P) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (oE : LinearOrientation E) (k : P × a.OrbitSpace → E),
      OrientsChart o pOri p x k oE := by
  obtain ⟨σ, _, _, hc, _, hd⟩ := w.section_exists
  have := w.fred.ker_finiteDimensional
  obtain ⟨π, hπ⟩ :=
    Submodule.ClosedComplemented.of_finiteDimensional (matrix a f p x).ker
  let k (u : P × a.OrbitSpace) := π (σ u.2, u.1)
  have hid :
      DetOrientation.row (matrix a f p x) (fderiv ℝ (k ∘ orbit a) (x, p)) = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨⟨v, q⟩, hv⟩
    change matrix a f p x (v, q) = 0 at hv
    have hv' := hv
    rw [matrix_apply w.diff] at hv'
    have hj := π.hasFDerivAt.comp (x, p)
      (((hc.differentiableAt (by simp)).hasFDerivAt.comp (x, p)
        (ContinuousLinearMap.fst ℝ X P).hasFDerivAt).prodMk
        (ContinuousLinearMap.snd ℝ X P).hasFDerivAt)
    change HasFDerivAt (k ∘ orbit a) _ _ at hj
    change fderiv ℝ (k ∘ orbit a) (x, p) (v, q) = _
    rw [hj.fderiv]
    change π (fderiv ℝ (σ ∘ a.orbitProjection) x v, q) = _
    rw [hd v (congrArg Prod.snd hv')]
    exact hπ ⟨_, hv⟩
  refine ⟨_, _, _, this, DetOrientation.kernelOrientation _ (det o pOri p x), k, ?_, ?_, ?_⟩
  · exact π.contDiff.contDiffAt.comp (x, p)
      ((hc.comp (x, p) contDiff_fst.contDiffAt).prodMk contDiff_snd.contDiffAt)
  · rw [hid]; exact bijective_id
  · rw [hid, LinearOrientation.fmap_id]; rfl

end Over

theorem OrientsChart.chart (hk : OrientsChart o pOri p x k oE) (w : Over r p x)
    (hm : h m = (p, a.orbitProjection x)) : LocalChart (k ∘ h) m := by
  let := FiniteDimensional.complete ℝ E
  have := w.fred.ker_finiteDimensional
  obtain ⟨t, ht, _⟩ := hk.frame.exists_equiv
  exact (w.sliced hm).chart (hk.sm.hasStrictFDerivAt (by simp)) t ht

omit [FiniteDimensional ℝ E] in
theorem OrientsChart.dim (hk : OrientsChart o pOri p x k oE) (w : Over r p x) :
    (Module.finrank ℝ E : ℤ) = i + Module.finrank ℝ P := by
  have := w.fred.ker_finiteDimensional
  obtain ⟨t, _⟩ := hk.frame.exists_equiv
  rw [← t.toLinearEquiv.finrank_eq, w.ker_dim]

open Asymptotics in
theorem OrientsChart.compare (hk : OrientsChart o pOri p x k oE)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {oF : LinearOrientation F} {k' : P × a.OrbitSpace → F}
    (hk' : OrientsChart o pOri p x k' oF) (w : Over r p x) (hm : h m = (p, a.orbitProjection x)) :
    ∃ e : E ≃L[ℝ] F, LinearOrientation.map e.toLinearEquiv oE = oF ∧
      (fun n => k' (h n) - k' (h m) - e (k (h n) - k (h m))) =o[𝓝 m]
        fun n => k (h n) - k (h m) := by
  let := FiniteDimensional.complete ℝ E
  have := w.fred.ker_finiteDimensional
  obtain ⟨t, ht, hto⟩ := hk.frame.exists_equiv
  obtain ⟨t', ht', hto'⟩ := hk'.frame.exists_equiv
  refine ⟨t.symm.trans t', ?_, (w.sliced hm).compare
    (hk.sm.hasStrictFDerivAt (by simp)) t ht
    (hk'.sm.hasStrictFDerivAt (by simp)) t' ht'⟩
  change LinearOrientation.map (t.toLinearEquiv.symm.trans t'.toLinearEquiv) oE = _
  rw [← hto, LinearOrientation.map_trans_apply, LinearOrientation.map_symm_map, hto']

omit [LieGroup G] [CompleteSpace X] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [TopologicalSpace M] in
theorem exists_rep (h : M → P × a.OrbitSpace) (m : M) :
    ∃ p x, h m = (p, a.orbitProjection x) := by
  obtain ⟨x, hx⟩ := a.surjective_q (h m).2
  exact ⟨_, x, Prod.ext rfl hx.symm⟩

public theorem _root_.OAI.Yamabe.Degree.RegularFamily.locDim (r : RegularFamily a b f i h) (dim : i + Module.finrank ℝ P = d) :
    LocalDimension d M := by
  intro m
  obtain ⟨p, x, hm⟩ := exists_rep h m
  have w : Over r p x := ⟨m, hm⟩
  let o : ∀ p, OrientationField a (f p) := fun _ _ => Classical.ofNonempty
  obtain ⟨E, eg, es, ef, _, k, hk⟩ := w.exists_reads o (LinearOrientation.pos P)
  exact ⟨E, eg, es, ef, (hk.dim w).trans dim, k ∘ h, hk.chart w hm⟩

end Presentation

/-!
## Oriented charts on the solution space

The framing criterion `OrientsChart` from `Presentation` defines positive charts.
To compare two, we first show the criterion independent of representative,
then apply slice comparison. Persistence and compatibility with parameter
extension follow from the corresponding linear `FramesAug` facts.
-/

section Reduction

omit [CompleteSpace X] [CompleteSpace Y] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] in
theorem OrientsChart.frameAug (hk : OrientsChart o pOri p x k oE) :
    FramesAug (verticalMatrix (linearization a (f p) x)) (verticalDet (linearization a (f p) x) (o p x))
      (col G f p x) pOri (fderiv ℝ (k ∘ orbit a) (x, p)) oE :=
  hk.frame

-- Transport the vertical determinant. Besides the gauge coordinate change,
-- there is a change of gauge row, since the row `L.lift` need not be equivariant.
-- This adds a shear to the source change, with correction lying in gauge directions.
theorem transport_vertical {L L' : OperatorPair H X Y}
    (hL : L.Free) (hL' : L'.Free)
    {u : X ≃L[ℝ] X} {v : Y ≃L[ℝ] Y} {g : H ≃L[ℝ] H}
    (hi : L.Iso L' u v g) (o : L.Orientation) :
    ∃ t : X →L[ℝ] X,
      (verticalMatrix L).IsQuasiIso (verticalMatrix L') t (v.prodCongr g) ∧
      DetOrientation.map _ _ t (v.prodCongr g) (verticalDet L o) =
        verticalDet L' (L.isoTransport L' u v g o) ∧
      ∀ z, ∃ w, t z = u z + L'.L w := by
  -- Carry the source row along.
  let B := OperatorPair.push u g L.leftInverse
  have hB : ∀ z, B (u z) = g (L.leftInverse z) := OperatorPair.push_apply_apply u g L.leftInverse
  have hLeft := hi.left hL.lift hB
  have hmap := hi.isoTransport_viaRow hL.fredholm hL.lift.adm hB o
  -- Change it to the destination row.
  have h₁ := hi.isQuasi_augment hB
  have h₂ := hL'.isQuasi_shear hLeft hL'.lift
  refine ⟨_, h₁.trans h₂, (DetOrientation.map_comp h₁ h₂ (L.viaRow L.leftInverse o)).trans ?_, ?_⟩
  · rw [← hmap]
    exact hL'.viaRow_left hLeft hL'.lift _
  · exact fun z => ⟨_, L'.shear_apply B L'.leftInverse (u z)⟩

omit [CompleteSpace X] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] in
theorem obs_vel (hd : DifferentiableAt ℝ (k ∘ orbit a) (x, p)) (w : Lie G) :
    fderiv ℝ (k ∘ orbit a) (x, p) (a.velocity x w, 0) = 0 := by
  let s (u : Lie G) := (a.act (Lie.exp G u) x, p)
  have hs : s 0 = (x, p) := by simp [s]
  have he : (k ∘ orbit a) ∘ s = fun _ => k (p, a.orbitProjection x) := by
    funext u
    simp only [Function.comp_apply, orbit, s, a.q_act]
  have ht := hd.hasFDerivAt
  have hs' : HasFDerivAt s ((a.velocity x).prod 0) 0 :=
    (a.hasFDerivAt_velocity x).prodMk (hasFDerivAt_const _ _)
  have hc := (show HasFDerivAt (k ∘ orbit a) (fderiv ℝ (k ∘ orbit a) (x, p)) (s 0)
      by rw [hs]; exact ht).comp 0 hs'
  rw [he] at hc
  exact DFunLike.congr_fun (hc.unique (hasFDerivAt_const _ _)) w

omit [LieGroup G] [CompleteSpace X] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] in
theorem obs_act (hc : ContDiffAt ℝ 1 (k ∘ orbit a) (x, p)) (g : G) :
    ContDiffAt ℝ 1 (k ∘ orbit a) (a.act g x, p) ∧
      ∀ z q, fderiv ℝ (k ∘ orbit a) (a.act g x, p) (a.lin g z, q) =
        fderiv ℝ (k ∘ orbit a) (x, p) (z, q) := by
  let s (g : G) (z : X × P) := (a.act g z.1, z.2)
  have he (g : G) : (k ∘ orbit a) ∘ s g = k ∘ orbit a := by
    funext z
    simp only [Function.comp_apply, orbit, s, a.q_act]
  have hc' : ContDiffAt ℝ 1 (k ∘ orbit a) (a.act g x, p) := by
    rw [← he g⁻¹]
    apply ContDiffAt.comp
    · simpa only [s, a.inv_act_act]
    · exact ((((a.lin g⁻¹).contDiff.comp contDiff_fst).add
        (contDiff_const (c := a.shift g⁻¹))).prodMk contDiff_snd).contDiffAt
  refine ⟨hc', fun z q => ?_⟩
  have hs₁ := (a.hasFDerivAt_act g ((ContinuousLinearMap.fst ℝ X P) (x, p))).comp
    (x, p) (ContinuousLinearMap.fst ℝ X P).hasFDerivAt
  have hs : HasFDerivAt (s g)
      (((a.lin g : X →L[ℝ] X) ∘L .fst ℝ X P).prod (.snd ℝ X P)) (x, p) :=
    hs₁.prodMk (ContinuousLinearMap.snd ℝ X P).hasFDerivAt
  have hj := (hc'.differentiableAt (by simp)).hasFDerivAt.comp (x, p) hs
  rw [he] at hj
  exact DFunLike.congr_fun hj.fderiv.symm (z, q)

variable {r : OrientedFamily a b f i h o}

omit [FiniteDimensional ℝ E] in
theorem OrientsChart.act (hk : OrientsChart o pOri p x k oE)
    (w : Over r.toRegularFamily p x) (g : G) :
    OrientsChart o pOri p (a.act g x) k oE := by
  obtain ⟨hc, hk'⟩ := obs_act hk.sm g
  have w' : Over r.toRegularFamily p (a.act g x) := by
    unfold Over
    rw [a.q_act]
    exact w
  obtain ⟨t, ht, ho, ht'⟩ :=
    transport_vertical w.free w'.free ((r.equiv p).iso g x) (o p x)
  have hresp := r.respects p x w g
  unfold InvariantOrientation at hresp
  rw [hresp] at ho
  refine ⟨hc, ?_⟩
  change FramesAug (verticalMatrix (linearization a (f p) (a.act g x)))
    (verticalDet _ (o p (a.act g x))) (col G f p _) pOri _ _
  rw [← ho]
  apply hk.frameAug.map w.aug_fredholm w.surj ht
  · intro q
    have hd : DifferentiableAt ℝ (fun p => f p x) p := (param_deriv w.diff).differentiableAt
    have he : (fun p => f p (a.act g x)) = b.lin g ∘ (fun p => f p x) :=
      funext fun q => r.equiv q g x
    refine Prod.ext ?_ (map_zero (Lie.Ad G g)).symm
    change fderiv ℝ (fun p => f p (a.act g x)) p q = _
    rw [he, ((b.lin g).hasFDerivAt.comp p hd.hasFDerivAt).fderiv]
    rfl
  · intro z q
    obtain ⟨u, hu⟩ := ht' z
    have : (t z, q) = (a.lin g z, q) + (a.velocity (a.act g x) u, 0) :=
      Prod.ext hu (add_zero q).symm
    rw [this, map_add, obs_vel (hc.differentiableAt (by simp)), add_zero, hk']

omit [FiniteDimensional ℝ E] in
theorem OrientsChart.eventually (hk : OrientsChart o pOri p x k oE)
    (w : Over r.toRegularFamily p x) :
    ∀ᶠ z in 𝓝 (p, x), OrientsChart o pOri z.1 z.2 k oE := by
  have hd := PairOrientationLimit.via_lift (r.plim p x w) w.free
  have hc : ContinuousAt (fun z : P × X => col G f z.1 z.2) (p, x) := by
    have hfd : ContDiffAt ℝ ∞ (uncurry (fun z : P × X => fun q => f q z.2)) ((p, x), p) :=
      w.reg.sm.comp ((p, x), p) (contDiffAt_snd.prodMk contDiffAt_fst.snd)
    have hfd' := (hfd.fderiv (m := 0) (g := Prod.fst) contDiffAt_fst (by simp)).continuousAt
    exact (show ContinuousAt (fun _ => ContinuousLinearMap.inl ℝ Y (Lie G)) (p, x)
      from continuousAt_const).clm_comp hfd'
  have hs : Tendsto Prod.swap (𝓝 (p, x)) (𝓝 (x, p)) :=
    continuous_swap.tendsto (p, x)
  have hf := hk.frameAug.eventually w.surj hd hc
    ((hk.sm.continuousAt_fderiv (by simp)).tendsto.comp hs)
  filter_upwards [hs.eventually (hk.sm.eventually (by simp)), hf] with z hz hf
  exact ⟨hz, hf⟩

variable {S P' : Type}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P']

def extendObs (e : (P × S) ≃L[ℝ] P') (k : P × a.OrbitSpace → E)
    (z : P' × a.OrbitSpace) : E × S :=
  (k ((e.symm z.1).1, z.2), (e.symm z.1).2)

-- Convert the parametrized framing assertion across equality of vertical operators.
omit [CompleteSpace X] [CompleteSpace Y] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
    [CompleteSpace H] in
theorem framesAug_heq {L L' : OperatorPair H X Y} (hL : L' = L)
    {oL : L.Orientation} {oL' : L'.Orientation} (ho : HEq oL' oL)
    {C : P →L[ℝ] Y × H} {K : (X × P) →L[ℝ] E}
    (hf : FramesAug (verticalMatrix L) (verticalDet _ oL) C pOri K oE) :
    FramesAug (verticalMatrix L') (verticalDet _ oL') C pOri K oE := by
  cases hL
  cases ho
  exact hf

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P'] in
/-- Extend the observable under parameter enlargement by appending projection to
the new parameters. The vertical linearization and orientation are unchanged;
`FramesAug.extend` applies by simple derivative calculations. -/
theorem OrientsChart.extend (hk : OrientsChart o pOri p x k oE)
    (w : Over r.toRegularFamily p x)
    (e : (P × S) ≃L[ℝ] P') (sOri : LinearOrientation S)
    {f' : P' → X → Y} {o' : ∀ p', OrientationField a (f' p')}
    (hf : ∀ p, f' (e (p, 0)) = f p)
    (ho : HEq (o' (e (p, 0)) x) (o p x))
    (hd : DifferentiableAt ℝ (uncurry f') (e (p, 0), x)) :
    OrientsChart o' (LinearOrientation.map e.toLinearEquiv (LinearOrientation.prod pOri sOri))
      (e (p, 0)) x (extendObs e k) (LinearOrientation.prod oE sOri) := by
  let pe := e (p, 0)
  let pp : (X × P') →L[ℝ] P × S :=
    (e.symm : P' →L[ℝ] P × S) ∘L .snd ℝ X P'
  let g : (X × P') →L[ℝ] X × P :=
    (ContinuousLinearMap.fst ℝ X P').prod (ContinuousLinearMap.fst ℝ P S ∘L pp)
  let t : (X × P') →L[ℝ] S := ContinuousLinearMap.snd ℝ P S ∘L pp
  have hg (z : X) (v : P) (s : S) : g (z, e (v, s)) = (z, v) :=
    Prod.ext rfl (congrArg Prod.fst (e.symm_apply_apply _))
  have hc : ContDiffAt ℝ 1 (k ∘ orbit a) (g (x, pe)) := (hg x p 0).symm ▸ hk.sm
  refine ⟨(hc.comp _ g.contDiff.contDiffAt).prodMk t.contDiff.contDiffAt, ?_⟩
  change FramesAug (verticalMatrix (linearization a (f' pe) x)) (verticalDet _ (o' pe x))
    (col G f' pe x) _ _ _
  apply framesAug_heq (L := linearization a (f p) x) _ ho
  · apply hk.frameAug.extend w.aug_fredholm w.surj
    · let j : P →L[ℝ] P' := (e : (P × S) →L[ℝ] P') ∘L .inl ℝ P S
      have hj : (fun q => f' q x) ∘ j = (fun q => f q x) :=
        funext fun q => congrFun (hf q) x
      have hd' : DifferentiableAt ℝ (fun q => f' q x) (j p) :=
        (param_deriv hd).differentiableAt
      have hdj := hd'.hasFDerivAt.comp p j.hasFDerivAt
      rw [hj] at hdj
      exact fun v => Prod.ext (DFunLike.congr_fun hdj.fderiv.symm v) rfl
    · have hx := ((hc.differentiableAt (by simp)).hasFDerivAt.comp (x, pe)
          g.hasFDerivAt).prodMk t.hasFDerivAt
      change HasFDerivAt (extendObs e k ∘ orbit a) _ _ at hx
      rw [hx.fderiv]
      intro z v s
      have ht := congrArg Prod.snd (e.symm_apply_apply (v, s))
      refine Prod.ext ?_ ht
      change fderiv ℝ _ (g (x, e (p, 0))) (g (z, e (v, s))) = _
      rw [hg, hg]
  · exact congrArg (fun f => linearization a f x) (hf p)

end Reduction

def Positive (o : ∀ p, OrientationField a (f p)) (pOri : LinearOrientation P)
    (h : M → P × a.OrbitSpace)
    (oE : LinearOrientation E) (e : M → E) (m : M) :=
  ∃ p x k, h m = (p, a.orbitProjection x) ∧ e = k ∘ h ∧ OrientsChart o pOri p x k oE

omit [FiniteDimensional ℝ E] in
theorem Positive.at_rep (r : OrientedFamily a b f i h o)
    {e : M → E} (he : Positive o pOri h oE e m) (hm : h m = (p, a.orbitProjection x)) :
    ∃ k, e = k ∘ h ∧ OrientsChart o pOri p x k oE := by
  obtain ⟨q, y, k, hy, rfl, hk⟩ := he
  obtain ⟨rfl, hx⟩ := Prod.mk.inj (hy.symm.trans hm)
  obtain ⟨g, rfl⟩ := a.q_eq_q.mp hx
  exact ⟨k, rfl, hk.act (r := r) ⟨m, hy⟩ g⟩

omit [FiniteDimensional ℝ E] in
theorem Positive.eventually (r : OrientedFamily a b f i h o)
    {e : M → E} (he : Positive o pOri h oE e m) :
    ∀ᶠ n in 𝓝 m, Positive o pOri h oE e n := by
  obtain ⟨p, x, k, hm, rfl, hk⟩ := he
  obtain ⟨s, hs, hr⟩ := eventually_iff_exists_mem.mp (hk.eventually (r := r) ⟨m, hm⟩)
  have him : Prod.map id a.orbitProjection '' s ∈ 𝓝 (h m) := by
    rw [hm]
    exact (IsOpenMap.id.prodMap a.isOpenMap_q).image_mem_nhds hs
  filter_upwards [(r.embedding.continuous.tendsto m).eventually_mem him] with n hn
  obtain ⟨⟨q, y⟩, hz, hz'⟩ := hn
  exact ⟨q, y, k, hz'.symm, rfl, hr (q, y) hz⟩

/-- The oriented atlas of the regular moduli space. -/
public def _root_.OAI.Yamabe.Degree.OrientedFamily.atlas (r : OrientedFamily a b f i h o) (pOri : LinearOrientation P)
    (dim : i + Module.finrank ℝ P = d) : TraceAtlas d M where
  positive := Positive o pOri h
  chart := by
    rintro E _ _ _ _ _ m ⟨p, x, k, hm, rfl, hk⟩
    exact hk.chart (r := r.toRegularFamily) ⟨m, hm⟩ hm
  dim := by
    rintro E _ _ _ _ _ m ⟨p, x, k, hm, rfl, hk⟩
    exact (hk.dim (r := r.toRegularFamily) ⟨m, hm⟩).trans dim
  persist := Positive.eventually r
  cover m := by
    obtain ⟨p, x, hm⟩ := exists_rep h m
    have w : Over r.toRegularFamily p x := ⟨m, hm⟩
    obtain ⟨E, eg, es, ef, oE, k, hk⟩ := w.exists_reads o pOri
    exact ⟨E, eg, es, ef, oE, k ∘ h, p, x, k, hm, rfl, hk⟩
  compare := by
    rintro E _ _ _ F _ _ _ _ _ _ _ m ⟨p, x, k, hm, rfl, hk⟩ he'
    obtain ⟨k', rfl, hk'⟩ := he'.at_rep r hm
    exact hk.compare hk' (r := r.toRegularFamily) ⟨m, hm⟩ hm

public theorem _root_.OAI.Yamabe.Degree.OrientedFamily.positive_proj
    (r : OrientedFamily a b f i h o) (pOri : LinearOrientation P)
    (dim : i + Module.finrank ℝ P = d)
    (hi : i = 0) {m : M} {p : P} {x : X} (hm : h m = (p, a.orbitProjection x))
    (hs : Function.Surjective (fderiv ℝ (f p) x)) :
    (OrientedFamily.atlas r pOri dim).positive ((linearization a (f p) x).crossSign (o p x) • pOri)
      (fun z => (h z).1) m := by
  have w : Over r.toRegularFamily p x := ⟨m, hm⟩
  have hb : Bijective (verticalMatrix (linearization a (f p) x)) :=
    w.free.bijective_augment w.left (w.reg.index.trans hi) hs
  refine ⟨p, x, Prod.fst, hm, rfl, ?_, ?_⟩
  · exact contDiff_snd.contDiffAt
  · have hd : fderiv ℝ (Prod.fst ∘ orbit a) (x, p) = ContinuousLinearMap.snd ℝ X P :=
      (ContinuousLinearMap.snd ℝ X P).hasFDerivAt.fderiv
    rw [hd]
    have hsg : (linearization a (f p) x).crossSign (o p x) =
        verticalDet _ (o p x) /ₛ DetOrientation.plus _ := by
      unfold OperatorPair.crossSign
      exact mul_one _
    rw [hsg]
    exact FramesAug.parameter hb (verticalDet _ (o p x)) (col G f p x) pOri

public theorem _root_.OAI.Yamabe.Degree.OrientedFamily.productCharts
    {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    {P' : Type} [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P']
    {M' : Type} [TopologicalSpace M']
    {f' : P' → X → Y} {h' : M' → P' × a.OrbitSpace} {o' : ∀ p', OrientationField a (f' p')} {d' : ℤ}
    (r : OrientedFamily a b f i h o) (r' : OrientedFamily a b f' i h' o')
    (pOri : LinearOrientation P) (pOri' : LinearOrientation P') (sOri : LinearOrientation S)
    (dim : i + Module.finrank ℝ P = d) (dim' : i + Module.finrank ℝ P' = d')
    (j : M → M') (e : (P × S) ≃L[ℝ] P')
    (hj : ∀ m, h' (j m) = (e ((h m).1, 0), (h m).2))
    (he : LinearOrientation.map e.toLinearEquiv (LinearOrientation.prod pOri sOri) = pOri')
    (hf : ∀ p, f' (e (p, 0)) = f p)
    (ho : ∀ p x, HEq (o' (e (p, 0)) x) (o p x)) :
    (OrientedFamily.atlas r pOri dim).ProductCharts (OrientedFamily.atlas r' pOri' dim') j
      (fun n => (e.symm (h' n).1).2) sOri := by
  subst pOri'
  intro m
  obtain ⟨p, x, hm⟩ := exists_rep h m
  have w : Over r.toRegularFamily p x := ⟨m, hm⟩
  have hm' : h' (j m) = (e (p, 0), a.orbitProjection x) := by rw [hj, hm]
  have w' : Over r'.toRegularFamily (e (p, 0)) x := ⟨j m, hm'⟩
  obtain ⟨E, eg, es, ef, oE, k, hk⟩ := w.exists_reads o pOri
  refine ⟨E, eg, es, ef, oE, k ∘ h, extendObs e k ∘ h',
    ⟨p, x, k, hm, rfl, hk⟩, ?_, ?_, ?_⟩
  · exact ⟨_, x, extendObs e k, hm', rfl,
      hk.extend (r := r) w e sOri hf (ho p x) w'.diff⟩
  · refine Eventually.of_forall fun n => ?_
    simp only [Function.comp_apply, hj, extendObs, e.symm_apply_apply]
  · exact Eventually.of_forall fun _ => rfl

end Yamabe.Degree.SliceCharts

end

end OAI
