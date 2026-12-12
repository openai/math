module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.ResidualWords
public import OAI.NumberTheory.Transcendence.MumfordTate.J.CoverSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.J.OrbitSpec
public import OAI.NumberTheory.Transcendence.Groups.Lie.Theory
import OAI.NumberTheory.Transcendence.MumfordTate.J.CoverGenerate
import OAI.NumberTheory.Transcendence.Groups.Affine.Fiber
import OAI.NumberTheory.Transcendence.Groups.Group.Basic
import OAI.NumberTheory.Transcendence.Groups.Group.Coordinates

/-!
# Transfer self-incidence to Cartesian coordinates

For later application of weak Lang-Weil. We isolate the transfer from
the generation argument that justifies using the incidence theorem.
Everything here is over the complex numbers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Residual
open Groups Matrix Set

/-! ### Open affine coordinates -/

section
variable {n : Type} [Fintype n] {a b N : ℕ} (T : GL (Fin b) ℂ)

local notation "Vars" => Var n a b N
local notation "Tor" => Fin N → Domain n a b ℂ

theorem encoded_regular : Regular (encoded T : (Tor) → Vars → ℂ) := by
  apply regular_pi
  rintro ⟨r,s,k⟩
  unfold encoded
  fun_prop

def parseProd (T : GL (Fin b) ℂ) (x : Vars → ℂ) :=
  ∏ r, ∏ s, ∏ k, parse T x r s k

theorem parse_regular (r s k) : Regular (fun x : Vars → ℂ => parse T x r s k) := by
  unfold parse
  fun_prop

theorem parseProd_regular : Regular (parseProd T : (Vars → ℂ) → ℂ) := by
  unfold parseProd parse
  fun_prop

theorem parseProd_ne_zero (x : Vars → ℂ) :
    parseProd T x ≠ 0 ↔ ∀ r s k, parse T x r s k ≠ 0 := by
  simp [parseProd, Finset.prod_ne_zero_iff]

theorem decode_val (x : Vars → ℂ) (hx : parseProd T x ≠ 0) (r s k) :
    (decoded T x r s k).val = parse T x r s k := by
  rw [decoded, unitize, dite_eq_right ((parseProd_ne_zero T x).mp hx r s k)]; rfl

theorem encode_decode (x : Vars → ℂ) (hx : parseProd T x ≠ 0) :
    encoded T (decoded T x) = x := by
  ext ⟨r,s,k⟩
  simp [encoded, decode_val T x hx, parse, mulVec_mulVec]

theorem parseProd_encoded (x : Tor) : parseProd T (encoded T x) ≠ 0 := by
  rw [parseProd_ne_zero]
  intro r s k
  simp [parse, encoded, mulVec_mulVec]

/-- The coordinates map the torus openly into affine space. -/
theorem encoded_zOpen {U : Set (Tor)} (hU : ZOpen U) : ZOpen (encoded T '' U) := by
  let d : (Vars → ℂ) → ℂ := parseProd T
  let R := rabinowitsch d
  let pr (x : R) := x.val.1
  let f := decoded T ∘ pr
  have hd : Regular d := parseProd_regular T
  have hp : PrincipalChart pr d := hd.principalChart
  have hf : Regular f := by
    have : Affine R := hd.zClosed_rabinowitsch.affine
    refine regular_pi fun r => regular_pi fun s => regular_pi fun k =>
      regular_units_complex_iff_val.mpr ?_
    exact ((parse_regular T r s k).comp hp.regular).congr
      fun x => (decode_val T _ (hp.ne_zero x) r s k).symm
  have he : encoded T '' U = pr '' (f ⁻¹' U) := by
    apply Subset.antisymm
    · rintro _ ⟨t,ht,rfl⟩
      have hne := parseProd_encoded T t
      exact ⟨⟨(encoded T t,_), mul_inv_cancel₀ hne⟩, show decoded T (encoded T t) ∈ U by
        rwa [decoded_encoded], rfl⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨f x,hx,encode_decode T _ (hp.ne_zero x)⟩
  rw [he]
  let := zariski R
  let := zariski (Vars → ℂ)
  exact hp.isOpenEmbedding.isOpenMap _ (hU.preimage hf).isOpen
end

/-! ### Transfer -/

def IrredDim {X : Type} [Preaffine X] (e : ℕ) (Y : Set X) : Prop :=
  ZIrreducible Y ∧ zdim Y = e

variable {X : Type} [Preaffine X]

theorem IrredDim.inter {e} {U V : Set X} (h : IrredDim e U)
    (ho : ZOpen V) (hne : (U ∩ V).Nonempty) : IrredDim e (U ∩ V) := by
  refine ⟨h.1.inter ho hne, ?_⟩
  rw [← zdim_zClosure, h.1.zClosure_inter ho hne, zdim_zClosure]
  exact h.2

theorem IrredDim.image [Affine X] {e} {U : Set X} (h : IrredDim e U)
    {Y : Type} [Preaffine Y] [Affine Y] {f : X → Y}
    (hf : Regular f) (hi : Function.Injective f) :
    IrredDim e (f '' U) :=
  ⟨h.1.image hf, (hf.zdim_image_of_injective hi).trans h.2⟩

variable {ι : Type}

theorem exists_principal {U : Set (ι → ℂ)} (ho : ZOpen U) (hne : U.Nonempty) :
    ∃ P : MvPolynomial ι ℂ, (principal P).Nonempty ∧ principal P ⊆ U := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨f,hfx,h⟩ := ho.exists_coord hx
  obtain ⟨P,hP⟩ := zInducing_id.regular_iff_polynomial.mp (regular_coord f)
  refine ⟨P,?_⟩
  unfold principal
  simp_rw [show ∀ y, P.eval y = _ from hP]
  exact ⟨⟨x,hfx⟩,h⟩

theorem planes_regular : Regular (planes (ι := ι) (K := ℂ)) := by
  apply regular_pi
  rintro (⟨_|_,i⟩)
  · exact regular_fst.apply _
  · exact regular_snd.apply _

/-- Transfer good self-incidence over `U` into good double locus in
affine coordinates. No regularity of `f` or `g` is required. -/
theorem transfer [Affine X] [Finite ι] {U : Set X} {Y : Type}
    (f : X → Y) (g : (ι → ℂ) → Y)
    {enc : X → (ι → ℂ)} (hr : Regular enc) (hi : Function.Injective enc)
    (hg : ∀ x, g (enc x) = f x)
    (hne : U.Nonempty) (ho : ZOpen (enc '' U))
    {e} (h : IrredDim e (selfIncidence f U)) :
    ∃ P, (principal P).Nonempty ∧ IrredDim e (double (principal P) g) := by
  obtain ⟨P,hne,hsub⟩ := exists_principal ho (hne.image _)
  refine ⟨P,hne,?_⟩
  let V := enc ⁻¹' principal P
  have hv : ZOpen V := (regular_id.mv_eval P).zOpen_ne_zero.preimage hr
  have hn : (selfIncidence f U ∩ V ×ˢ V).Nonempty := by
    obtain ⟨y,hy⟩ := hne
    obtain ⟨x,hx,rfl⟩ := hsub hy
    exact ⟨(x,x),⟨hx,hx,rfl⟩,hy,hy⟩
  let enc2 := planes ∘ Prod.map enc enc
  have hr2 : Regular enc2 :=
    planes_regular.comp ((hr.comp regular_fst).prodMk (hr.comp regular_snd))
  have hi2 : Function.Injective enc2 := planes.injective.comp (hi.prodMap hi)
  have he : double (principal P) g = enc2 '' (selfIncidence f U ∩ V ×ˢ V) := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨⟨x',y'⟩,rfl⟩ := planes.surjective z
      change x' ∈ principal P ∧ y' ∈ principal P ∧ g x' = g y' at hz
      obtain ⟨x,hx,rfl⟩ := hsub hz.1
      obtain ⟨y,hy,rfl⟩ := hsub hz.2.1
      rw [hg, hg] at hz
      exact ⟨(x,y),⟨⟨hx,hy,hz.2.2⟩,hz.1,hz.2.1⟩,rfl⟩
    · rintro _ ⟨⟨x,y⟩,⟨he',hx,hy⟩,rfl⟩
      refine ⟨hx,hy,show g (enc x) = g (enc y) from ?_⟩
      rw [hg, hg]
      exact he'.2.2
  rw [he]
  exact (h.inter (hv.prod hv) hn).image hr2 hi2

/-! ### Application to words -/

theorem seqProd_regular {Y : Type} [Preaffine Y] [Monoid Y] [RegularMul Y]
    {d} {f : X → Fin d → Y} (hf : ∀ i, Regular fun x => f x i) :
    Regular (fun x => seqProd (f x)) := by
  induction d with
  | zero => simpa [seqProd] using (regular_const : Regular (fun _ : X => (1:Y)))
  | succ d ih =>
    simp only [seqProd,List.ofFn_succ,List.prod_cons]
    exact (hf 0).mul (ih (f := fun x i => f x i.succ) (fun i => hf i.succ))

variable {n : Type} [DecidableEq n] [Fintype n] {G : Model n} {c : Cover G} {a b : ℕ}

theorem entries_irred (h : G.Good) :
    IrredDim (zdim (G.pts ℂ)) (glEntries '' G.pts ℂ) := by
  have hi : ZIrreducible (G.pts ℂ) := by
    rw [← h.isGroup.coe, zIrreducible_subgroup_iff, h.isGroup.coe]
    exact h.connected
  exact IrredDim.image ⟨hi,rfl⟩ regular_glEntries zInducing_glEntries.injective

namespace Family
variable (f : Family c a b ℂ)

omit [DecidableEq n] in
theorem word_regular : Regular f.word := by
  refine seqProd_regular (fun i => seqProd_regular (fun j =>
    (regular_const.mul (seqProd_regular (fun k => ?_))).mul regular_const))
  exact (f.rows i k).regular.comp ((regular_apply (i,j)).apply k)

omit [DecidableEq n] in
theorem axis_regular (i : Fin a) (j : Samples n) (k : Fin b) :
    Regular (axis (K := ℂ) i j k) := by
  unfold axis
  fun_prop

def HasIncidence : Prop :=
  ∀ T : GL (Fin b) ℂ, ∃ (N d e : ℕ) (P : MvPolynomial (Var n a b N) ℂ),
    e + d = 2 * Fintype.card (Var n a b N) ∧ (principal P).Nonempty ∧
    IrredDim e (double (principal P) (script f T N)) ∧
    IrredDim d (glEntries '' c.H.pts ℂ)

theorem incidence_of_generates [MaximalCoverTheory]
    {μ : Cochar n qbar} (hc : c.IsMaximal μ)
    (hg : zSubgroupClosure (range f.word) = c.H.group ℂ)
    (hlift : ∀ σ, ∃ g ∈ G.pts ℂ, ∃ p, Regular p ∧ p 1 = 1 ∧
        ∀ t, c.q (f.word (p t)) = g * μ.gal σ t * g⁻¹) :
    f.HasIncidence := by
  obtain ⟨N,-,U,ho,hne,-,hi,hdim⟩ :=
    MaximalCoverTheory.incidence hc f.word f.word_regular f.word_one hg hlift
  intro T
  obtain ⟨P,hne,hirr⟩ := transfer (f.wordN N) (script f T N) (encoded_regular T)
    (Function.LeftInverse.injective (decoded_encoded T))
    (fun x => by rw [script, decoded_encoded]) hne (encoded_zOpen T ho) ⟨hi,rfl⟩
  refine ⟨N, _, _, P, hdim.trans ?_, hne, hirr, entries_irred hc.upstairs⟩
  simp [Var, mul_assoc]

end Family

/-! ### Generation from samples -/

attribute [local instance 100] LieRing.ofAssociativeRing

theorem SamplesAd.interpolate [TangentTheory] {s : Samples n → GL (Fin c.m) ℂ}
    (hs : SamplesAd c s)
    {W : Subgroup (GL n ℂ)} (hw : ZClosed (W : Set (GL n ℂ)))
    (m : ℂˣ →* GL n ℂ) (hr : Regular m)
    (h : ∀ j t, c.q (s j) * m t * (c.q (s j))⁻¹ ∈ W)
    {g} (hg : g ∈ G.pts ℂ) (t) :
    g * m t * g⁻¹ ∈ W := by
  let f (x : GL n ℂ) := (MulAut.conj x).toMonoidHom.comp m
  have hf (x) : Regular (f x) := (regular_const.mul hr).mul regular_const
  have hd (x) : cocharDeriv (f x) = ad x (cocharDeriv m) := cocharDeriv_conj hr x
  refine LieTheory.cochar_mem hw (f g) (hf _) ?_ t
  obtain ⟨a,ha⟩ := hs.2 g hg
  rw [hd, ← ha]
  change _ ∈ (lieOf W).toSubmodule
  refine Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ ?_)
  rw [← hd]
  exact cocharDeriv_mem _ (hf _) (h j)

theorem q_conj (hc : c.IsHom ℂ) {x y} (hx : x ∈ c.H.pts ℂ) (hy : y ∈ c.H.pts ℂ) :
    c.q (x*y*x⁻¹) = c.q x * c.q y * (c.q x)⁻¹ := by
  rw [hc.q_mul (hc.source.mul_mem hx hy) (hc.source.inv_mem hx),
      hc.q_mul hx hy, hc.q_inv hx]

namespace Family.Valid

variable [NeZero b] {μ : Cochar n qbar} {μ' : Cochar (Fin c.m) qbar}
  {l : Fin a → Cochar (Fin c.m) qbar}
  {f : Family c a b ℂ} (hv : f.Valid (fun i => (l i).base ℂ))
  (hl : IsOrbit μ' l) (hu : c.IsLift μ μ')

include hv hl hu

theorem axis_q (hc : c.IsHom ℂ) (σ : GQ) :
    ∃ i, ∃ g ∈ G.pts ℂ, ∀ j t,
      c.q (f.word (Family.axis i j 0 t)) =
        c.q (f.samples j) * (g * μ.gal σ t * g⁻¹) * (c.q (f.samples j))⁻¹ := by
  obtain ⟨i,hi⟩ := hl.exists_index σ
  obtain ⟨x,hx,hrow⟩ := hv.matches_row i
  rw [hi] at hrow
  have hm := hu.map hc σ
  refine ⟨i,c.q x,hc.q_mem hx,fun j t => ?_⟩
  rw [f.word_axis, q_conj hc (hv.samples.1 j) (hv.mem _ _ _), hrow,
    q_conj hc hx (hm.mem t), hm.q_eq]


theorem downstairs [TangentTheory] (hc : c.IsHom ℂ) (hg : Generating G μ)
    {W : Subgroup (GL n ℂ)} (hw : ZClosed (W : Set (GL n ℂ)))
    (h : ∀ x, c.q (f.word x) ∈ W) :
    G.group ℂ ≤ W := by
  rw [hg.generate]
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ ⟨σ,x,hx,t,rfl⟩
  obtain ⟨i,g,hg',ha⟩ := hv.axis_q hl hu hc σ
  have hm : x * g⁻¹ ∈ G.pts ℂ := hc.target.mul_mem hx (hc.target.inv_mem hg')
  rw [show x * μ.gal σ t * x⁻¹ = x * g⁻¹ * μ.galConj σ g t * (x * g⁻¹)⁻¹ by
    change _ = _ * (g * _ * g⁻¹) * _
    group]
  refine hv.samples.interpolate hw _ (μ.regular_galConj _ _) ?_ hm t
  intro j t'
  exact (ha j t') ▸ h (Family.axis i j 0 t')

theorem generates [TangentTheory] (hc : c.Good) (hg : Generating G μ) :
    zSubgroupClosure (range f.word) = c.H.group ℂ := by
  let W := zSubgroupClosure (range f.word)
  have hW (x) : f.word x ∈ W := subset_zSubgroupClosure _ (mem_range_self x)
  have hle : W ≤ c.H.group ℂ :=
    zSubgroupClosure_minimal (range_subset_iff.mpr
      (fun x => c.H.pts_subset (hv.word_mem hc.iso.toIsHom x))) hc.iso.source.closed
  let J := W.subgroupOf (c.H.group ℂ)
  have hj : ZClosed (J : Set (c.H.group ℂ)) :=
    (zClosed_zSubgroupClosure _).subgroupOf _
  let q := (G.group ℂ).subtype.comp hc.iso.hom
  have hq : Regular q := hc.iso.regular_q
  have := hc.iso.source.closed.affine_subgroup
  have hd : G.group ℂ ≤ J.map q := hv.downstairs hl hu hc.iso.toIsHom hg (hj.map hq)
    (fun x => ⟨⟨_,hle (hW x)⟩, hW x, rfl⟩)
  refine le_antisymm hle (Subgroup.subgroupOf_eq_top.mp (eq_top_of_lifts hc.iso.hom
    hc.upstairs.zConnected_group.univ_subgroup hc.iso.finite_ker hj ?_))
  intro g _
  obtain ⟨x,hx,he⟩ := hd g.prop
  exact ⟨x,hx,Subtype.ext he⟩

theorem incidence [TangentTheory] [MaximalCoverTheory] (hc : c.IsMaximal μ)
    (hg : Generating G μ) : f.HasIncidence := by
  refine f.incidence_of_generates hc (hv.generates hl hu hc.toGood hg) ?_
  intro σ
  obtain ⟨i,g,hg',h⟩ := hv.axis_q hl hu hc.iso.toIsHom σ
  refine ⟨_,hc.iso.target.mul_mem (hc.iso.q_mem (hv.samples.1 0)) hg',
    _, Family.axis_regular i 0 0, Family.axis_one i 0 0, fun t => ?_⟩
  rw [h]
  group

end Family.Valid

end OAI.NumberTheory.Transcendence.MumfordTate.J.Residual
