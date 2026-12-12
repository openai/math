module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformDescent
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformLine
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Generator
import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformSplit
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformVSpec
import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformVCompactGeom
public import OAI.NumberTheory.Transcendence.Deep.PBC.ExcSpec
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Formula
import OAI.NumberTheory.Transcendence.Geo.Limit.Formal
import OAI.NumberTheory.Transcendence.Geo.Deligne.Excise

/-!
# The node step and local uniformization induction

For the curve `uv = a`, use a one-sided compactification abstractly
blowing up the `u`-line. We work over a trivialized generic point, so the
model can have bad reduction *even generically*. We exploit the fact
that the exceptional fiber contributes a term from a lower cohomological
degree, and use induction. This handles charts, so the general uniform
nilpotence assertion follows by descent (`works`).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.Setup

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ProjectiveLine
open Filter

namespace Node
open Et

variable {B X Y D : Scheme.{0}}

abbrev res (n : ℕ) (i : ℤ) (f : X ⟶ Y) := (Et.pull (ZMod n) f).H i

variable {n : ℕ} {i : ℤ}

lemma res_comm {s : X ⟶ X} {t : Y ⟶ Y} {f : X ⟶ Y}
    (e : s ≫ f = f ≫ t) (x : Et.cohom (ZMod n) Y i) :
    res n i f (res n i t x) = res n i s (res n i f x) :=
  show pullH _ f i (pullH _ t i x) = pullH _ s i (pullH _ f i x) by
    rw [pullH_pullH, pullH_pullH,e]

lemma excise [EtExcision.{0}] [NeZero n] {d : D ⟶ X} {p : Y ⟶ X}
    (h : IsProperExcision d p) {e : ProjectiveLine D ⟶ Y}
    (sq : IsPullback e (π D) p d)
    {s : X ⟶ X} {t : Y ⟶ Y} {u : D ⟶ D}
    (cp : t ≫ p = p ≫ s) (ce : map u ≫ e = e ≫ t)
    (c : Et.cohom (ZMod n) (ProjectiveLine D) 2)
    (hc : pullH _ (map u) 2 c = c)
    (split : LineSplit (π D) c)
    {k l : ℕ} (h₁ : Killed (res n (i-2) u) k) (h₂ : Killed (res n i s) l) :
    Killed (res n i t) (k+l) := by
  intro x
  let ac := EtExcision.isCart sq.flip (.inl h) (A := ZMod n) isAddTorsion_of_finite
  have w := sub_add_cancel i 2
  let mul : Et.cohom (ZMod n) D (i-2) →+ Et.cohom (ZMod n) (ProjectiveLine D) i :=
    .mk' (fun b => cupH w (pullH _ (π D) _ b) c)
      (fun a b => by simp)
  have comm (b) : mul (res n _ u b) = res n i (map u) (mul b) := by
    change cupH w (pullH _ (π D) _ (pullH _ u _ b)) c =
      pullH _ (map u) i (cupH w (pullH _ (π D) _ b) c)
    rw [pullH_cupH, hc, pullH_pullH, pullH_pullH, map_π]
  obtain ⟨⟨a,b⟩,eq⟩ := (split w).2 (res n i e x)
  change res n i (π D) a + mul b = res n i e x at eq
  have hx : res n i (π D) (tdif (res n i u) k a) =
      res n i e (tdif (res n i t) k x) := by
    rw [tdif_nat _ (res_comm (map_π _)), tdif_nat _ (res_comm ce), ← eq, map_add,
      ← tdif_nat mul comm, h₁, map_zero, add_zero]
  obtain ⟨z,-,hz⟩ := (ac.mid_exact _ _).mp hx
  change res n i p z = _ at hz
  rw [tdif_add, ← hz, ← tdif_nat _ (res_comm cp), h₂, map_zero]

lemma excise_change {d : D ⟶ X} {p : Y ⟶ X} {e : ProjectiveLine D ⟶ Y}
    (sq : IsPullback e (π D) p d)
    {t : Y ⟶ Y} {u : D ⟶ D}
    (ce : map u ≫ e = e ≫ t)
    {X' Y' D' : Scheme} {f : X' ⟶ X} {a : Y' ⟶ Y} {b : D' ⟶ D}
    {d' : D' ⟶ X'} {p' : Y' ⟶ X'}
    (h : IsPullback a p' p f) (h' : IsPullback b d' d f)
    {s' : X' ⟶ X'} {t' : Y' ⟶ Y'} {u' : D' ⟶ D'}
    (ha : t' ≫ a = a ≫ t) (hb : u' ≫ b = b ≫ u)
    (hp : t' ≫ p' = p' ≫ s') (hd : u' ≫ d' = d' ≫ s') :
    ∃ e', IsPullback e' (π D') p' d' ∧ map u' ≫ e' = e' ≫ t' := by
  obtain ⟨e',w,v⟩ := h.exists_lift (map b ≫ e) (π D' ≫ d')
    (by rw [Category.assoc, sq.w, map_π_assoc, h'.w, Category.assoc])
  refine ⟨e', .of_right ?_ v h, h.hom_ext ?_ ?_⟩
  · rw [w, ← h'.w]
    exact (isPullback_map b).paste_horiz sq
  · rw [Category.assoc, w, ← Category.assoc, ← map_comp, hb, map_comp, Category.assoc, ce,
      Category.assoc, ha, ← Category.assoc, ← w, Category.assoc]
  · rw [Category.assoc, v, map_π_assoc, hd, Category.assoc, hp, ← Category.assoc, ← v, Category.assoc]

variable {S : Setup B} {g : S.G} {r k l : ℕ}

lemma gen_comm {s : X ⟶ X} {t : Y ⟶ Y} {f : X ⟶ Y}
    (h : s ≫ f = f ≫ t) : Gen.map s ≫ Gen.map f = Gen.map f ≫ Gen.map t := by
  rw [← Gen.map_comp, h, Gen.map_comp]

lemma excise_rel {v : X ⟶ B} {d : D ⟶ X} {p : Y ⟶ X}
    [EtExcision.{0}] [EtHasLineGenerator] [EtIntegralBC.{1}]
    [EtProperBaseChange.{0}] [EtProperBaseChange.{1}] [EtLocalBC.{0}]
    (prime : S.PrimeOrders)
    (h : IsProperExcision d p) {e : ProjectiveLine D ⟶ Y}
    (sq : IsPullback e (π D) p d)
    (ce : map (S.act (d ≫ v) g) ≫ e = e ≫ S.act (p ≫ v) g)
    {x : X.GeomPt} {c : S.Probe v g x} (R : Rel c p) (D' : Rel c d)
    (cv : S.act v g ≫ v = v ≫ S.σ g)
    (sd : S.Stable (d ≫ v) g) (low : Below (d ≫ v) g r k)
    (high : S.Bound v g r l) :
    Good (S.n g) r (k + r*k + l) R.τ := by
  have := h.closed
  obtain ⟨e',sq',ce'⟩ := excise_change sq ce R.pb D'.pb R.ca D'.ca R.cb D'.cb
  have p' := (Gen.pb R.b).flip
  have d' := (Gen.pb D'.b).flip
  have cp := gen_comm R.cb
  have cd := gen_comm D'.cb
  obtain ⟨_,sq'',ce''⟩ := excise_change sq' ce' p' d'
    (Gen.map_j _) (Gen.map_j _) cp cd
  let f := Gen.j _ ≫ D'.b ≫ x.locMap ≫ v
  obtain ⟨w,split⟩ : ∃ w : Et.cohom (ZMod (S.n g)) (ProjectiveLine B) 2,
      LineSplit (π _) (pullH _ (map f) 2 w) := by
    obtain ⟨q,a,hq,ha,eq,⟨z⟩⟩ := prime g
    let : Fact q.Prime := ⟨hq⟩
    rw [eq]
    obtain ⟨w,hw⟩ := Split.split q a _ c.focus.center ha z
    exact ⟨w,hw f⟩
  refine excise ((h.baseChange D'.pb R.pb).baseChange d' p') sq'' cp ce'' _ ?_ split
    (D'.good_fin sd low _ (by omega)) (high x c.focus c.push)
  have comm : Gen.map D'.τ ≫ f = f ≫ S.σ g := by simp [f,D'.cb_assoc,c.comm_assoc,cv]
  rw [pullH_pullH, ← map_comp, comm, map_comp, ← pullH_pullH,
    Split.fixed (x.push v) c.focus.center _ ((Category.assoc ..).trans c.focus.fixed)]

lemma on_open {p : Y ⟶ B} {j : X ⟶ Y} [IsOpenImmersion j]
    (sj : S.Stable (j ≫ p) g) (cj : S.act (j ≫ p) g ≫ j = j ≫ S.act p g)
    (h : S.Bound (j ≫ p) g r k)
    {y : Y.GeomPt} (hy : S.Focus p g y) (hj : y.center ∈ Set.range j) :
    At (S.n g) r k (S.act p g) y := by
  have e : Set.range y.hom ⊆ Set.range j := by
    rintro _ ⟨w,rfl⟩; rwa [Subsingleton.elim w default]
  let z : y.Lift j := ⟨_, IsOpenImmersion.lift_fac j y.hom e⟩
  have hz : S.Focus (j ≫ p) g z.up := (focus_push ..).mp (by rwa [z.push_up])
  exact (at_iff cj z.push_up (sj.focus hz)).mp (h _ hz)

def OneMissing (p : Y ⟶ X) (j : D ⟶ Y) : Prop :=
  ∀ (K : Type) [Field K] (x : Sp K ⟶ Y), x default ∉ Set.range j →
    ∀ z : ↥(pullback p (x ≫ p) : Scheme), pullback.fst p (x ≫ p) z ∉ Set.range j →
      z = (pullback.lift (f := p) (g := x ≫ p) x (𝟙 _) (Category.id_comp _).symm) default

lemma missing [EtIntegralBC.{1}] [EtProperBaseChange.{1}] [EtLocalBC.{0}]
    {v : X ⟶ B} {p : Y ⟶ X} [IsProper p] {j : D ⟶ Y}
    (hm : OneMissing p j) (sp : S.Stable (p ≫ v) g)
    (sv : S.Stable v g) {m : ℕ} (low : Below (p ≫ v) g r k)
    (on : ∀ y, S.Focus (p ≫ v) g y → y.center ∈ Set.range j →
      At (S.n g) r m (S.act (p ≫ v) g) y)
    (good : ∀ x (c : S.Probe v g x), ∃ R : Rel c p, Good (S.n g) r l R.τ) :
    S.Bound (p ≫ v) g r (m+(r*k+l)) := by
  intro y hy
  by_cases hj : y.center ∈ Set.range j
  · exact (on y hy hj).mono (Nat.le_add_right ..)
  let x := y.push p
  have hx := push_focus p hy
  let c : S.Probe v g x := ⟨hx,sv.focus hx⟩
  obtain ⟨R,hR⟩ := good x c
  let ι : Sp y.Ω ⟶ pullback p x.hom :=
    pullback.lift y.hom (𝟙 _) (Category.id_comp _).symm
  have : IsClosedImmersion (ι ≫ pullback.snd _ _) := by
    rw [show ι ≫ _ = 𝟙 _ from pullback.lift_snd ..]
    infer_instance
  have := IsClosedImmersion.of_comp ι (pullback.snd _ _)
  let q : (Sp y.Ω).GeomPt := ⟨y.idx,𝟙 _⟩
  have eq : (q.push ι).push (pullback.fst _ _) = y :=
    congrArg (OverPoint.mk y.idx) (by simp [q,OverPoint.push]; exact pullback.lift_fst ..)
  rw [← eq]
  refine (R.at_fst sp _).mp ((R.fiber sp).exceptional ι q (isStrictCenter_field _)
    (fun i e => R.bound_d sp (low i e)) hR fun z hz => ?_)
  refine (R.at_fst sp z).mpr (on _ (Rel.focus_fst (c := c) z) ?_)
  by_contra h
  exact hz ⟨default,(hm y.Ω y.hom hj z.center h).symm⟩

lemma comm_exceptional {v : X ⟶ B} {d : D ⟶ X} {p : Y ⟶ X}
    [IsFP (d ≫ v)] [IsFP (p ≫ v)]
    {e : ProjectiveLine D ⟶ Y}
    (sq : IsPullback e (π D) p d) :
    ∀ᶠ g in S.lim, map (S.act (d ≫ v) g) ≫ e = e ≫ S.act (p ≫ v) g := by
  let w := π D ≫ d ≫ v
  have := Spread.isFP_PSpace (Fin 2)
  have : IsFP (π D) :=
    MorphismProperty.of_isPullback (P := @IsFP)
      (IsPullback.of_hasBinaryProduct' _ _).flip this
  have : IsFP w := by unfold w; infer_instance
  filter_upwards [S.motion.comm w (d ≫ v) (π D) rfl, S.motion.absolute w prod.snd,
    S.motion.comm w (p ≫ v) e (by rw [sq.w_assoc])] with g h₁ h₂ h₃
  have eq : ProjectiveLine.map (S.act (d ≫ v) g) = S.act w g :=
    prod.hom_ext ((map_π _).trans h₁.symm) ((map_snd _).trans h₂.symm)
  rw [eq]; exact h₃

lemma blow [EtExcision.{0}] [EtHasLineGenerator] [EtIntegralBC.{1}]
    [EtProperBaseChange.{0}] [EtProperBaseChange.{1}] [EtLocalBC.{0}]
    (prime : S.PrimeOrders) (low : S.Low r)
    {v : X ⟶ B} [IsFP v] {d : D ⟶ X} {p : Y ⟶ X}
    [IsFP d] [IsFP p]
    (h : IsProperExcision d p) {e : ProjectiveLine D ⟶ Y}
    (sq : IsPullback e (π D) p d)
    {W : Scheme} {j : W ⟶ Y} [IsOpenImmersion j] [IsFP (j ≫ p ≫ v)]
    (hm : OneMissing p j)
    (hv : S.NiceDegree v r) (hw : S.NiceDegree (j ≫ p ≫ v) r) :
    S.NiceDegree (p ≫ v) r := by
  have := h.proper
  obtain ⟨l,hl⟩ := hv
  obtain ⟨m,hw⟩ := hw
  obtain ⟨k,hk⟩ := low.below (d ≫ v)
  obtain ⟨n,hn⟩ := low.below (p ≫ v)
  refine ⟨m + (r*n + (k + r*k + l)), ?_⟩
  filter_upwards [hl,hw,hk,hn,S.eventually_stable v,S.eventually_stable (d ≫ v),
    S.eventually_stable (p ≫ v), S.eventually_stable (j ≫ p ≫ v), S.motion.base v,
    S.motion.comm _ v d rfl, S.motion.comm _ v p rfl, S.motion.comm _ (p ≫ v) j rfl,
    comm_exceptional (v := v) sq] with g hl hw hk hn sv sd sp sj cv cd cp cj ce
  exact missing hm sp sv hn (fun _ => on_open sj cj hw) fun _ c =>
    ⟨_, excise_rel prime h sq ce (c.rel cp) (c.rel cd) cv sd hk hl⟩

lemma excision (d : D ⟶ X) (p : Y ⟶ X) [IsClosedImmersion d] [IsProper p]
    (h : ∀ U : X.Opens, (∀ x ∈ U, x ∉ Set.range d) → IsIso (p ∣_ U)) :
    IsProperExcision d p := by
  refine ⟨inferInstance,inferInstance,?_⟩
  intro K _ x hx
  let U : X.Opens := ⟨_,d.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have mem : x.support ∈ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro ⟨z,hz⟩
    obtain ⟨w,-⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback d x.hom) z _ hz
    have : Surjective (pullback.snd d x.hom) := ⟨fun _ => ⟨w, Subsingleton.elim ..⟩⟩
    have := isIso_of_isClosedImmersion_of_surjective (pullback.snd d x.hom)
    exact hx ⟨⟨inv (pullback.snd d x.hom) ≫ pullback.fst _ _⟩,Scheme.pt.ext (by
      change (_ ≫ _) ≫ d = x.hom; rw [Category.assoc,pullback.condition,IsIso.inv_hom_id_assoc])⟩
  obtain ⟨x,rfl⟩ := (Scheme.pt.mem_range_pt_iff _ _).mpr mem
  have := h U (fun _ hu => hu)
  obtain ⟨y,rfl⟩ := (p ∣_ U).pt_bijective.2 x
  have sq := isPullback_morphismRestrict p U
  refine ⟨_,(sq.pt_comm y).symm,fun z hz => ?_⟩
  have eq : sq.ptLift _ _ hz.symm = y := (p ∣_ U).pt_injective (sq.ptLift_fst ..)
  exact (eq ▸ sq.ptLift_snd _ _ hz.symm).symm

end Node

namespace Charts

variable {R : Type} [CommRing R] {S : Setup (Sp R)} {r : ℕ}

lemma fp {X : Scheme} {p : X ⟶ Sp R} (h : V.Nice p) : IsFP p := by
  have := h.affine
  have := h.lfp
  exact .mk

open Polynomial

variable [EtLocalBC.{0}] [EtLineLocalSurj] {A : Type} [CommRing A]

lemma line (prime : S.PrimeOrders) {v : Sp A ⟶ Sp R} (hv : V.Nice v)
    (high : S.NiceDegree v r) :
    S.NiceDegree (Sp.map C ≫ v) r := by
  have := fp hv
  have := fp hv.line
  exact high.line prime _ _ (ofPoly_π A 0)

variable [EtExcision.{0}] [EtHasLineGenerator] [EtIntegralBC.{1}]
    [EtProperBaseChange.{0}] [EtProperBaseChange.{1}]

lemma node (prime : S.PrimeOrders) (low : S.Low r)
    (a : A) {v : Sp A ⟶ Sp R} (hv : V.Nice v) (high : S.NiceDegree v r) :
    S.NiceDegree (Sp.map (V.Node.inc a) ≫ v) r := by
  let w := Sp.map C ≫ v
  have : IsFP w := fp hv.line
  have hl := line prime hv high
  obtain ⟨N,p,j,k,D,d,e,_,_,_,ej,_,ek,hm,_,_,sq,away⟩ := V.Node.exists_compactification_geom a
  have : IsFP p := .mk
  have : IsFP d := .mk
  have eq : k ≫ p ≫ w = w := by
    dsimp only [w]
    rw [← Category.assoc p, ← Category.assoc, ek]
  have : IsFP (k ≫ p ≫ w) := eq.symm ▸ ‹IsFP w›
  have h := Node.blow prime low (Node.excision d p away) sq (j := k) hm hl (eq.symm ▸ hl)
  have eq' : j ≫ p ≫ w = Sp.map (V.Node.inc a) ≫ v := by
    rw [← Category.assoc, ej, V.Node.inc, Sp.map_comp, Category.assoc]
  have : IsFP (j ≫ p ≫ w) := eq'.symm ▸ fp (hv.node a)
  exact eq' ▸ h.pull j

lemma nice (prime : S.PrimeOrders) (low : S.Low r) (base : S.NiceDegree (𝟙 _) r)
    {X : Scheme} {p : X ⟶ Sp R} (h : V.Nice p) :
    S.NiceDegree p r := by
  induction h with
  | base => exact base
  | etale f h ih =>
    have := fp h
    have := fp (h.etale f)
    exact ih.pull f
  | line h ih => exact line prime h ih
  | node a h ih => exact node prime low a h ih

end Charts

open Et

lemma res_constant {X Y : Scheme.{0}} (f : X ⟶ Y) (n : ℕ) (i : ℤ)
    (x : (Cx.single 0 (ZMod n)).H i) :
    pullH (ZMod n) f i (Hirsch.constant Y x) = Hirsch.constant X x := by
  have e : (Et.pull (ZMod n) f).comp (CxSh.constRUnit _ _) = CxSh.constRUnit _ _ :=
    (CxSh.constRUnit_arrow (EtSite.map f) (.id _)).trans (Cx.Hom.comp_id _)
  rw [Hirsch.constant]
  change (Et.pull (ZMod n) f).H i ((CxSh.constRUnit _ _).H i x) = _
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, e]; rfl

variable {K : Type} [Field K] [IsAlgClosed K] {O : ValuationSubring K}
    {S : Setup (Sp O)} (e : Sp K ⟶ Gen (Sp O)) [IsIso e]

include e in
lemma base (r : ℕ) : S.NiceDegree (𝟙 _) r := by
  refine ⟨1,Eventually.of_forall fun g x hx h => ?_⟩
  have := x.locMap_isIso hx.center
  apply (good_iff (x.mapLocTo_locMap _ x h) (pull_bij _)).mpr
  intro v
  obtain ⟨y,-⟩ := OverPoint.center_surjective (X := Sp K) default
  obtain ⟨w,hw⟩ := (Hirsch.qiso_constant ⟨0,Cx.single.isGE⟩
    ((isStrictCenter_field y.center).etCenter) r).2 (pullH (ZMod _) e r v)
  change Hirsch.constant (Sp K) w = _ at hw
  have eq := congrArg (pullH (ZMod (S.n g)) (inv e) r) hw
  rw [res_constant, pullH_pullH, IsIso.inv_hom_id, pullH_id, LinearMap.id_apply] at eq
  rw [← eq]
  exact sub_eq_zero.mpr (res_constant ..)

variable [EtLocalBC.{0}] [EtLineLocalSurj]
    [EtExcision.{0}] [EtHasLineGenerator] [EtIntegralBC.{1}]
    [EtProperBaseChange.{0}] [EtProperBaseChange.{1}]
    [EtCechDescent.{0}] [V.LocalUniformization] [CharZero K]

public theorem works (he : e ≫ Gen.j _ = Sp.map O.subtype)
    (prime : S.PrimeOrders) (r : ℕ) : S.Works r := by
  induction r using Nat.strong_induction_on with
  | h r low =>
    change S.Low r at low
    apply works_of_affine
    intro X _ p hp
    obtain ⟨Y,f,_,_,hf,h⟩ := V.LocalUniformization.uniformize p
    have : IsFP f := .mk
    apply descent low f
    · intro z
      apply hf
      rw [← Scheme.Hom.comp_apply, ← Gen.map_j, Scheme.Hom.comp_apply]
      obtain ⟨t,ht⟩ := e.surjective (Gen.map p z)
      rw [← ht, ← Scheme.Hom.comp_apply, he]
      change Ideal.comap O.subtype t.asIdeal = ⊥
      have : t.asIdeal.IsPrime := t.isPrime
      rw [Ideal.eq_bot_of_prime t.asIdeal,
        Ideal.comap_bot_of_injective O.subtype Subtype.val_injective]
    · have := (quasiCompact_iff_compactSpace f).mp inferInstance
      apply NiceMap.local_source
      intro y
      obtain ⟨U,hy,-,Z,g,q,eq,hq⟩ := h y
      have := Charts.fp hq
      exact ⟨U,hy,eq ▸ (Charts.nice prime low (base e r) hq).map.pre g⟩

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.Setup
