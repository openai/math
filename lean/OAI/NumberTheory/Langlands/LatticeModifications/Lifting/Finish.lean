module

public import OAI.NumberTheory.Langlands.EndpointPaths
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Double.System
public import OAI.NumberTheory.Langlands.LawEnvelope
public import OAI.NumberTheory.Langlands.LawObservations
import OAI.NumberTheory.Langlands.ActionA.InternalBasic
public import OAI.NumberTheory.Langlands.Law.Calc
import Mathlib.Tactic.Linarith

/-!
# Assembling the endpoint category

Amplify a seed on the exact category. The coarse category thus gains a
compatible law of the same masses.

We also propagate stability from two checks: literal spectators and
the pole estimate on coefficient arrows.
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open Law Double Filter Topology

namespace Panel
variable {C H : Ac.{0}} {I : Type} [Abel H] {F : I → AF C H}
    (p : Panel F) (l : I → Length H ℝ) (U : UFrame I)

/-- Exact marks into and out of complemented wires. -/
def Mono {X Y : C} (f : Mor X Y) : Prop :=
  p.TracksPull f ∧ ∃ g, f ≫ₐ g = aid X


theorem gap_add (X Y Z : C) :
    p.gap l X Y + p.gap l Y Z = p.gap l X Z := by
  ext; simp [gap]

local notation "J" => p.fine l U

theorem tends {X Y : C} {f : Mor X Y} (h : (J).allows f) :
    Tendsto (p.fault l f) U.f (𝓝 0) := h

theorem lower {X Y : C} {f : Mor X Y} (h : (J).allows f) (hf : f.IsIso) :
    ∀ᶠ i in U.f, -1 ≤ p.gap l X Y i := by
  filter_upwards [(p.tends l U h).eventually (ge_mem_nhds zero_lt_one)] with i (hi : _ ≤ 1)
  have h' := p.fault_inv l hf.iso i
  rw [hf.iso_hom] at h'
  linarith only [h', hi, show (0:ℝ) ≤ _ from p.fault_nonneg l hf.iso.inv i]

theorem price {X Y : C} {c} (h : ∀ᶠ i in U.f, -1 ≤ p.gap l X Y i)
    (h' : ∀ᶠ i in U.f, p.gap l X Y i ≤ c) :
    ∃ d, Tendsto (p.gap l X Y) U.f (𝓝 d) := by
  obtain ⟨d,_,h⟩ := (isCompact_iff_ultrafilter_le_nhds.mp
    (isCompact_Icc (a := -1) (b := c))) (U.ultra.map (p.gap l X Y))
    (le_principal_iff.mpr (h.and h'))
  exact ⟨d,h⟩


theorem free {X Y : (J).cat} (e : IsoA X Y) :
    Tendsto (p.gap l ((J).incl X) ((J).incl Y)) U.f (𝓝 0) := by
  have h := (p.tends l U ((J).allows_incl e.inv)).sub
    (p.tends l U ((J).allows_incl e.hom))
  rw [sub_self] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  exact sub_eq_iff_eq_add'.mpr (p.fault_inv l ((J).incl.iso e) i)


variable {A : Ac.{0}} [Abel A] [Measured A] [Tensor A]

/-- Stability assumptions. -/
structure Scale (S : ActionA C A) : Prop where
  fine : Stable (p.fine l U) S
  coarse : Stable (p.coarse l U) S
  charge {X Y : C} (i : IsoA X Y) {d} :
    Tendsto (p.gap l X Y) U.f (𝓝 d) →
    ∀ a : A, Tendsto (p.gap l (S X a) (S Y a)) U.f (𝓝 (d * len A a))


variable {p l U} {S : ActionA C A}

def system (h : p.Closed) (s : p.Scale l U S) : System s.fine.action where
  inc f := ((J).incl.map f).IsIso
  finite {X Y} f d := ((J).incl.map f).IsIso ∧
    Tendsto (p.gap l ((J).incl X) ((J).incl Y)) U.f (𝓝 d)
  mono f := p.Mono ((J).incl.map f)
  epi f := p.TracksPush ((J).incl.map f)
  seq hf hg := hf.seq hg
  cancel hj e := (J).faithful (hj.cancel_right.mp (congrArg (J).incl.map e))
  finite_inc hf := hf.1
  factor {X Y Z f g d} hg := by
    rintro ⟨hf,hfg⟩
    have he := (hf.of_seq_left hg : ((J).incl.map f).IsIso)
    have hg' := p.lower l U ((J).allows_incl g) hg
    obtain ⟨e,he'⟩ := p.price l U (p.lower l U ((J).allows_incl f) he) (c := d+2) (by
      filter_upwards [hg', hfg.eventually (ge_mem_nhds (lt_add_one d))] with i hi (hi' : _ ≤ d+1)
      have a := congrFun (p.gap_add l ((J).incl X) ((J).incl Y) ((J).incl Z)) i
      simp only [Pi.add_apply] at a
      linarith)
    refine ⟨e,d-e,⟨he,he'⟩,⟨hg,?_⟩,(add_sub_cancel ..).symm⟩
    rw [← p.gap_add l _ ((J).incl Y)] at hfg
    simpa only [Pi.add_apply, add_sub_cancel_left] using hfg.sub he'
  scale hf a _ := ⟨(S.right a).map_isIso hf.1,s.charge hf.1.iso hf.2 a⟩
  enlarge {X Y Z i} f hi := by
    let i' := hi.iso
    let u := (J).incl.map f ≫ₐ i'.inv
    obtain ⟨B,e,hv⟩ := h.sum u
    let k := e.symm.trans i'
    have eq :
        bip.desc e.hom (u ≫ₐ e.hom) ≫ₐ k.hom = (J).incl.map (bip.desc i f) := by
      change _ ≫ₐ (e.inv ≫ₐ i'.hom) = bip.desc i'.hom ((J).incl.map f)
      simp [bip.desc_seq,u]
    have hk : (J).allows k.hom := (p.push_test l hv _ _).mpr
      (eq.symm ▸ (J).allows_incl _)
    exact ⟨(J).of B,(J).arrow hk,(J).arrow ((p.unlock l h (.tiny U)).sub (p.push_exact hv)),
      k.hom_isIso,hv,(J).faithful eq⟩
  pull {X Y Z i} f hi := by
    let i' := hi.iso
    let u := (J).incl.map f ≫ₐ i'.inv
    obtain ⟨B,e,hv⟩ := h.graph u
    have ht : (J).allows _ := (p.unlock l h (.tiny U)).sub (p.pull_exact hv)
    have he : (J).allows e.hom := by simpa using (J).seq ht ((J).fst _ _)
    have hg : (J).allows (e.hom ≫ₐ u) := by simpa using (J).seq ht ((J).snd _ _)
    refine ⟨(J).of B,(J).arrow he,(J).arrow hg,e.hom_isIso,⟨hv,?_⟩, (J).faithful ?_, ?_⟩
    · refine ⟨bip.fst ≫ₐ e.inv, ?_⟩
      change bip.lift e.hom (e.hom ≫ₐ u) ≫ₐ bip.fst ≫ₐ e.inv = aid B
      rw [← Mor.seq_assoc]
      simp
    · change e.hom ≫ₐ (J).incl.map f = (_ ≫ₐ u) ≫ₐ i'.hom
      simp [u]
    · intro D a b k
      let c := (J).incl.map a ≫ₐ e.inv
      have eq : c ≫ₐ e.hom = (J).incl.map a := by simp [c]
      have au : (J).incl.map a ≫ₐ u = (J).incl.map b := by
        refine i'.hom_isIso.cancel_right.mp ?_
        simp only [u,Mor.seq_assoc,i'.inv_hom,Mor.seq_aid]
        exact congrArg (J).incl.map k
      have hc : (J).allows c := by
        rw [p.pull_test l hv,bip.seq_lift,← Mor.seq_assoc,eq,au]
        exact (J).allows_incl (bip.lift a b)
      exact ⟨(J).arrow hc,(J).faithful eq⟩

variable {D : Ac.{0}} [Abel D] [Measured D] (l U)

/-- A seed observation. Bounds use only arrows on the exact category.
The multiplier in `bound` has been absorbed in the choice of length. -/
structure Station (V : AF p.exact.cat D) : Prop where
  mass {X Y : p.exact.cat} (e : IsoA (p.exact.incl X) (p.exact.incl Y)) :
    len D (V X) = len D (V Y)
  mono {X Y} (f : Mor X Y) :
    p.Mono (p.exact.incl.map f) → (V.map f).Monic
  epi {X Y} (f : Mor X Y) :
    p.TracksPush (p.exact.incl.map f) → (V.map f).Epic
  efface (Y) : ∃ (X : p.exact.cat) (f : Mor X Y),
    (p.exact.incl.map f).IsIso ∧ V.map f = 0
  bound {X Y} (f : Mor X Y) (d) :
    (p.exact.incl.map f).IsIso →
    Tendsto (p.gap l (p.exact.incl X) (p.exact.incl Y)) U.f (𝓝 d) →
    len D (V Y) - (len D).rk (V.map f) ≤ d

abbrev first (h : p.Closed) : Unlock p.exact (p.fine l U) :=
  p.unlock l h (.tiny U)

namespace Station
variable {l U} {V : AF p.exact.cat D} (hv : Station l U V) (h : p.Closed)
include hv

theorem inverts : V.Inverts (first l U h).denom := by
  intro X Y f hf
  let e : IsoA _ _ := (show ((first l U h).forward.map f).IsIso from hf).iso
  have ne : (p.exact.incl.map f).IsIso := ((J).incl.iso e).hom_isIso
  have w := sub_nonpos.mp (hv.bound f 0 ne (p.free l U e))
  have e' := le_antisymm ((len D).rk_le_tgt _) w
  exact Measured.faithful.isIso_iff.mpr ⟨e'.trans (hv.mass ne.iso).symm,e'⟩

@[instance_reducible] def obs : AF (J).cat D :=
  (first l U h).desc V (hv.inverts h)

theorem obs_map {X Y} (f : Mor X Y) :
    (hv.obs h).map ((first l U h).forward.map f) = V.map f :=
  (first l U h).desc_map ..

theorem obs_map_of {X Y : (J).cat} (f : Mor X Y)
    (hf : p.exact.allows ((J).incl.map f)) :
    (hv.obs h).map f = V.map (p.exact.arrow hf) :=
  hv.obs_map h (p.exact.arrow hf)

theorem obs_mass {X Y : (J).cat} (e : IsoA ((J).incl X) ((J).incl Y)) :
    len D (hv.obs h X) = len D (hv.obs h Y) :=
  hv.mass e

theorem seed [Tensor D] (j : TFun A D) (s : p.Scale l U S)
    (hc : Compatible s.fine.action (observe (hv.obs h) j)) :
    Seed (system h s) (observe (hv.obs h) j) where
  compatible := hc
  mass {_ _ f} hi := by
    change ((J).incl.map f).IsIso at hi
    rw [observe_mass,observe_mass]
    exact hv.obs_mass h hi.iso
  mono {_ _ f} hf := by
    change p.Mono _ at hf
    rw [observe_mass,observe_rk,hv.obs_map_of h f (p.pull_exact hf.1)]
    exact (len D).rk_monic (hv.mono _ hf)
  epi {_ _ f} hf := by
    change p.TracksPush _ at hf
    rw [observe_mass,observe_rk,hv.obs_map_of h f (p.push_exact hf)]
    exact (len D).rk_epic (hv.epi _ hf)
  efface Y := by
    let Z := p.exact.of ((J).incl Y)
    obtain ⟨X,f,hi,e⟩ := hv.efface Z
    change ∃ X, ∃ f : Mor X ((first l U h).forward Z), (system h s).inc f ∧
      (observe (hv.obs h) j.toAF).rk f = 0
    refine ⟨_, (first l U h).forward.map f, hi, ?_⟩
    rw [observe_rk,hv.obs_map,e]
    exact Length.rk_zero ..
  bound {X Y f d} hf := by
    obtain ⟨hi,hd⟩ := hf
    rw [TLaw.nullity,observe_mass,observe_rk,hv.obs_mass h hi.iso]
    obtain ⟨B,e,he,v,w⟩ := (first l U h).roof ((J).allows_incl f)
    let k : IsoA ((J).of B) X := (J).iso e ⟨(first l U h).sub he, v⟩
    refine le_trans (sub_le_sub_left
      ((len D).rk_seq_le_right ((hv.obs h).map k.hom) _) _) ?_
    rw [← AF.map_seq,hv.obs_map_of h (k.hom ≫ₐ f) w]
    refine hv.bound _ _ (e.hom_isIso.seq hi) ?_
    rw [← p.gap_add l _ ((J).incl X), ← zero_add d]
    exact (p.free l U k).add hd


/-- Endpoint conclusion. -/
theorem finish [Tensor D] [TensorMeasured A] [AllLengths A] [Calc] [EnvelopeAPI]
    [AmplificationAPI] (join : JoinPrinciple A)
    (j : TFun A D) (s : p.Scale l U S)
    (hc : Compatible s.fine.action (observe (hv.obs h) j)) :
    ∃ L, Compatible s.coarse.action L ∧
      ∀ X, L.mass ((p.coarse l U).of (p.exact.incl X)) = len D (V X) := by
  let hs := hv.seed h j s hc
  obtain ⟨P,hp,m,r⟩ := AmplificationAPI.amplify join _ hs
  obtain ⟨E,_,_,T,i,g,_⟩ := hp.envelope
  let W := p.coarse l U
  let q : Unlock (J) W := p.unlock_coarse l h U
  have hi : i.toAF.Inverts q.denom := by
    intro X Y f hf
    let e := (show (q.forward.map f).IsIso from hf).iso
    have ex : ((J).incl.map f).IsIso := (W.incl.iso e).hom_isIso
    obtain ⟨c,hc⟩ := W.allows_incl e.inv
    obtain ⟨d,hd⟩ := p.price l U (p.lower l U ((J).allows_incl f) ex) (c := c) (by
      filter_upwards [hc] with k hk
      have v := p.fault_inv l (W.incl.iso e) k
      exact le_trans (by
        change _ ≤ p.fault l (W.incl.iso e).inv k
        rw [v]; exact le_add_of_nonneg_left (p.fault_nonneg l _ k)) hk)
    erw [Measured.faithful.isIso_iff,g.rk,g.mass,g.mass,m,m,r (f:=f) (d:=d) ⟨ex,hd⟩]
    exact ⟨rfl,hs.mass (f:=f) ex⟩
  let G := q.desc i.toAF hi
  refine ⟨_, g.realizable.compatible.pull G
    (q.descMove s.fine s.coarse hi i.isoMove), ?_⟩
  intro X
  rw [TLaw.pull_mass,T.law_mass]
  change len E (i ((first l U h).forward X)) = _
  rw [g.mass,m,observe_mass]
  rfl

end Station
end Panel
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open Filter Topology

variable {I : Type} {C H A : Ac.{0}} [Abel H]

namespace Allow

/-- Fault tending to zero along a filter. -/
def vanishing (U : Filter I) : Allow I where
  holds f := Tendsto f U (𝓝 0)
  zero := tendsto_const_nhds
  add h k := by simpa using h.add k
  mono h k g := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g h k

structure Cushions (w : Allow I) (U : Filter I) : Prop where
  tiny {f} : Tendsto f U (𝓝 0) → w.holds f
  mul {f} : w.holds f → ∀ r, 0 ≤ r → w.holds (fun i => f i * r)

theorem vanishing_cushions (U : Filter I) : (vanishing U).Cushions U where
  tiny h := h
  mul h r _ := by
    change Tendsto _ U (𝓝 0) at *
    simpa using h.mul_const r

theorem finite_cushions (U : Filter I) : (finite U).Cushions U where
  tiny h := ⟨1,h.eventually (ge_mem_nhds zero_lt_one)⟩
  mul := by
    rintro _ ⟨c,h⟩ r hr
    exact ⟨c*r,h.mono fun _ => (mul_le_mul_of_nonneg_right · hr)⟩

end Allow

section

variable (P : WideA C)

/-- Allowed both ways. -/
def OpenWay {X Y : C} (e : IsoA X Y) :=
  P.allows e.hom ∧ P.allows e.inv

namespace OpenWay

variable {P} {X Y Z T : C} {e : IsoA X Y}

theorem trans {d : IsoA Y Z} (h : OpenWay P e) (k : OpenWay P d) :
    OpenWay P (e.trans d) :=
  ⟨P.seq h.1 k.1, P.seq k.2 h.2⟩

theorem symm (h : OpenWay P e) : OpenWay P e.symm := ⟨h.2,h.1⟩

theorem of_hom {d : IsoA X Y} (h : OpenWay P d) (k : e.hom = d.hom) : OpenWay P e := by
  rwa [show e = d from IsoA.ext k]

theorem cancel {d : IsoA Y Z} (h : OpenWay P d) :
    OpenWay P (e.trans d) → OpenWay P e :=
  fun k => (k.trans h.symm).of_hom (by simp)

theorem square {d : IsoA Z T} {i : IsoA X Z} {j : IsoA Y T}
    (hi : OpenWay P i) (hj : OpenWay P j) (hd : OpenWay P d)
    (sq : e.hom ≫ₐ j.hom = i.hom ≫ₐ d.hom) :
    OpenWay P e :=
  hj.cancel ((hi.trans hd).of_hom sq)

theorem down {f : Mor X Y} {g : Mor Z T} {i : IsoA X Z} {j : IsoA Y T}
    (hi : OpenWay P i) (hj : OpenWay P j) (hg : P.allows g)
    (sq : f ≫ₐ j.hom = i.hom ≫ₐ g) : P.allows f := by
  have h := P.seq (P.seq hi.1 hg) hj.2
  rw [← sq,Mor.seq_assoc,j.hom_inv,Mor.seq_aid] at h
  exact h

end OpenWay
end

variable [Tensor A] [Abel A] [Measured A] {N : Type}

/-- Battery trick with marked neutral coefficients. -/
def Batteries (b : N → A) :=
  ∀ a : A, ∃ (n m : N) (_ : IsoA (a ⊗ₒ b n) (b m)),
    len A (b n) = 1 ∧ len A (b m) = len A a


namespace Panel

variable {F : I → AF C H} (p : Panel F) (l : I → Length H ℝ)

def size (X : C) (i : I) := (l i).sb (p.cut i X)

/-- Tests on an action. -/
structure Network (U : Filter I) (b : N → A) (S : ActionA C A) : Prop where
  pole (X : C) {a c} (g : Mor a c) :
    Tendsto (p.fault l (S.map (aid X) g)) U (𝓝 0)
  unit (X) : OpenWay p.exact (S.unit X)
  assoc (X a n) : OpenWay p.exact (S.assoc X a (b n))
  cost {X Y} (f : Mor X Y) (n i) :
    p.fault l (S.map f (aid (b n))) i = p.fault l f i * len A (b n)
  size (X n i) :
    p.size l (S X (b n)) i = p.size l X i * len A (b n)

theorem approx_open (w : Allow I) {X Y} {e : IsoA X Y} (h : OpenWay p.exact e) :
    OpenWay (p.approx l w) e :=
  ⟨p.fault_allowed l w h.1,p.fault_allowed l w h.2⟩

theorem size_exact {X Y} {e : IsoA X Y} (h : OpenWay p.exact e) :
    p.size l X = p.size l Y := by
  funext i
  have t := p.fault_inv l e i
  rw [p.fault_zero l h.1,p.fault_zero l h.2,Pi.zero_apply,zero_add] at t
  exact (sub_eq_zero.mp t.symm).symm

namespace Network

open CategoryTheory.Langlands

variable {p l} {U : Filter I} {b : N → A} {S : ActionA C A}
    (h : p.Network l U b S)
include h

theorem size_scale (hb : Batteries b) (X : C) (a) :
    Tendsto (fun i => p.size l (S X a) i - p.size l X i * len A a) U (𝓝 0) := by
  obtain ⟨n,m,e,hn,hm⟩ := hb a
  have v := (h.pole X e.hom).sub (h.pole X e.inv)
  rw [sub_zero] at v
  refine v.congr (fun i => ?_)
  let d := (S.left X).iso e
  change p.fault l d.hom i - p.fault l d.inv i = _
  rw [p.fault_inv]
  change _ - (_ + (p.size l (S X (b m)) i - p.size l (S X (a ⊗ₒ b n)) i)) = _
  rw [← p.size_exact l (h.assoc X a n), h.size,h.size,hn,hm,mul_one]
  abel

variable {w : Allow I}
local notation "Q" => p.approx l w

theorem amp_cancel {X Y} (f : Mor X Y) {n : N} (hn : len A (b n) = 1) :
    (Q).allows (S.map f (aid (b n))) → (Q).allows f := by
  change w.holds _ → w.holds _
  have : p.fault l (S.map f (aid (b n))) = p.fault l f := by
    funext i; rw [h.cost,hn,mul_one]
  rw [this]
  exact id

variable (hw : w.Cushions U)
include hw

theorem coeff_iso (X : C) {a c} (e : IsoA a c) :
    OpenWay Q ((S.left X).iso e) :=
  ⟨hw.tiny (h.pole X e.hom), hw.tiny (h.pole X e.inv)⟩

theorem neutral_map {X Y} {f : Mor X Y} (hf : (Q).allows f) (n : N) :
    (Q).allows (S.map f (aid (b n))) := by
  change w.holds _
  rw [funext (h.cost f n)]
  exact hw.mul hf _ ((len A).nonneg _)

variable (hb : Batteries b)
include hb

theorem map {X Y} {f : Mor X Y} (hf : (Q).allows f) (a : A) :
    (Q).allows (S.map f (aid a)) := by
  obtain ⟨n,m,e,hn,_⟩ := hb a
  have fm := h.neutral_map hw hf m
  have fn : (Q).allows (S.map f (aid (a ⊗ₒ b n))) := by
    refine OpenWay.down (h.coeff_iso hw X e) (h.coeff_iso hw Y e) fm ?_
    change _ ≫ₐ S.map (aid Y) e.hom = S.map (aid X) e.hom ≫ₐ _
    simp [← S.map_seq]
  refine h.amp_cancel _ hn (OpenWay.down (p.approx_open l w (h.assoc X a n))
    (p.approx_open l w (h.assoc Y a n)) fn ?_)
  rw [S.assoc_nat]
  simp

theorem stable (hs : S.Coherent) : Stable Q S where
  unit X := p.approx_open l w (h.unit X)
  map {X Y a c f} hf g := by
    rw [← Mor.seq_aid f, ← Mor.aid_seq g,S.map_seq]
    exact (Q).seq (h.map hw hb hf a) (hw.tiny (h.pole Y g))
  assoc X a c := by
    obtain ⟨n,m,e,hn,_⟩ := hb c
    let e' := (tensorBi A).iso (.refl a) e
    have openAC : OpenWay Q (S.assoc X a (c ⊗ₒ b n)) := by
      refine OpenWay.square (h.coeff_iso hw (S X a) e) (h.coeff_iso hw X e')
        (p.approx_open l w (h.assoc X a m)) ?_
      have k := S.assoc_nat (aid X) (aid a) e.hom
      rw [S.map_aid] at k
      exact k.symm
    have openAmp : OpenWay Q ((S.right (b n)).iso (S.assoc X a c)) :=
      OpenWay.square (p.approx_open l w (h.assoc (S X a) c n))
        ((p.approx_open l w (h.assoc X (a ⊗ₒ c) n)).trans
          (h.coeff_iso hw X (tAssoc a c (b n))))
        openAC (hs.pentagon X a c (b n))
    exact ⟨h.amp_cancel _ hn openAmp.1,h.amp_cancel _ hn openAmp.2⟩

end Network

theorem Network.scale {p : Panel F} {l} {U : UFrame I} {b : N → A} {S}
    (h : p.Network l U.f b S) (hb : Batteries b) (hs : S.Coherent) : p.Scale l U S where
  fine := h.stable (Allow.vanishing_cushions _) hb hs
  coarse := h.stable (Allow.finite_cushions _) hb hs
  charge {X Y} _ {d} hd a := by
    have v := (hd.mul_const (len A a)).add
      ((h.size_scale hb Y a).sub (h.size_scale hb X a))
    rw [sub_zero,add_zero] at v
    refine v.congr fun i => ?_
    change (p.size l Y i - p.size l X i) * _ + _ =
      p.size l (S Y a) i - p.size l (S X a) i
    rw [sub_mul]
    abel

end Panel

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting
open scoped Ac

variable {C A : Ac.{0}} [Tensor A] {S : ActionA C A}

theorem Tags.coherent (p : Tags C) (hs : S.Coherent) (r) :
    (p.action S r).Coherent where
  pentagon X a b c := hs.pentagon (p.forget X) a b c
  triangle X b := hs.triangle (p.forget X) b

theorem Stable.coherent {P : WideA C} (h : Stable P S) (hs : S.Coherent) :
    h.action.Coherent where
  pentagon X a b c := P.faithful (hs.pentagon (P.incl X) a b c)
  triangle X b := P.faithful (hs.triangle (P.incl X) b)

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
