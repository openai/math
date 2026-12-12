module

public import OAI.NumberTheory.Transcendence.Lefschetz.Support
public import OAI.NumberTheory.Transcendence.Curves.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Monodromy of the vanishing packet

Here, for a family X over a parameter space P and x in a good
part of that space, we consider the cohomology of X relative to
its fiber at x. We define transport using a path probe: the same
over the unit interval, i.e., the cohomology of X × I relative to
the probe fiber. Evaluation at either end is an isomorphism.
This is similar in spirit to `Cell.Stiff`, but customized for
relative vanishing cohomology as used in our Picard–Lefschetz
argument.

We allow any ring coefficients to compare across rational and complex
realizations. We also track the topology of a marked subset of X
(used for the support pairing).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Set Function Topology Betti Curves
open scoped unitInterval

structure VanPacket (X P : Type) [TopologicalSpace X] [TopologicalSpace P] where
  f : C(X,P)
  good : Set P
  marked : Set X
  proper : IsProperMap f
  sep : T2Space X
  sep_base : T2Space P
  move (x : X) : f x ∈ good → CanMove f marked x

namespace VanPacket

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  (F : VanPacket X P) {T : Type} [TopologicalSpace T]

def Y (a : F.good) : Set X := F.f ⁻¹' {a.1}

def probe (g : C(T, F.good)) : Set (X × T) :=
  {p | F.f p.1 = (g p.2).1}

variable (R : Type) [Ring R] (n : ℤ)
  {a b c : F.good}

abbrev E (a : F.good) := subH R (F.Y a) n

def put (X : Type) [TopologicalSpace X] (t : T) : C(X,X × T) :=
  (ContinuousMap.id X).prodMk (.const _ t)

variable (g : C(T,F.good)) (t : T)

lemma maps_put (ht : g t = a) :
    MapsTo (put X t) (F.Y a) (F.probe g) :=
  fun _ hx => show F.f _ = (g t).1 from ht.symm ▸ hx

/-- Insertion of a fiber into a probe fiber. -/
abbrev atFiber (ht : g t = a) : C(F.Y a,F.probe g) :=
  subMap _ (F.maps_put g t ht)

/-- Evaluation to a fiber. -/
abbrev ev (ht : g t = a) : subH R (F.probe g) n →ₗ[R] F.E R n a :=
  subPull R (put X t) (F.maps_put g t ht) n

lemma pullH_put_bijective (ht : Collapses t) :
    Bijective (pullH R (put X t) n) := by
  have := ht.contractibleSpace
  apply (Bijective.of_comp_iff _ (pullH_bijective_triv R .fst
    (Homeomorph.refl (X × T)) (fun _ => rfl) n)).mp
  rw [← LinearMap.coe_comp, ← pullH_comp,
    show ContinuousMap.fst.comp (put X t) = .id X from rfl, pullH_id]
  exact bijective_id

/-- Retraction from a probe fiber to a fiber, respecting the marking. -/
structure Return (ht : g t = a) where
  map : C(F.probe g,F.Y a)
  left (x) : map (F.atFiber g t ht x) = x
  slide : C(I × F.probe g,F.probe g)
  zero (p) : slide (0,p) = p
  one (p) : slide (1,p) = F.atFiber g t ht (map p)
  mem (s p) : (slide (s,p)).1.1 ∈ F.marked ↔ p.1.1 ∈ F.marked

lemma exists_return [CompactSpace T] [T2Space T]
    (hc : Collapses t) (ht : g t = a) :
    Nonempty (F.Return g t ht) := by
  have := F.sep
  have cg := continuous_subtype_val.comp g.continuous
  have pr := (TopCart.pullback F.f.continuous cg).flip.isProperMap_f F.proper
  have : CompactSpace (F.probe g) :=
    isCompact_univ_iff.mp (pr.isCompact_preimage isCompact_univ)
  obtain ⟨H,cH,h0,mem,fix,h1⟩ := CanMove.flow (X := F.probe g)
    continuous_subtype_val.snd hc (s := {p | p.1.1 ∈ F.marked})
    (fun p => by
      have e : F.f p.1.1 ∈ F.good := (show F.f p.1.1 = _ from p.2).symm ▸ (g p.1.2).2
      exact (F.move _ e).pullback_subtype cg)
  have m (p) : (H (1,p)).1.1 ∈ F.Y a := by
    change F.f _ = a.1
    rw [show F.f _ = _ from (H (1,p)).2, h1, ht]
  exact ⟨{
    map := ⟨fun p => ⟨_,m p⟩, by fun_prop⟩
    left x := Subtype.ext (congrArg (fun p => p.1.1) (fix 1 _ rfl))
    slide := ⟨H,cH⟩
    zero := h0
    one p := Subtype.ext (Prod.ext rfl (h1 p))
    mem := mem
  }⟩

namespace Return

variable {F g t} {ht : g t = a} (r : F.Return g t ht)

lemma mem_map (p : F.probe g) : (r.map p).1 ∈ F.marked ↔ p.1.1 ∈ F.marked := by
  have := r.mem 1 p
  rw [r.one] at this
  exact this

open scoped ContinuousMap in
def equiv : F.Y a ≃ₕ F.probe g where
  toFun := F.atFiber g t ht
  invFun := r.map
  left_inv := by
    rw [show r.map.comp _ = .id _ from ContinuousMap.ext r.left]
  right_inv := .symm ⟨⟨r.slide,r.zero,r.one⟩⟩

end Return

section

variable [CompactSpace T] [T2Space T]

lemma bijective_atFiber (hc : Collapses t) (ht : g t = a) :
    Bijective (pullH R (F.atFiber g t ht) n) :=
  pullH_bijective_of_homotopyEquiv R _ (F.exists_return g t hc ht).some.equiv
    (fun _ => rfl) n

lemma bijective_ev (hc : Collapses t) (ht : g t = a) :
    Bijective (F.ev R n g t ht) :=
  subPull_bijective R _ _ (fun _ => pullH_put_bijective R _ t hc)
    (fun _ => F.bijective_atFiber R _ g t hc ht) n

def evEquiv (hc : Collapses t) (ht : g t = a) :
    subH R (F.probe g) n ≃ₗ[R] F.E R n a :=
  .ofBijective _ (F.bijective_ev R n g t hc ht)

end

/-! ### Transport -/

abbrev initial (p : Path a b) := F.ev R n p.toContinuousMap 0 p.source
abbrev terminal (p : Path a b) := F.ev R n p.toContinuousMap 1 p.target

def along (p : Path a b) : F.E R n a ≃ₗ[R] F.E R n b :=
  (F.evEquiv R n p.toContinuousMap 0 (.interval _) p.source).symm.trans
    (F.evEquiv R n p.toContinuousMap 1 (.interval _) p.target)

lemma along_initial (p : Path a b) (x) :
    F.along R n p (F.initial R n p x) = F.terminal R n p x :=
  congrArg (F.terminal R n p)
    ((F.evEquiv R n p.toContinuousMap 0 (.interval _) p.source).symm_apply_apply x)

lemma surjective_initial (p : Path a b) : Surjective (F.initial R n p) :=
  (F.bijective_ev R n p.toContinuousMap 0 (.interval _) p.source).2

lemma along_ev (p : Path a b) (i : C(I,T))
    (hi : ∀ u, g (i u) = p u)
    {s t : T} (hs : i 0 = s) (ht : i 1 = t) {hs' : g s = a} {ht' : g t = b}
    (x : subH R (F.probe g) n) :
    F.along R n p (F.ev R n g s hs' x) = F.ev R n g t ht' x := by
  subst s t
  let h : C(X × I,X × T) := ⟨fun z => (z.1,i z.2), by fun_prop⟩
  have m : MapsTo h (F.probe p.toContinuousMap) (F.probe g) := by
    intro z hz
    change F.f z.1 = (g (i z.2)).1
    rw [hi]
    exact hz
  have e := F.along_initial R n p (subPull R h m n x)
  rw [initial,terminal,ev,ev,subPull_comp_apply,subPull_comp_apply] at e
  exact e

@[simp] lemma along_refl : F.along R n (.refl a) = .refl .. := by
  ext x
  obtain ⟨y,rfl⟩ := F.surjective_initial R n (.refl a) x
  simp only [LinearEquiv.refl_apply]
  exact F.along_ev R n _ _ (.const _ 0) (fun _ => rfl) rfl rfl y

lemma along_homotopic {p q : Path a b} (h : p.Homotopic q) :
    F.along R n p = F.along R n q := by
  obtain ⟨H⟩ := h
  let g : C(I × I,F.good) := ⟨_,H.continuous⟩
  ext x
  obtain ⟨y,rfl⟩ := (F.bijective_ev R n g (0,0)
    (.prod (.interval _) (.interval _)) (H.source 0)).2 x
  let row (t : I) : C(I,I × I) := ⟨fun s => (t,s), by fun_prop⟩
  let col (t : I) : C(I,I × I) := ⟨fun s => (s,t), by fun_prop⟩
  let x (t) := F.ev R n g (t,0) (H.source t) y
  let z (t) := F.ev R n g (t,1) (H.target t) y
  have h0 : F.along R n (.refl _) (x 0) = x 1 :=
    F.along_ev R n g _ (col 0) H.source rfl rfl y
  have h1 : F.along R n (.refl _) (z 0) = z 1 :=
    F.along_ev R n g _ (col 1) H.target rfl rfl y
  simp only [along_refl, LinearEquiv.refl_apply] at h0 h1
  calc F.along R n p (x 0)
    _ = z 0 := F.along_ev R n g p (row 0) (fun _ => by simp [g,row]) rfl rfl y
    _ = F.along R n q (x 0) := by
      rw [h0,h1]
      exact (F.along_ev R n g q (row 1) (fun _ => by simp [g,row]) rfl rfl y).symm

lemma along_trans (p : Path a b) (q : Path b c) :
    F.along R n (p.trans q) = (F.along R n p).trans (F.along R n q) := by
  let l : C(I,I) := ⟨fun t ↦ ⟨t.val / 2, by
    constructor <;> linarith [t.property.1, t.property.2]⟩, by fun_prop⟩
  let r : C(I,I) := ⟨fun t ↦ ⟨(1 + t.val) / 2, by
    constructor <;> linarith [t.property.1, t.property.2]⟩, by fun_prop⟩
  let g := (p.trans q).toContinuousMap
  have hl (t) : g (l t) = p t := by
    change (p.trans q) ⟨_, (l t).property⟩ = _
    rw [← Path.extend_apply, Path.extend_trans_of_le_half,
      show 2 * (l t).val = t.val from mul_div_cancel₀ _ (by norm_num),
      Path.extend_apply _ t.property]
    exact div_le_div_of_nonneg_right t.property.2 (by norm_num)
  have hr (t) : g (r t) = q t := by
    change (p.trans q) ⟨_, (r t).property⟩ = _
    rw [← Path.extend_apply, Path.extend_trans_of_half_le,
      show 2 * (r t).val - 1 = t.val by dsimp [r]; ring,
      Path.extend_apply _ t.property]
    dsimp [r]; linarith [t.property.1]
  ext x
  obtain ⟨y,rfl⟩ := F.surjective_initial R n (p.trans q) x
  rw [along_initial,LinearEquiv.trans_apply,initial,
    F.along_ev R n g p l hl (show l 0 = 0 by ext; simp [l]) rfl
      (ht' := (hl 1).trans p.target)]
  exact (F.along_ev R n g q r hr (show r 0 = l 1 by ext; simp [r,l])
    (show r 1 = 1 by ext; norm_num [r]) y).symm

/-- Monodromy of the packet. -/
def tr (p : πpath a b) : F.E R n a ≃ₗ[R] F.E R n b :=
  Quotient.lift (F.along R n) (fun _ _ => F.along_homotopic R n) p

lemma tr_initial (p : Path a b) (x) :
    F.tr R n (.mk p) (F.initial R n p x) = F.terminal R n p x :=
  F.along_initial R n p x

@[simp] lemma tr_refl : F.tr R n (.refl a) = .refl .. :=
  F.along_refl R n

@[simp] lemma tr_trans (p : πpath a b) (q : πpath b c) :
    F.tr R n (p.trans q) = (F.tr R n p).trans (F.tr R n q) := by
  unfold πpath at p q
  induction p; induction q
  exact F.along_trans R n _ _

lemma tr_trans_apply (p : πpath a b) (q : πpath b c) (x) :
    F.tr R n (p.trans q) x = F.tr R n q (F.tr R n p x) := by rw [tr_trans]; rfl

@[simp] lemma tr_symm (p : πpath a b) : F.tr R n p.symm = (F.tr R n p).symm := by
  ext x
  apply (F.tr R n p).injective
  rw [LinearEquiv.apply_symm_apply, ← tr_trans_apply,p.symm_trans,tr_refl]
  rfl

/-- A region-wide lift is transported unchanged. -/
lemma tr_lift (p : Path a b) (s : Set X)
    (hp : ∀ t, F.Y (p t) ⊆ s)
    (ha : F.Y a ⊆ s) (hb : F.Y b ⊆ s) (x : subH R s n) :
    F.tr R n (.mk p) (subForget R ha n x) = subForget R hb n x := by
  have m : MapsTo ContinuousMap.fst (F.probe p.toContinuousMap) s :=
    fun _ hx => hp _ hx
  have e := F.tr_initial R n p (subPull R .fst m n x)
  rw [initial,terminal,ev,ev,subPull_comp_apply,subPull_comp_apply] at e
  exact e

/-- Rotate test pairs along paths. -/
lemma test {s : Set T} (p : Path a b)
    (i j : C(T,X)) (hi : MapsTo i s (F.Y a)) (hj : MapsTo j s (F.Y b))
    (H : C(I × T,X)) (h0 : ∀ x, H (0,x) = i x) (h1 : ∀ x, H (1,x) = j x)
    (hp : ∀ t, ∀ x ∈ s, H (t,x) ∈ F.Y (p t)) (x : F.E R n a) :
    subPull R i hi n x = subPull R j hj n (F.tr R n (.mk p) x) := by
  obtain ⟨x,rfl⟩ := F.surjective_initial R n p x
  rw [tr_initial,initial,terminal,ev,ev,subPull_comp_apply,subPull_comp_apply]
  refine DFunLike.congr_fun ?_ x
  refine subPull_eq_of_homotopy R _ _ _ _ (H.prodMk .fst) ?_ ?_ ?_ n
  · exact fun z => Prod.ext (h0 z) rfl
  · exact fun z => Prod.ext (h1 z) rfl
  · exact fun z hz => hp z.1 z.2 hz

lemma π_tr (p : πpath a b) (x : F.E R n a) :
    πH R (subVal _) n (F.tr R n p x) = πH R (subVal _) n x := by
  unfold πpath at p
  induction p with
  | mk p =>
    obtain ⟨x,rfl⟩ := F.surjective_initial R n p x
    erw [tr_initial, terminal, initial, ev, ev, subPull_def, subPull_def,
      πH_relPullH, πH_relPullH]
    symm
    exact DFunLike.congr_fun (pullH_eq_of_homotopic R
      ⟨⟨ContinuousMap.prodMk .snd .fst, fun _ => rfl, fun _ => rfl⟩⟩ n) _

variable (p : Path a b)

abbrev back : F.Return p.toContinuousMap 0 p.source :=
  (F.exists_return _ _ (.interval _) _).some

/-- A map **backwards** on fibers realizing transport of ordinary
cohomology (and compatible with the marking). -/
def route : C(F.Y b,F.Y a) :=
  (F.back p).map.comp
    (F.atFiber _ 1 p.target)

lemma route_mem (x : F.Y b) :
    (F.route p x).1 ∈ F.marked ↔ x.1 ∈ F.marked :=
  (F.back p).mem_map _

lemma tr_δ {i : ℤ} (e : i+1=n) (y : cohom R (F.Y a) i) :
    F.tr R n (.mk p) (δH R _ e y) = δH R _ e (pullH R (F.route p) i y) := by
  have h := F.tr_initial R n p (δH R (subVal _) e (pullH R (F.back p).map i y))
  erw [initial, terminal, ev, ev, subPull_def, subPull_def, relPullH_δH, relPullH_δH,
    ← pullH_comp_apply,← pullH_comp_apply,
    show (F.back p).map.comp _ = .id _ from ContinuousMap.ext (F.back p).left,
    pullH_id] at h
  exact h

lemma bijective_pullH_route : Bijective (pullH R (F.route p) n) := by
  rw [route,pullH_comp]
  exact (F.bijective_atFiber R n p.toContinuousMap _ (.interval _) _).comp
    (pullH_bijective_of_homotopyEquiv R _ (F.back p).equiv.symm (fun _ => rfl) n)

/-- Compatibility with restriction of absolute classes. -/
lemma pullH_route_total (x : cohom R X n) :
    pullH R (F.route p) n (pullH R (subVal _) n x) = pullH R (subVal _) n x := by
  rw [← pullH_comp_apply]
  symm
  refine DFunLike.congr_fun (pullH_eq_of_homotopic R ?_ n) _
  refine ⟨⟨⟨fun z =>
    ((F.back p).slide (z.1,F.atFiber _ 1 p.target z.2)).1.1, by fun_prop⟩, ?_, ?_⟩⟩
  · exact fun _ => congrArg (fun y => y.1.1) ((F.back p).zero _)
  · exact fun _ => congrArg (fun y => y.1.1) ((F.back p).one _)

end VanPacket

/-! ### Restriction followed by inverse boundary -/

section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
    (R : Type) [Ring R] {s u : Set X} {t v : Set T}

/-- Vanishing on a space in successive degrees. -/
structure HGap (R : Type) [Ring R] (i n : ℤ) (X : Type) [TopologicalSpace X] : Prop where
  inc : i + 1 = n
  low : Subsingleton (cohom R X i)
  high : Subsingleton (cohom R X n)

namespace HGap

variable {R} {i n : ℤ}

lemma transfer (xx : HGap R i n X) (f : C(T,X)) (h : ∀ j, Surjective (pullH R f j)) :
    HGap R i n T :=
  ⟨xx.inc, by have := xx.low; exact (h i).subsingleton,
    by have := xx.high; exact (h n).subsingleton⟩

lemma δ_bijective (x : HGap R i n X) (f : C(T,X)) :
    Bijective (δH R f x.inc) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨y,rfl⟩ := (exact_pullH_δH R f x.inc t).mp ht
    rw [x.low.elim y 0, map_zero]
  · exact fun t => (exact_δH_πH R f x.inc t).mp (x.high.elim ..)

abbrev piece (s u : Set X) := Support.part s u

def atPiece (s u : Set X) : C(piece s u,u) :=
  subMap (subVal s) (mapsTo_preimage _ u)

def res (s u : Set X) (n : ℤ) :
    subH R s n →ₗ[R] relCohom R (atPiece s u) n :=
  relPullH R (atPiece s u) (subVal s) (subVal u) (subVal _) rfl n

variable (hu : HGap R i n u)

/-- Restrict and take inverse boundary. -/
def arrival (s : Set X) : subH R s n →ₗ[R] cohom R (piece s u) i :=
  (LinearEquiv.ofBijective _ (hu.δ_bijective (atPiece s u))).symm.toLinearMap
    ∘ₗ res s u n

lemma δ_arrival (x : subH R s n) :
    δH R (atPiece s u) hu.inc (hu.arrival s x) = res s u n x :=
  (LinearEquiv.ofBijective _ (hu.δ_bijective (atPiece s u))).apply_symm_apply _

lemma arrival_δ (x : cohom R s i) :
    hu.arrival s (δH R _ hu.inc x) =
      pullH R (subVal _) i x := by
  apply (hu.δ_bijective (atPiece s u)).1
  erw [δ_arrival, res, relPullH_δH]

lemma maps_piece (f : C(X,T)) (hs : MapsTo f s t) (hf : MapsTo f u v) :
    MapsTo (subMap f hs) (piece s u) (piece t v) :=
  fun _ hx => hf hx

lemma arrival_subPull (hv : HGap R i n v) (f : C(X,T))
    (hs : MapsTo f s t) (hf : MapsTo f u v)
    (x : subH R t n) :
    hu.arrival s (subPull R f hs n x) =
      pullH R (subMap _ (maps_piece f hs hf)) i (hv.arrival t x) := by
  apply (hu.δ_bijective (atPiece s u)).1
  rw [δ_arrival, ← relPullH_δH R (atPiece s u) (atPiece t v) (subMap f hf)
    (subMap _ (maps_piece f hs hf)) rfl, δ_arrival hv]
  erw [res, res, subPull_def, relPullH_comp_apply, relPullH_comp_apply]
  rfl

end HGap

end

namespace VanPacket

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  (F : VanPacket X P) {a b : F.good} {R : Type} [Ring R] {i n : ℤ}
  (h : HGap R i n F.marked) (p : Path a b)

abbrev core (a : F.good) := HGap.piece (F.Y a) F.marked

lemma route_core : MapsTo (F.route p) (F.core b) (F.core a) :=
  fun _ => (F.route_mem p _).mpr

lemma arrival_tr (x : F.E R n a) :
    h.arrival _ (F.tr R n (.mk p) x) =
      pullH R (subMap _ (F.route_core p)) i (h.arrival _ x) := by
  let V : Set (X × I) := Prod.fst ⁻¹' F.marked
  let e : V ≃ₜ F.marked × I := {
    toFun := fun x => (⟨x.1.1,x.2⟩, x.1.2)
    invFun := fun x => ⟨(x.1,x.2), x.1.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  have := (Collapses.interval 0).contractibleSpace
  have hv : HGap R i n V :=
    h.transfer (subMap .fst (mapsTo_preimage _ _)) (fun j =>
      (pullH_bijective_triv R _ e (fun _ => rfl) j).2)
  obtain ⟨x,rfl⟩ := F.surjective_initial R n p x
  have m (t : I) : MapsTo (put X t) F.marked V := fun _ hx => hx
  rw [tr_initial,terminal,initial,ev,ev,h.arrival_subPull hv _ _ (m 1),
    h.arrival_subPull hv _ _ (m 0),← pullH_comp_apply]
  refine DFunLike.congr_fun (pullH_eq_of_homotopic R ?_ i) _
  exact ⟨{
    toFun := fun z => ⟨(F.back p).slide (z.1,F.atFiber _ 1 p.target z.2.1),
      ((F.back p).mem ..).mpr z.2.2⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun _ => Subtype.ext ((F.back p).zero _)
    map_one_left := fun _ => Subtype.ext ((F.back p).one _)
  }⟩

end VanPacket

end OAI.NumberTheory.Transcendence.MumfordTate.M
