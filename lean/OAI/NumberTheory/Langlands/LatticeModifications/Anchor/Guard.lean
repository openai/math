module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Card
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.LatticeModificationsWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Still
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.DayRadio
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic
import OAI.NumberTheory.Langlands.Jordan.Subdivision

/-!
# Guarding a compact set of labels

A sketch is a finite set of targets, good through some common margin,
with a required precision H.

Stalls guard the sketch (for a compact set of labels and a set of offsets)
if for every label and offset there is a stall whose port contains the
requested label pair up to blur and simultaneous remarking, such that
its center upon undoing the remark is close enough to the target.

On compact sets a guard can be arranged using requests. A single request
covers a neighborhood, robust against both choice of the serving stall
and center errors. Uses the uniformity of small shifts through H over
the whole reduction ball even across moving tags.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}

namespace Anchor

open Topology.Langlands
open Filter
variable {a : S.QuakeShape}

open MGL FieldSetup Tags.String _root_.Topology

variable {b : Banner l a} {n : Bower l a} {Ω : Plaque S}
  {v : I → Venue l (fun _ => a)} {ι : Type}
variable {m : Mode n}


structure Sketch (m : Mode n) where
  H : ℝ
  pos : 0 < H
  δ : ℝ
  margin : 0 < δ
  list : Finset (Target l a)
  good : ∀ t ∈ list, m.Good H δ t

namespace Sketch

def Sees (r : Sketch m) (s : ι → b.Stall v) (i : I)
    (t : Target l a) (e : AutoSpace S.n F) (g : Offset S.n F) : Prop :=
  ∃ k y, y ∈ (s k).c i ∧
  ∃ u ∈ (s k).port.U, u*g ∈ (s k).port.V ∧
  ∃ j h, e = l.view (s k).port.d (u,j,h) ∧
    Synch r.H (t ((v i).tag b.x)) (((v i).quake b.x).shift j⁻¹ y)

def Guard (r : Sketch m) (U : UFrame I)
    (C : Set (AutoSpace S.n F)) (W : Set (Offset S.n F)) (s : ι → b.Stall v) : Prop :=
  ∀ᶠ i in U.f, ∀ t ∈ r.list, ∀ e ∈ C, ∀ g ∈ W, r.Sees s i t e g

variable {r : Sketch m} {U : UFrame I}
  {C C' : Set (AutoSpace S.n F)} {W W' : Set (Offset S.n F)}
  {s : ι → b.Stall v}

lemma Guard.mono (h : r.Guard U C W s) (hC : C' ⊆ C) (hW : W' ⊆ W) :
    r.Guard U C' W' s :=
  Filter.Eventually.mono h fun _ ok t ht e he g hg => ok t ht e (hC he) g (hW hg)

lemma Guard.augment {κ : Type} {w : κ → b.Stall v} (h : r.Guard U C W s)
    (h' : r.Guard U (C' \ C) W w) :
    r.Guard U C' W (Sum.elim s w) := by
  unfold Guard at *
  filter_upwards [h,h'] with i hi hi'
  intro t ht e he g hg
  by_cases mem : e ∈ C
  · obtain ⟨k,hk⟩ := hi t ht e mem g hg
    exact ⟨.inl k,hk⟩
  · obtain ⟨k,hk⟩ := hi' t ht e ⟨he,mem⟩ g hg
    exact ⟨.inr k,hk⟩

def Quiet (r : Sketch m) (K : Subgroup l.J) : Prop :=
  ∀ j ∈ K, ∀ t ∈ r.list, ∀ z, m.OK r.H z → ∀ y : Banner.Days l a z,
    Synch r.H (t z) y →
    Synch r.H (t z) ((⟨a,z⟩ : l.Quake).shift j⁻¹ y)

lemma exists_quiet [HaveLocale] (r : Sketch m) :
    ∃ K, IsCO K ∧ r.Quiet K := by
  obtain ⟨d,pd,md,δ,H⟩ : ∃ d > 0, d ≤ m.d ∧ d ≤ r.δ ∧ d ≤ r.H :=
    ⟨_,lt_min m.pos (lt_min r.margin r.pos), min_le_left ..,
      (min_le_right ..).trans (min_le_left ..), (min_le_right ..).trans (min_le_right ..)⟩
  obtain ⟨K,hK,sub⟩ := exists_isCO_le
    (Filter.eventually_iff.mp ((l.dawn a).still n.ref pd r.H))
  refine ⟨K,hK,?_⟩
  intro j hj t ht z hz y hy
  exact hy.trans (sub (K.inv_mem hj) z (hz.1.mono md) y
    ((((r.good t ht).through hz).mono δ).trans (hy.mono H)))

end Sketch

namespace Banner

open Set

variable (b) [HaveLocale]

lemma local_injective {K : Subgroup l.J} (hK : IsCompact (K : Set l.J)) {C : Set (AutoSpace S.n F)} (hC : IsCompact C) (g : Offset S.n F) :
    ∃ U ∈ 𝓝 g, ∀ d ∈ C, ∀ P : Plaque S, closure (P : Set _) ⊆ U →
      InjOn (l.view d) (closure (P : Set _) ×ˢ ((K : Set l.J) ×ˢ univ)) := by
  let := l.action
  have ok := l.geometry_OK
  let v : l.Window := (g,1,1)
  obtain ⟨U,hU,inj⟩ := ok.uniform_reads hK
    (hC.image (ok.continuous_move v))
  have hv : (fun x => g⁻¹ * x) ⁻¹' U ∈ 𝓝 g :=
    (continuous_const.mul continuous_id').continuousAt.preimage_mem_nhds
      (by simpa using hU)
  refine ⟨_,hv,?_⟩
  intro d hd P hP
  have m (x : l.Window) (hx : x.1 ∈ closure (P : Set _)) (hy : x.2.1 ∈ K) :
      v⁻¹ * x ∈ U ×ˢ ((K : Set l.J) ×ˢ univ) :=
    ⟨hP hx, by simpa [v] using hy, trivial⟩
  rintro x ⟨hx,hx',-⟩ y ⟨hy,hy',-⟩ eq
  apply mul_left_cancel (a := v⁻¹)
  apply inj _ ⟨d,hd,rfl⟩ (m x hx hx') (m y hy hy')
  simpa [ok.act] using eq

/-- Reads for all sufficiently tight masks, uniformly on compact sets of labels. -/
lemma local_reads {C : Set (AutoSpace S.n F)} (hC : IsCompact C) (g : Offset S.n F) :
    ∃ U ∈ 𝓝 g, ∀ d ∈ C, ∀ P : Plaque S, closure (P : Set _) ⊆ U →
      Blot.Reads ⟨b.w,P,d⟩ b.root :=
  local_injective (l.dayK_isCO b.root).isCompact hC g

lemma local_mask {C : Set (AutoSpace S.n F)} (hC : IsCompact C)
    {g : Offset S.n F} {U : Set _} (hU : U ∈ 𝓝 g) :
    ∃ P Q : Plaque S, (P : Set _) ∈ 𝓝 g ∧
      closure (P : Set _) ⊆ interior (Q : Set (Offset S.n F)) ∧
      closure (P : Set _) ⊆ U ∧
      ∀ d ∈ C, Blot.Reads ⟨b.w,Q,d⟩ b.root := by
  obtain ⟨V,hV,h⟩ := b.local_reads hC g
  obtain ⟨Q,o,q,s⟩ := Jordan.exists_open (Offset.Haar S.n F S.b) (inter_mem hU hV)
  obtain ⟨P,op,p,t⟩ := Jordan.exists_open (Offset.Haar S.n F S.b) (o.mem_nhds q)
  exact ⟨P,Q,op.mem_nhds p, by simpa [o.interior_eq] using t,
    fun _ hz => (s (subset_closure (t hz))).1,
    fun d hd => h d hd Q (fun _ hz => (s hz).2)⟩

end Banner

open Set

variable [HaveLocale]

omit [HaveLocale] in
lemma rectangle {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : X × Y → Z) (cf : Continuous f) (x : X) (y : Y)
    (W : Set Z) (h : W ∈ 𝓝 (f (x,y))) :
    ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, MapsTo f (U ×ˢ V) W := by
  have m : f ⁻¹' W ∈ 𝓝 (x,y) := cf.continuousAt.preimage_mem_nhds h
  rw [nhds_prod_eq] at m
  exact Filter.mem_prod_iff.mp m

lemma angle {K : Subgroup l.J} (hK : IsCO K) (e : AutoSpace S.n F)
    {W : Set (Offset S.n F)} (hW : W ∈ 𝓝 1) :
    ∃ U ∈ 𝓝 e, ∀ d ∈ U, ∀ d' ∈ U, ∃ u ∈ W, ∃ j ∈ K, ∃ v,
      d' = l.view d (u,j,v) := by
  obtain ⟨A,hA,B,hB,m⟩ := rectangle (fun x => x.1⁻¹ * x.2)
    (continuous_fst.inv.mul continuous_snd) 1 1 W (by simpa)
  let := l.action
  have ok := l.geometry_OK
  have h : (A ∩ B) ×ˢ ((K : Set l.J) ×ˢ univ) ∈ 𝓝 (1 : l.Window) :=
    prod_mem_nhds (inter_mem hA hB) (prod_mem_nhds hK.mem_nhds univ_mem)
  have g := (ok.openMap e).image_mem_nhds h
  rw [ok.view_one] at g
  refine ⟨_,g,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact ⟨_, m (show (x.1,y.1) ∈ _ from ⟨hx.1.1,hy.1.2⟩), _,
    K.mul_mem (K.inv_mem hx.2.1) hy.2.1, (x⁻¹ * y).2.2,
    by
      change _ = l.geometry.view _ (x⁻¹ * y)
      rw [ok.act, mul_inv_cancel_left]⟩

private def Lights (K : Subgroup l.J) (q : Request b Ω) (x : AutoSpace S.n F × Offset S.n F) :=
  ∀ d ∈ q.origins, ∃ u ∈ q.U, u*x.2 ∈ q.V ∧ ∃ j ∈ K, ∃ h, x.1 = l.view d (u,j,h)

def Request.Room (q : Request b Ω) (G : Finset (Subgroup l.J)) : Prop :=
  ∀ K ∈ G, ∀ d ∈ q.origins, Portico.Clear l K (q.port d)

private lemma injective {G : Finset (Subgroup l.J)} (hG : ∀ K ∈ G, IsCompact (K : Set l.J))
    {C : Set (AutoSpace S.n F)} (hC : IsCompact C) (g : Offset S.n F) :
    ∃ U ∈ 𝓝 g, ∀ K ∈ G, ∀ d ∈ C, ∀ P : Plaque S, closure (P : Set _) ⊆ U →
      InjOn (l.view d) (closure (P : Set _) ×ˢ ((K : Set l.J) ×ˢ univ)) := by
  choose U h hit using fun k : G => Banner.local_injective (hG _ k.2) hC g
  refine ⟨⋂ k, U k, iInter_mem.mpr h, fun K hk d hd P hP =>
    hit ⟨K,hk⟩ d hd P (hP.trans (iInter_subset _ _))⟩

private lemma lights_local {A : Finset (Subgroup l.J)}
    (hA : ∀ K ∈ A, IsCompact (K : Set l.J)) (b : Banner l a) (t : Target l a) {K : Subgroup l.J} (hK : IsCO K)
    (e : AutoSpace S.n F) {g : Offset S.n F} (hg : g ∈ interior (Ω : Set (Offset S.n F))) :
    ∃ q : Request b Ω, (q.target = t ∧ q.Room A) ∧ ∀ᶠ x in 𝓝 (e,g), Lights K q x := by
  obtain ⟨C,c,mem⟩ := exists_compact_mem_nhds e
  obtain ⟨U,u,V,v,sub⟩ := rectangle (fun x => x.1⁻¹*x.2)
    (continuous_fst.inv.mul continuous_snd) 1 g (interior (Ω : Set (Offset S.n F)))
    (isOpen_interior.mem_nhds (by simpa using hg))
  obtain ⟨E,re,clearP⟩ := injective hA c 1
  obtain ⟨Y,ry,clearQ⟩ := injective hA c g
  obtain ⟨P,P',p,su,pU,rP⟩ := b.local_mask c (inter_mem u re)
  obtain ⟨Q,Q',q,sv,qV,rQ⟩ := b.local_mask c (inter_mem v ry)
  obtain ⟨W,w,T,ht,toQ⟩ := rectangle (fun x => x.1*x.2)
    (continuous_fst.mul continuous_snd) 1 g (Q : Set _) (by simpa)
  obtain ⟨N,hn,r⟩ := angle hK e (inter_mem w p)
  obtain ⟨D,Dsub,o,eD⟩ := mem_nhds_iff.mp (inter_mem mem hn)
  have reads (d) (hd : d ∈ D) : b.Reads ⟨d,P',Q'⟩ :=
    ⟨rP d (Dsub hd).1,rQ d (Dsub hd).1⟩
  let req : Request b Ω :=
    { origins := D
      U := P
      V := Q
      isOpen := o
      nonempty := ⟨e,eD⟩
      reads d hd := (reads d hd).sub ⟨rfl,
        fun _ hx => interior_subset (su (subset_closure hx)),
        fun _ hx => interior_subset (sv (subset_closure hx))⟩
      thick d hd := ⟨P',Q',reads d hd,su,sv⟩
      inside _ _ u hu v hv := sub (show (u,v) ∈ _ from ⟨(pU hu).1, (qV hv).1⟩)
      target := t }
  refine ⟨req,⟨rfl, fun K hk d hd =>
    ⟨clearP K hk d (Dsub hd).1 _ (fun _ h => (pU h).2),
     clearQ K hk d (Dsub hd).1 _ (fun _ h => (qV h).2)⟩⟩,?_⟩
  filter_upwards [prod_mem_nhds hn ht] with x hx
  intro d hd
  obtain ⟨u,hu,h⟩ := r d (Dsub hd).2 x.1 hx.1
  exact ⟨u,hu.2,toQ (show (u,x.2) ∈ _ from ⟨hu.1,hx.2⟩), h⟩

namespace Sketch

variable (r : Sketch m) (b) {C : Set (AutoSpace S.n F)} {W : Set (Offset S.n F)}

/-- Requests that guard all labels and offsets in the given compact sets.
The latter set must be in the interior of the mask for which ports are requested. -/
lemma spacious {A : Finset (Subgroup l.J)}
    (hA : ∀ K ∈ A, IsCompact (K : Set l.J)) (hC : IsCompact C) (hW : IsCompact W)
    (sub : W ⊆ interior (Ω : Set (Offset S.n F))) :
    ∃ reqs : Finset (Request b Ω),
      (∀ q ∈ reqs, m.Good r.H r.δ q.target) ∧
      (∀ q ∈ reqs, q.Room A) ∧
      ∀ {I} {U : UFrame I} {v : I → Venue l (fun _ => a)},
      b.Timed m r.H U v →
      ∀ {ι} [Finite ι] {s : ι → b.Stall v},
        (∀ q ∈ reqs, q.Served U r.H s) → r.Guard U C W s := by
  classical
  obtain ⟨K,hK,quiet⟩ := r.exists_quiet
  have one (t : Target l a) :
      ∃ ww : Finset (Request b Ω), (∀ q ∈ ww, q.target = t ∧ q.Room A) ∧
      ∀ x ∈ C ×ˢ W, ∃ q ∈ ww, Lights K q x := by
    obtain ⟨u,hu⟩ := (hC.prod hW).elim_finite_subcover
      (fun q : {q : Request b Ω // q.target = t ∧ q.Room A} => interior {x | Lights K q.val x})
      (fun _ => isOpen_interior) (by
        rintro ⟨e,g⟩ ⟨_,hg⟩
        obtain ⟨q,h,lights⟩ := lights_local hA b t hK e (sub hg)
        exact mem_iUnion.mpr ⟨⟨q,h⟩, mem_interior_iff_mem_nhds.mpr lights⟩)

    refine ⟨u.image Subtype.val,?_,?_⟩
    · intro q hq
      obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp hq
      exact j.2
    · intro x hx
      obtain ⟨j,hj,g⟩ := mem_iUnion₂.mp (hu hx)
      exact ⟨_, Finset.mem_image_of_mem _ hj, interior_subset g⟩
  choose ww all_t cover using one
  refine ⟨r.list.biUnion ww,?_,?_,?_⟩
  · intro q hq
    obtain ⟨t,ht,h⟩ := Finset.mem_biUnion.mp hq
    rw [(all_t t _ h).1]
    exact r.good t ht
  · intro q hq
    obtain ⟨t,ht,h⟩ := Finset.mem_biUnion.mp hq
    exact (all_t t _ h).2
  intro I U v tim ι _ s served
  unfold Guard
  rw [Filter.eventually_all_finset]
  intro t ht
  have reach : ∀ᶠ i in U.f, ∀ k, (s k).Reaches U r.H t →
      ∃ y ∈ (s k).c i, Synch r.H (t ((v i).tag b.x)) y :=
    eventually_all.mpr fun _ => eventually_all.mpr fun h => h
  filter_upwards [tim,reach] with i hi loc
  intro e he g hg
  obtain ⟨q,hq,h⟩ := cover t (e,g) ⟨he,hg⟩
  obtain ⟨d,hd,w⟩ := served q (Finset.mem_biUnion.mpr ⟨t,ht,hq⟩)
  obtain ⟨u,hu,hg,j,hj,v,eq⟩ := h d hd
  obtain ⟨k,thru,p,w1,w2⟩ := w u hu _ hg
  rw [(all_t t q hq).1] at thru
  obtain ⟨y,ym,through⟩ := loc k thru
  exact ⟨k,y,ym,u,w1,w2,j,v,by rw [p]; exact eq, quiet j hj t ht _ hi y through⟩

lemma requests (hC : IsCompact C) (hW : IsCompact W)
    (sub : W ⊆ interior (Ω : Set (Offset S.n F))) :
    ∃ reqs : Finset (Request b Ω),
      (∀ q ∈ reqs, m.Good r.H r.δ q.target) ∧
      ∀ {I} {U : UFrame I} {v : I → Venue l (fun _ => a)},
      b.Timed m r.H U v →
      ∀ {ι} [Finite ι] {s : ι → b.Stall v},
        (∀ q ∈ reqs, q.Served U r.H s) → r.Guard U C W s := by
  obtain ⟨D,g,-,h⟩ := r.spacious b (A := ∅) (by simp) hC hW sub
  exact ⟨D,g,h⟩

end Sketch
end Anchor
end OAI.NumberTheory.Langlands.LatticeModifications
