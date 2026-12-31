module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Sticker
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Watcher.Voyage
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Watcher.Departure
public import OAI.NumberTheory.Langlands.LatticeModifications.Tariff

/-!
# Sky residence of bill poles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign
open Filter Set Sampling Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {B : Type} [Fintype B] [DecidableEq B]
  {I : Type*} {U : UFrame I}
  {Q : Shape (l.roster B)} {C : Scene Q l.field}

variable {r : Station I l y} {a : Badges} {v : Viewport U}
  {w : Watcher r.v Q} {hv : w.view.Views a.slots}
  {N : Layout l y a.slots}
  {D : Type} {L : Landing l B D} {δ : ℝ}


namespace Watcher

/-- Conditions allowing control of stand centers in the limiting scene. -/
structure Sailing (r : Station I l y) (a : Badges) (v : Viewport U)
    (w : Watcher r.v Q) (C : Scene Q l.field)
    (N : Layout l y a.slots) (δ : ℝ) : Prop where
  valid : r.Valid U a
  sees : w.view.Sees r.v0 C
  active : N.Active r.v0.tariff U r.v
  positive : 0 < δ
  thick : ∀ᶠ i in U.f, δ ≤ v.width i

namespace Sailing
variable (sa : w.Sailing r a v C N δ)
include sa

lemma steady (y : C.Strings) {t} (tp : 0 < t) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ i in U.f, ∀ x,
      w.strings hv i x = w.launch y i →
        x.Anchored t n ∧ ∀ z s, ((x.pair z).string s).Bounded n := by
  obtain ⟨D₀,_,dep⟩ := w.depart hv sa.valid.v sa.valid.legal sa.sees t tp
  filter_upwards [dep y] with n h
  filter_upwards [h,w.launch_cross hv sa.valid.v sa.sees D₀] with i h launch x e
  apply h
  rw [e]
  exact (launch _).symm

variable {b : Bill C.Strings D (Poster l B)}
omit sa in
lemma labels (hon : L.Honest b.toPacket) :
    ∀ᶠ n in atTop, ∀ d ∈ b.sel, ∀ i, L.label d i ∈ S.levels n := by
  obtain ⟨_,K,c,maps⟩ := hon.bounded
  have : ∀ᶠ n in atTop, ∀ i : B, (fun x => x i) '' K ⊆ S.levels n := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨j,h⟩ := S.levels.exists_superset_of_isCompact (c.image (continuous_apply i))
    exact (eventually_ge_atTop j).mono fun _ le => h.trans (S.levels.subset le)
  exact this.mono fun _ h _ d i => h i ⟨_,maps d,rfl⟩

variable (hon : L.Honest b.toPacket) (prime : L.Prime b.toPacket)
  {R : ℝ} (rp : 0 < R) {x} (hx : x ∈ (w.stand hv N b).sky r a v (R • 1))
include hon prime rp hx

lemma resident :
    ∃ n, ∀ᶠ z in x.f, r.Allows a n z.1 z.2 ∧ z.2.Anchored (δ * R) n ∧
      ∃ d ∈ b.sel, L.label d = w.label hv z.1 z.2 ∧
        w.back hv C z.1 z.2 ∈ C.ball b.x (δ * R) := by
  have tp := mul_pos sa.positive rp
  obtain ⟨n,warm,lab⟩ := ((sa.steady (hv := hv) b.x tp).and (labels hon)).exists
  have cross := w.launch_through hv sa.valid.v sa.sees (δ * R)
  have back := w.back_cross hv sa.valid.v sa.sees (δ * R)
  use n
  change ∀ᶠ z in x.f, z ∈ (w.stand hv N b).jobs r a v.width (R • 1) at hx
  filter_upwards [hx,
    x.tendsto.eventually (sa.active.ready.and (sa.thick.and (warm.and (cross.and back))))]
    with z job props
  obtain ⟨inside,visit⟩ := job
  obtain ⟨ready,thick,steady,launch,returning⟩ := props

  have through : z.2 ∈ (w.stand hv N b).zone z.1 (fun _ => δ * R) := by
    refine (w.stand ..).zone_anti z.1 (fun i => ?_) visit
    simpa using mul_le_mul_of_nonneg_right thick rp.le
  unfold stand at through
  obtain ⟨near,d,hd,label⟩ := ready.bill_of_zone prime tp through
  obtain ⟨root,e,together⟩ := ready.root_synch hv w.sees (w.launch b.x) b.foot
  have synch := together _ tp _ through
  obtain ⟨anchored,bounds⟩ := steady _ e
  refine ⟨⟨?_,inside⟩, fun _ _ => (synch _ _).anchor_iff.mp (anchored ..),d,hd,label,?_⟩
  · intro k
    refine ⟨?_, fun _ => ((synch _ _).bounded_iff tp).mp (bounds ..)⟩
    obtain ⟨i,rfl⟩ := hv.index.surjective k
    have el := lab d hd i
    rw [label] at el
    exact el
  · exact (((launch _ _).mpr near).trans (returning _)).near


lemma below {s} (le : s ≤ δ * R) : x ∈ r.Below U a s :=
  let ⟨_,r⟩ := sa.resident hon prime rp hx
  mem_iUnion.mpr ⟨_,r.mono fun _ h => ⟨h.1,h.2.1.mono le le_rfl⟩⟩

lemma abroad : x ∈ r.Abroad U a :=
  let ⟨_,r⟩ := sa.resident hon prime rp hx
  mem_iUnion.mpr ⟨_,r.mono fun _ h => h.1⟩

lemma moored :
    ∃ n, ∀ᶠ z in x.f, ∃ d ∈ b.sel, ∃ y ∈ C.ball b.x (δ * R),
      (w.roll r a hv C L .ord).repr n z.1 z.2 d y := by
  obtain ⟨n,g⟩ := sa.resident hon prime rp hx
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (mul_pos sa.positive rp)
  have le : ((↑(max n k):ℝ)+1)⁻¹ ≤ δ * R :=
    le_trans (by rw [one_div]; gcongr; exact le_max_right ..) hk.le
  refine ⟨max n k, g.mono fun _ h => ?_⟩
  obtain ⟨allows,anchored,_,hd,label,y⟩ := h
  exact ⟨_,hd,_,y,allows.mono (le_max_left n k),
    fun _ => anchored.mono le (le_max_left ..) _ _,hon.bounded.1 hd,label,rfl⟩

lemma country : x ∈ (w.roll r a hv C L .ord).country U :=
  let ⟨_,r⟩ := sa.moored hon prime rp hx
  mem_iUnion.mpr ⟨_,r.mono fun _ ⟨_,_,_,_,p⟩ => ⟨_,_,p⟩⟩

end Sailing
end Watcher

variable {J : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
  {G : Plaques J D}
  {b : Bill C.Strings D (Poster l B)}

lemma sticker_tests {X : Type} (h : Sticker G X)
    (lc : ∀ x, IsLocallyConstant fun z => h z x) :
    ∃ tests : X → Finset (Set D), (∀ x, ∀ s ∈ tests x, s ∈ G.large) ∧
    ∀ x d e, (∀ s ∈ tests x, (d ∈ s ↔ e ∈ s)) → h.atD d x = h.atD e x := by
  classical
  refine ⟨fun x => ((lc x).range_finite).toFinset.image (fun t => {d | h.atD d x = t}), ?_, ?_⟩
  · intro x s m
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp m
    exact G.diagram_preimage_mem ((lc x).isClopen_fiber t)
  · intro x d e together
    exact (together _ (Finset.mem_image_of_mem _
      ((lc x).range_finite.mem_toFinset.mpr (mem_range_self (G.diagram e))))).mpr rfl

namespace Watcher.Sailing

variable (sa : w.Sailing r a v C N δ)
include sa

variable {A : Type*} [Preorder A] {P : Surface (U.Sky (r.poses a)) A}

lemma lives (hon : L.Honest b.toPacket) (prime : L.Prime b.toPacket)
    {h : Sticker G C.Strings} {c} (plat : h.Plateau C.ball c)
    {t : A} (paid : (w.roll r a hv C L .ord).Strikes P t h.atD)
    {k : ℝ} (low : ∀ d ∈ b.sel, k ≤ max (h.atD d b.x) 0)
    {R : ℝ} (rp : 0 < R) (large : c ≤ δ * R) :
    P.Covers t ((w.stand hv N b).sky r a v (R • 1)) (fun _ => k) := by
  rcases le_or_gt k 0 with np|pos
  · exact P.covers_free (fun _ _ => np)
  intro x hx
  obtain ⟨n,g⟩ := sa.moored hon prime rp hx
  apply paid n k x
  refine mem_of_superset g ?_
  rintro _ ⟨d,hd,y,close,here⟩
  refine ⟨d,y,here,?_⟩
  have le := (le_max_iff.mp (low d hd)).resolve_right pos.not_ge
  unfold Sticker.atD
  rwa [plat _ _ _ (Scene.Near.mono close (Shape.Depths.const_mono large))]

end Watcher.Sailing
end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
