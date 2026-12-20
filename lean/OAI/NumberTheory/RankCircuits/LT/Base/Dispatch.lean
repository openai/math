module
public import OAI.NumberTheory.RankCircuits.LT.Base.Ade

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
namespace Ade

lemma compact_late {s : Set (Ade K)} (h : IsCompact s) :
    ∀ᶠ r in cofinite, ∀ x ∈ s, x r ∈ B.int K r := by
  have hp : ∀ᶠ xr in 𝓝ˢ s ×ˢ cofinite, xr.1 xr.2 ∈ B.int K xr.2 :=
    h.mem_nhdsSet_prod_of_forall (fun x _ => (tendsto.mp (tendsto_id (x:=𝓝 x))).2)
  obtain ⟨u,hu,t,ht,hut⟩ := mem_prod_iff.mp hp
  exact mem_of_superset ht fun r hr x hx => hut (a:=(x,r)) ⟨subset_of_mem_nhdsSet hu hx,hr⟩

lemma precompact {s : Set (Ade K)}
    (h : ∀ r, IsCompact (closure (get r '' s)))
    (he : ∀ᶠ r in cofinite, ∀ x ∈ s, x r ∈ B.int K r) :
    IsCompact (closure s) := by
  have hp := compact_box _ h (by
    rw [cofinite_row] at he ⊢
    exact he.mono fun p hp => closure_minimal (Set.image_subset_iff.mpr hp)
      B.int_compact.isClosed)
  exact hp.of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx _ => subset_closure ⟨x,hx,rfl⟩) hp.isClosed)
def send (r : Row) : B K r →ₙ+* Ade K where
  toFun x := mk (Pi.single r x)
    ((eventually_cofinite_ne r).mono fun _ h => by rw [Pi.single_eq_of_ne h]; exact zero_mem _)
  map_zero' := ext (by simp)
  map_add' _ _ := ext (by simp [Pi.single_add])
  map_mul' _ _ := ext (by simp [Pi.single_mul])

private lemma send_eq (x : B K r) (q : Row) :
    send r x q = Pi.single r x q := mk_apply _ _ _

@[simp] lemma send_apply (x : B K r) : send r x r = x := by simp [send_eq]
lemma send_apply_of_ne {q : Row} (h : q ≠ r) (x : B K r) :
    send r x q = 0 := by rw [send_eq, Pi.single_eq_of_ne h]

def post (r : Row) : B K r →* Ade K where
  toFun x := mk (Pi.mulSingle r x)
    ((eventually_cofinite_ne r).mono fun _ h => by rw [Pi.mulSingle_eq_of_ne h]; exact one_mem _)
  map_one' := ext (by simp)
  map_mul' _ _ := ext (by simp [Pi.mulSingle_mul])

private lemma post_eq' (x : B K r) (q : Row) :
    post r x q = Pi.mulSingle r x q := by simp [post]

@[simp] lemma post_apply (x : B K r) : post r x r = x := by simp [post_eq']
lemma post_apply_of_ne {q : Row} (h : q ≠ r) (x : B K r) :
    post r x q = 1 := by rw [post_eq', Pi.mulSingle_eq_of_ne h]

@[fun_prop] lemma continuous_send (r : Row) : Continuous (send r (K:=K)) := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto.mpr ⟨fun q => ?_, ?_⟩
  · by_cases h : q = r
    · subst q; simp only [send_apply]; exact tendsto_id
    simp [send_apply_of_ne h]
  · filter_upwards [tendsto_snd.eventually (eventually_cofinite_ne r)] with i h
    rw [send_apply_of_ne h]
    exact zero_mem _

lemma post_eq (x : B K r) : post r x = send r x + 1 - send r 1 := by
  refine ext fun q => ?_
  by_cases h : q = r
  · subst q; simp
  · simp [post_apply_of_ne h, send_apply_of_ne h]

@[fun_prop] lemma continuous_post (r : Row) : Continuous (post r (K:=K)) := by
  rw [show (post r : B K r → Ade K) = _ from funext post_eq]
  fun_prop

end Ade

structure Place (K : Type) [Field K] [NumberField K] where
  row : Row
  spot : Spot K row

abbrev Spot.place (v : Spot K r) : Place K := ⟨r,v⟩

namespace Place

variable (v : Place K)
abbrev F := v.spot.F
abbrev deg := v.spot.deg
abbrev int := v.spot.int

@[expose] def under (f : K →+* L) (w : Place L) : Place K :=
  (w.spot.under f).place

@[expose] def read : Ade K →+* v.F := v.spot.read.comp (Ade.get v.row)
@[expose] def send : v.F →ₙ+* Ade K := (Ade.send v.row).comp v.spot.send
@[expose] def post : v.F →* Ade K := (Ade.post v.row).comp v.spot.post

lemma read_def (x : Ade K) : v.read x = v.spot.read (x v.row) := by rfl
lemma send_def (x : v.F) : v.send x = Ade.send v.row (v.spot.send x) := by rfl
lemma post_def (x : v.F) : v.post x = Ade.post v.row (v.spot.post x) := by rfl

@[fun_prop] lemma continuous_read : Continuous v.read :=
  v.spot.continuous_read.comp (Ade.continuous_get _)
@[fun_prop] lemma continuous_send : Continuous v.send :=
  (Ade.continuous_send _).comp v.spot.continuous_send
@[fun_prop] lemma continuous_post : Continuous v.post :=
  (Ade.continuous_post _).comp v.spot.continuous_post

@[simp] lemma read_send (x : v.F) : v.read (v.send x) = x := by simp [read_def, send_def]
@[simp] lemma read_post (x : v.F) : v.read (v.post x) = x := by simp [read_def, post_def]

@[simp] lemma read_diag (x : K) : v.read (Ade.diag x) = v.spot.diag x := by simp [read_def]

variable {v}
lemma read_send_of_ne {w : Place K} (h : w ≠ v) (x : v.F) : w.read (v.send x) = 0 := by
  rcases v with ⟨r,v⟩
  rcases w with ⟨s,w⟩
  change w.read (Ade.send r (v.send x) s) = 0
  by_cases e : s = r
  · subst s
    rw [Ade.send_apply]
    exact Spot.read_send_of_ne (by simpa using h) _
  rw [Ade.send_apply_of_ne e, map_zero]
lemma read_post_of_ne {w : Place K} (h : w ≠ v) (x : v.F) : w.read (v.post x) = 1 := by
  rcases v with ⟨r,v⟩
  rcases w with ⟨s,w⟩
  change w.read (Ade.post r (v.post x) s) = 1
  by_cases e : s = r
  · subst s
    rw [Ade.post_apply]
    exact Spot.read_post_of_ne (by simpa using h) _
  rw [Ade.post_apply_of_ne e, map_one]

@[simp] lemma row_place (v : Spot K r) : v.place.row = r := rfl
@[simp] lemma spot_place (v : Spot K r) : v.place.spot = v := rfl
@[simp] lemma spot_eta (v : Place K) : v.spot.place = v := rfl

def equiv : Place K ≃ (Σ r, Spot K r) where
  toFun v := ⟨v.row,v.spot⟩
  invFun s := s.2.place
  left_inv _ := rfl
  right_inv _ := rfl

instance : Countable (Place K) := equiv.injective.countable

lemma cofinite_iff {P : Place K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ r in cofinite, ∀ v : Spot K r, P v.place := by
  rw [eventually_cofinite, eventually_cofinite]
  constructor
  · intro h
    refine (h.image row).subset ?_
    intro r hr
    obtain ⟨v,hv⟩ := not_forall.mp hr
    exact ⟨v.place,hv,rfl⟩
  · intro h
    refine (h.biUnion (fun r _ => Set.finite_range (Spot.place (K:=K) (r:=r)))).subset ?_
    intro v hv
    refine Set.mem_biUnion (show v.row ∈ _ from fun h => hv (h v.spot)) ?_
    exact ⟨v.spot,rfl⟩

end Place

namespace Ade
lemma late_place (x : Ade K) : ∀ᶠ v : Place K in cofinite, v.read x ∈ v.int :=
  Place.cofinite_iff.mpr (x.late.mono fun _ => B.int_iff.mp)
lemma ext_place {x y : Ade K} (h : ∀ v : Place K, v.read x = v.read y) : x = y :=
  ext fun _ => B.ext_spot (fun v => h v.place)

lemma mk_place (x : ∀ v : Place K, v.F) (h : ∀ᶠ v in cofinite, x v ∈ v.int) :
    ∃ y : Ade K, ∀ v, v.read y = x v := by
  choose X hX using fun r => B.spot_surjective (r:=r) (fun v => x v.place)
  refine ⟨mk X ((Place.cofinite_iff.mp h).mono fun r hr =>
    B.int_iff.mpr fun v => by rw [hX]; exact hr v), fun v => ?_⟩
  rw [Place.read_def, mk_apply, hX]

lemma compact_late_place {s : Set (Ade K)} (h : IsCompact s) :
    ∀ᶠ v : Place K in cofinite, ∀ x ∈ s, v.read x ∈ v.int :=
  Place.cofinite_iff.mpr ((compact_late h).mono fun _ h v x hx => B.int_iff.mp (h x hx) v)

lemma _root_.OAI.NumberTheory.RankCircuits.LT.Place.prod_cofinite_iff {ι : Type*} {l : Filter ι} {P : ι × Place K → Prop} :
    (∀ᶠ iv in l ×ˢ cofinite, P iv) ↔
      ∀ᶠ ir in l ×ˢ cofinite, ∀ v : Spot K ir.2, P (ir.1,v.place) := by
  rw [eventually_prod_iff, eventually_prod_iff]
  constructor
  · rintro ⟨_,hi,_,hv,hp⟩
    exact ⟨_, hi, _, Place.cofinite_iff.mp hv, fun {_} a {_} b v => hp a (b v)⟩
  · rintro ⟨_,hi,q,hr,hp⟩
    exact ⟨_, hi, fun v => q v.row, Place.cofinite_iff.mpr (hr.mono fun _ h _ => h),
      fun {_} a {v} b => hp a b v.spot⟩

lemma tendsto_place {ι : Type*} {l : Filter ι} {x : Ade K} {f : ι → Ade K} :
    Tendsto f l (𝓝 x) ↔
      (∀ v : Place K, Tendsto (fun i => v.read (f i)) l (𝓝 (v.read x))) ∧
      ∀ᶠ iv : ι × Place K in l ×ˢ cofinite, iv.2.read (f iv.1) ∈ iv.2.int := by
  rw [tendsto, Place.prod_cofinite_iff]
  simp only [B.tendsto_spot, B.int_iff]
  exact and_congr_left' ⟨fun h v => h _ v.spot, fun h _ v => h v.place⟩

lemma compact_place_box (s : ∀ v : Place K, Set v.F) (hs : ∀ v, IsCompact (s v))
    (he : ∀ᶠ v in cofinite, ∀ x ∈ s v, x ∈ v.int) :
    IsCompact {x : Ade K | ∀ v : Place K, v.read x ∈ s v} := by
  have hc (v) : CompactSpace (s v) := isCompact_iff_compactSpace.mp (hs v)
  choose f hf using fun x : ∀ v, s v =>
    mk_place (fun v => x v) (he.mono fun v h => h _ (x v).property)
  have hh : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun x => tendsto_place.mpr ?_
    simp only [hf]
    exact ⟨fun v => (continuous_subtype_val.comp (continuous_apply v)).tendsto x,
      (tendsto_snd.eventually he).mono fun iv h => h _ (iv.1 iv.2).property⟩
  convert! isCompact_range hh
  ext x
  exact ⟨fun h => ⟨fun v => ⟨_, h v⟩, ext_place (fun v => hf _ v)⟩,
    by rintro ⟨z,rfl⟩ v; rw [hf]; exact (z v).property⟩

lemma open_place_box (s : ∀ v : Place K, Set v.F) (hs : ∀ v, IsOpen (s v))
    (he : ∀ᶠ v in cofinite, ∀ x ∈ v.int, x ∈ s v) :
    IsOpen {x : Ade K | ∀ v : Place K, v.read x ∈ s v} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨h,hf⟩ := tendsto_place.mp (tendsto_id (x:=𝓝 x))
  exact eventually_all_cofinite (l:=𝓝 x) (P:=fun x (v:Place K) => v.read x ∈ s v)
    (fun v => h v ((hs v).mem_nhds (hx v)))
    ((hf.and (tendsto_snd.eventually he)).mono fun _ h => h.2 _ h.1)

lemma precompact_place {s : Set (Ade K)}
    (h : ∀ v : Place K, IsCompact (closure (v.read '' s)))
    (he : ∀ᶠ v : Place K in cofinite, ∀ x ∈ s, v.read x ∈ v.int) :
    IsCompact (closure s) := by
  have hp := compact_place_box _ h (by
    rw [Place.cofinite_iff, cofinite_row] at he ⊢
    exact he.mono fun p h v => closure_minimal (Set.image_subset_iff.mpr (h v))
      v.int_compact.isClosed)
  exact hp.of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx _ => subset_closure ⟨x,hx,rfl⟩) hp.isClosed)
