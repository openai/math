module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatGauge
public import OAI.NumberTheory.Langlands.LatticeModifications.FrameSpace

/-!
# Frame actions

There are commuting actions: on the underlying lattice via gauge,
and on the frame via jets.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.OAI.NumberTheory.Langlands.Witt AG

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type}
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {l m : ℕ∞}

namespace LatFr

variable (a : MatUnit n (JetRing p l R))

/-- Action on coordinates by jets. -/
def act (x : LatFr p n l R) : LatFr p n l R where
  lat := x.lat
  coord := (MatUnit.aut a).toLinearMap.comp x.coord
  bc := (IsBC.equiv _).comp x.bc

@[simp] lemma act_lat (x : LatFr p n l R) : (act a x).lat = x.lat := rfl

lemma act_coord (x : LatFr p n l R) (v : x.lat.sub) :
    (act a x).coord v = MatUnit.aut a (x.coord v) := rfl

@[simp] lemma act_one (x : LatFr p n l R) : act 1 x = x :=
  ext rfl (fun _ _ _ ↦ by erw [act_coord, map_one]; rfl)

lemma act_mul (b) (x : LatFr p n l R) :
    act (a*b) x = act a (act b x) :=
  ext rfl (fun _ _ _ ↦ by erw [act_coord, map_mul]; rfl)

lemma lower_act (h : m ≤ l) (x : LatFr p n l R) :
    lower h (act a x) = act (MatUnit.map (JetRing.lower h) a) (lower h x) :=
  ext rfl (fun v hv _ ↦ (MatUnit.aut_map (JetRing.lower h) a (x.coord ⟨v,hv⟩)).symm)

lemma existsUnique_act (x y : LatFr p n l R) (h : x.lat = y.lat) :
    ∃! a, act a x = y := by
  obtain ⟨X,c,hc⟩ := x
  obtain ⟨Y,d,hd⟩ := y
  cases h
  let e := hc.compare hd
  refine ⟨MatUnit.aut.symm e, ext rfl ?_, ?_⟩
  · intro v hv _
    erw [act_coord, MulEquiv.apply_symm_apply]
    exact hc.compare_apply hd _
  · intro a ha
    have ha' : (MatUnit.aut a).toLinearMap.comp c = d := by
      change mk X _ _ = mk X _ _ at ha
      exact eq_of_heq (LatFr.mk.inj ha).2
    apply MatUnit.aut.injective
    rw [MulEquiv.apply_symm_apply]
    apply LinearEquiv.toLinearMap_injective
    exact hc.ext (fun v ↦ (DFunLike.congr_fun ha' v).trans (hc.compare_apply hd v).symm)

variable [ZeroCast R p] [PerfectRing R p] (e : Lat.Aut p n R)

/-- Transport along a change of ghost basis. -/
def transport (x : LatFr p n l R) : LatFr p n l R where
  lat := x.lat.transport e
  coord := x.coord.comp (x.lat.transportEquiv e).symm.toLinearMap
  bc := x.bc.comp (IsBC.equiv _)

@[simp] lemma transport_lat (x : LatFr p n l R) :
    (transport e x).lat = x.lat.transport e := rfl

lemma transport_coord (x : LatFr p n l R) (v : x.lat.sub) :
    (transport e x).coord (x.lat.transportEquiv e v) = x.coord v :=
  congrArg _ ((x.lat.transportEquiv e).symm_apply_apply v)

lemma transport_eq (x y : LatFr p n l R) (hy : x.lat.transport e = y.lat)
    (h : ∀ (v : x.lat.sub) h, y.coord ⟨e v.val,h⟩ = x.coord v) :
    transport e x = y := by
  obtain ⟨Y,c,hc⟩ := y
  cases hy
  have : (transport e x).coord = c := by
    apply LinearMap.ext
    intro w
    obtain ⟨v,rfl⟩ := (x.lat.transportEquiv e).surjective w
    exact (transport_coord ..).trans (h v _).symm
  cases this; rfl

@[simp] lemma transport_one (x : LatFr p n l R) : transport 1 x = x :=
  transport_eq _ _ _ (Lat.transport_one _) (fun _ _ ↦ rfl)

lemma transport_mul (d) (x : LatFr p n l R) :
    transport (e*d) x = transport e (transport d x) :=
  transport_eq _ _ _ (Lat.transport_mul ..) (fun v _ ↦
    (transport_coord e (transport d x) (x.lat.transportEquiv d v)).trans (transport_coord d x v))

lemma transport_act (x : LatFr p n l R) :
    transport e (act a x) = act a (transport e x) := rfl

lemma lower_transport (h : m ≤ l) (x : LatFr p n l R) :
    lower h (transport e x) = transport e (lower h x) := rfl

variable (g : MatUnit n (Ghost p R))

/-- Change of ghost basis. -/
def gauge (x : LatFr p n l R) : LatFr p n l R := x.transport (MatUnit.aut g)

@[simp] lemma gauge_lat (x : LatFr p n l R) :
    (gauge g x).lat = x.lat.gauge g := rfl

@[simp] lemma gauge_one (x : LatFr p n l R) : gauge 1 x = x := by simp [gauge]

lemma gauge_mul (d) (x : LatFr p n l R) :
    gauge (g*d) x = gauge g (gauge d x) := by
  rw [gauge, map_mul, transport_mul]; rfl

variable [ZeroCast S p] [PerfectRing S p] (f : R →+* S)

omit [ZeroCast R p] [PerfectRing R p] in
lemma map_act (x : LatFr p n l R) :
    map f (act a x) = act (MatUnit.map (JetRing.map f) a) (map f x) := by
  refine map_eq _ _ _ rfl ?_
  intro v h i
  have : (map f x).coord ⟨_,h⟩ = JetRing.map f ∘ x.coord v :=
    funext fun i ↦ map_coord f x v _ i
  erw [act_coord, this, MatUnit.aut_map]; rfl

lemma map_transport (d : Lat.Aut p n S)
    (h : ∀ x, Lat.mapVec f (e x) = d (Lat.mapVec f x)) (x : LatFr p n l R) :
    map f (transport e x) = transport d (map f x) := by
  refine map_eq _ _ _ (Lat.map_transport _ _ _ _ h) ?_
  intro w hw i
  obtain ⟨v,rfl⟩ := (x.lat.transportEquiv e).surjective w
  have eq : (⟨_,hw⟩ : (transport d (map f x)).lat.sub) =
      (map f x).lat.transportEquiv d (x.lat.baseMap f v) :=
    Subtype.ext (h v.val)
  erw [eq, transport_coord, transport_coord]
  exact map_coord f x v _ i

lemma map_gauge (x : LatFr p n l R) :
    map f (gauge g x) = gauge (MatUnit.map (Ghost.map f) g) (map f x) :=
  map_transport _ _ _ (fun _ ↦ (MatUnit.aut_map _ _ _).symm) _

end LatFr

namespace Frames

variable (a : Gauge n E (JetRing p l R))
variable [ZeroCast S p] [PerfectRing S p] (f : R →+* S)

/-- Action on coordinates by jets. -/
def act (x : Frames p n E l R) : Frames p n E l R :=
  fun i ↦ (x i).act (a i)

@[simp] lemma act_lat (x : Frames p n E l R) : (act a x).lat = x.lat := rfl

@[simp] lemma act_one (x : Frames p n E l R) : act 1 x = x :=
  funext fun _ ↦ LatFr.act_one _

lemma act_mul (b) (x : Frames p n E l R) :
    act (a*b) x = act a (act b x) :=
  funext fun _ ↦ LatFr.act_mul ..

lemma map_act (x : Frames p n E l R) :
    map f (act a x) = act (Gauge.map (JetRing.map f) a) (map f x) :=
  funext fun _ ↦ LatFr.map_act ..

lemma lower_act (h : m ≤ l) (x : Frames p n E l R) :
    lower h (act a x) = act (Gauge.map (JetRing.lower h) a) (lower h x) :=
  funext fun _ ↦ LatFr.lower_act ..

lemma existsUnique_act (x y : Frames p n E l R) (h : x.lat = y.lat) :
    ∃! a, act a x = y := by
  have hu i := LatFr.existsUnique_act (x i) (y i) (congrFun h i)
  choose a ha using fun i ↦ (hu i).exists
  exact ⟨a, funext ha, fun _ e ↦ funext fun i ↦ (hu i).unique (congrFun e i) (ha i)⟩

variable [ZeroCast R p] [PerfectRing R p] (g : Gauge n E (Ghost p R))

/-- Change ghost basis. -/
def gauge (x : Frames p n E l R) : Frames p n E l R :=
  fun i ↦ (x i).gauge (g i)

@[simp] lemma gauge_lat (x : Frames p n E l R) : (gauge g x).lat = x.lat.gauge g := rfl

@[simp] lemma gauge_one (x : Frames p n E l R) : gauge 1 x = x :=
  funext fun _ ↦ LatFr.gauge_one _

lemma gauge_mul (d) (x : Frames p n E l R) :
    gauge (g*d) x = gauge g (gauge d x) :=
  funext fun _ ↦ LatFr.gauge_mul ..

lemma map_gauge (x : Frames p n E l R) :
    map f (gauge g x) = gauge (Gauge.map (Ghost.map f) g) (map f x) :=
  funext fun _ ↦ LatFr.map_gauge ..

lemma lower_gauge (h : m ≤ l) (x : Frames p n E l R) :
    lower h (gauge g x) = gauge g (lower h x) := rfl

lemma gauge_act (x : Frames p n E l R) :
    gauge g (act a x) = act a (gauge g x) := rfl

end Frames
end OAI.NumberTheory.Langlands.LatticeModifications
