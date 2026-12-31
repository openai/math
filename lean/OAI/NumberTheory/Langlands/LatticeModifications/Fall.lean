module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Bias
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Thrift
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-!
# Descending compact-scale bounds

One price match from the shared panels allows a uniform shift
for any compact family, respecting scales.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.CategoryTheory Supply
set_option autoImplicit false

namespace Cryos

variable {ι κ ν : Type} {L : Lab ι} {M : Lab κ} {N : Lab ν}

def Fall (X : Lab.Venue L) (Y : Lab.Venue M) (e : X.C ⟶ Y.C) : Prop :=
  ∀ K, IsCompact K → K ⊆ L.tube →
    ∃ S, IsCompact S ∧ S ⊆ M.tube ∧ ∀ z ∈ K, ∃ w ∈ S, ∀ t : ℝ, 0 < t →
      e.Shows (X.P.price (t • z)) (Y.P.price (t • w)) 1

variable {X : Lab.Venue L} {Y : Lab.Venue M} {Z : Lab.Venue N} {e : X.C ⟶ Y.C}

lemma Fall.comp {f : Y.C ⟶ Z.C} (p : Fall X Y e) (q : Fall Y Z f) : Fall X Z (e ≫ f) := by
  intro K c k
  obtain ⟨S, d, s, a⟩ := p K c k
  obtain ⟨T, g, u, b⟩ := q S d s
  refine ⟨_, g, u, fun z hz ↦ ?_⟩
  obtain ⟨w, hw, l⟩ := a z hz
  obtain ⟨v, hv, m⟩ := b w hw
  exact ⟨_, hv, fun t ht ↦ one_mul (1 : ℝ) ▸ (l t ht).trans (m t ht)⟩

lemma Fall.shows (p : Fall X Y e) {z} (hz : z ∈ L.tube) :
    ∃ w ∈ M.tube, e.Shows (X.P.price z) (Y.P.price w) 1 := by
  obtain ⟨_, _, s, a⟩ := p {z} isCompact_singleton (Set.singleton_subset_iff.mpr hz)
  obtain ⟨w, hw, b⟩ := a z rfl
  exact ⟨w, s hw, by simpa using b 1 one_pos⟩

lemma Fall.thrift (p : Fall X Y e) {n ψ} (ok : Pair.Thrift Y.P n ψ) :
    Pair.Thrift X.P n (ψ ∘ e.obj) := by
  intro K c k
  obtain ⟨S, d, s, g⟩ := p K c k
  obtain ⟨r, hr, b⟩ := ok S d s
  refine ⟨_, hr, fun z hz t ht x ↦ ?_⟩
  obtain ⟨w, hw, a⟩ := g z hz
  have := b w hw t ht (e.obj x)
  rwa [(a t (one_pos.trans_le ht)).mass, one_mul] at this

lemma bigger {z} (hz : z ∈ L.tube) {t : ℝ} (ht : 0 < t) : t • z ∈ L.tube := by
  rw [mem_tube, map_smul]
  exact (mem_tube.mp hz).smul ht

lemma Fall.flat {Y : Lab.Venue L} {e} (p : X.Passport Y (.id _) 1 e)
    (l : X.Staffed) (r : Y.Staffed) : Fall X Y e :=
  fun K c k ↦ ⟨K, c, k, fun z hz ↦ ⟨z, hz, fun _ ht ↦
    have b := bigger (k hz) ht
    p.shows l.bench r.bench b (.self b)⟩⟩

end Cryos

namespace Solo.Pulp

open ArithmeticIntersections Arith Emission Rush Cryos _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] {W : Palace S}

lemma Oriented.fall {P : Pulp W} {G₀ G : Face} {X : Lab.Venue G₀.cone} {Y : Lab.Venue G.cone}
    {e} (p : P.Oriented X Y e) (h : P.Thin G₀ G) : Fall X Y e := by
  intro K c k
  obtain ⟨x, y, good, eq⟩ := h.axes
  obtain ⟨r, room, rp⟩ := (((eventually_pos_compact (L := G₀.cone)
    (isCompact_singleton (x := x)) (c.image continuous_im)
    (by rintro _ ⟨z,hz,rfl⟩; exact k hz)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).and eventually_mem_nhdsWithin).exists
  let f := G₀.route G
  let v := r • ic (y - f.vec x)
  have ok : Y.P.Quiet v := by
    apply Chart.Quiet.real_smul
    apply Chart.Quiet.ic_of_silent
    apply p.nominal
    rw [map_sub, Face.route_vec, panels_extendTo P h.sub, eq, sub_self]
  have pos : ∀ z ∈ K, f z + v ∈ G.cone.tube := by
    intro z hz
    rw [mem_tube, map_add, f.im_run, Face.route_zero, map_zero, zero_add, map_smul, im_ic,
      smul_sub, ← add_sub_assoc, add_sub_right_comm, ← map_smul, ← map_sub]
    exact (p.admits.safe.nn (room x rfl _ ⟨z,hz,rfl⟩).nn).add_pos (good.smul rp)
  refine ⟨_, c.image (f.continuous.add_const v), by rintro _ ⟨z,hz,rfl⟩; exact pos z hz,
    fun z hz ↦ ⟨_, ⟨z,hz,rfl⟩, fun t ht ↦ ?_⟩⟩
  have b := bigger (k hz) ht
  refine p.passport.shows p.left.bench p.right.bench b (Chart.Quiet.redeems ?_ p.right.bench
    (p.admits.safe.maps_closed (G₀.cone.tube_subset_ctube b))
    (bigger (pos z hz) ht))
  rw [smul_add, Face.route_apply, Face.route_apply, LinearMap.map_smul_of_tower, add_sub_cancel_left]
  exact ok.real_smul t

end Solo.Pulp
end OAI.NumberTheory.Langlands.LatticeModifications
