module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Pavilion
public import OAI.NumberTheory.Langlands.LatticeModifications.Dais
import OAI.NumberTheory.Langlands.Fr.FramedBasic

/-!
# Admitting guests to the pavilion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Terrain Supply Rates _root_.Filter _root_.Topology EN

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  {D : Dress} {m : Micro}


open FieldSetup Scope Scope.Quake

private lemma close_seed {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {w}
    {u} (hu : 0 < u) {x y}
    (hw : S.clock.Native p (q.shape.order false) w) (c : q.Contact w u x y) :
    SameReduction y x := by
  have speed := (q.arr false).boxSpeed_fast p.2.pos hw
  have small : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ j, d ≤ (q.arr false).boxSpeed p w j * u :=
    eventually_all.mpr fun j =>
      (ge_mem_nhds (mul_pos (speed.pos j) hu)).filter_mono nhdsWithin_le_nhds
  obtain ⟨d,hd,le⟩ := ((show ∀ᶠ d:ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and small).exists
  exact SameReduction.via_box_iff.mpr ⟨d,hd,
    (Tags.String.Box.mono (Tags.String.Contact.symm c) (fun _ _ => Fr.ideal_anti) le)⟩

namespace Antenna

variable [GenericKit.{0}] (a : Antenna S B b f t)
  {i : a.I} (h : a.s.Wears D) (client : Client b D)

structure Bordered (e N : ℕ) (P : SeedPatch (a.s.q i) false) : Prop where
  tier : (P.root.center.string false).Bounded e
  address (g) : g ∈ P.mask → P.root.addr g ∈ S.levels N

variable {a h} {e N : ℕ} {P : SeedPatch (a.s.q i) false}
  (ahead : (a.s.q i).Ahead)
  (rim : a.Bordered e N P) {u : ℝ} (hu : 0 < u)

include ahead rim hu

private lemma bordered_visit {δ x g d} (v : a.Visit h P u δ x g d) :
    Planted ((a.read h x).site false) P g ∧ ((a.read h x).string false).Bounded e ∧
      (a.read h x).Tier (max e N) := by
  have contact := (ahead.shell_contact a.s.native hu P.root (a.read h x)).mp
    (P.root.antitone_shell v.2.depth.1 v.2.shell)
  have bound := (contact.stringBounded_iff a.s.native hu).mp rim.tier
  refine ⟨⟨v.2.addr,close_seed hu a.s.native contact⟩,bound,?_,
    (a.read h x).alsoBounded (bound.weaken (by omega))⟩
  rw [v.2.addr]
  exact S.levels.subset (le_max_right ..) (rim.address _ v.2.mem)

omit ahead rim hu

variable (a h)

lemma admit_all [HaveTrajectory] (e N : ℕ) :
    ∃ X, IsCompact X ∧
      ∀ᶠ i in a.s.U.f, (a.s.q i).Ahead →
        ∀ P, a.Bordered (i := i) e N P →
          ∀ {u}, 0 < u → ∀ δ n, max e N ≤ n → a.AdmitsVisits h client P u δ n e X := by
  obtain ⟨V,hV,v⟩ := exists_compact_mem_nhds (1 : Offset S.n F)
  let mv (p : Offset S.n F × MGL.AutoSpace S.n F) := (Offset.adel p.1)⁻¹ • p.2
  refine ⟨mv '' (V ×ˢ S.levels N),
    (hV.prod (S.levels.isCompact N)).image (by unfold mv; fun_prop), ?_⟩
  filter_upwards [a.small_offsets h v] with i offsets ahead P rim u hu δ n hn
  have allows {x g d} (v : a.Visit h P u δ x g d) : a.s.r.Allows D.hull n i x := by
    refine ⟨fun k => ?_, v.1⟩
    rw [show k = h.slot from Subtype.ext
      (show k.val = a.s.j by simpa [h.hull] using k.prop)]
    exact (bordered_visit ahead rim hu v).2.2.mono hn
  refine ⟨allows, fun v => (bordered_visit ahead rim hu v).1,
    fun v => (bordered_visit ahead rim hu v).2.1, ?_⟩
  intro x g d v
  refine ⟨(x.offset client.badge,(a.read h x).label),
    ⟨offsets (allows v) _ (Finset.mem_union_right _ client.pin.property),?_⟩,rfl⟩
  exact v.2.addr.symm ▸ rim.address _ v.2.mem

end Antenna
end OAI.NumberTheory.Langlands.LatticeModifications.Point
