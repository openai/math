module

public import OAI.NumberTheory.Langlands.LatticeModifications.Broadcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Rally
public import OAI.NumberTheory.Langlands.LatticeModifications.Feedback

/-!
# Speakers

Remote masks for repeated playback, together with tokens on every
ordinary word that specialize close to the occupied rectangle.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Rates EN _root_.Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F]

structure Speaker (S : FieldSetup F) (B : Backdrop) (W : WireSys B.N) (f : Face) (t : Tuner)
    extends Broadcast S B W f t where
  token (w : Sigils) (off : Badge → Offset S.n F) : B.Cuts S W w

namespace Speaker

variable {S : FieldSetup F} {B : Backdrop} {f : Face} {t : Tuner}
  {W : WireSys B.N} [GenericKit.{0}] [VelocityKit.{0}]
  {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}

-- A jitter score: sum over letters of peak⁻¹ times number of leaves.
def jitter (A : Badges) (z : Badge → ℕ) : ℝ :=
  ∑ b : A, let m := zoomMicro (z b.1);
            m.peak⁻¹ * Fintype.card m.Leaf

def Audible (D ε : ℝ) (e : Terrain l y) (A : Badges) (z : Badge → ℕ) {Z}
    (P : e.venue.Pose Z) : Prop :=
  100 * jitter A z ≤ min ε 1 ∧
  ∀ b ∈ A, let m := zoomMicro (z b)
           D ≤ m.M ∧ o.vox.OnAir S.chassis b.chip m ∧
           ∀ (hb : b.slot ∈ Z) (j : m.Leaf), (P.songs e.sched b hb m j).Clear

def Amplifies (o : Outpost B) (l : S.Scope o.p) (y : ℕ → S.QuakeShape) : Prop :=
  ∀ {I : Type} {U : UFrame I} {A : Badges} {e : I → Terrain l y} {e₀ : Terrain l y}
    {z : I → Badge → ℕ}, (Terrain.land e e₀ z).Valid U A →
    ∀ (n : ℕ) (D ε : ℝ), 0 < ε →
    ∀ᶠ i in U.f, ∀ {Z} (P : (e i).venue.Pose Z), (e i).Allows (A.withZoom (z i)) n P →
      Audible D ε (e i) A (z i) P

structure Plays (s : Speaker S B W f t) (x : Mission W o l y) (c : x.Seat f) (D : ℝ) :
    Prop where
  screen : s.Screen x c D
  amp : Amplifies o l y
  price (ε : ℝ) (h : 0 < ε) (A : Badges) (sub : A.face ⊆ f) (z : Badge → ℕ) (off) :
    let w := A.withZoom z
    ∀ᶠ j in x.U.f, Audible D (ε / 2) (x.terrain j) A z ((c j).pose off) →
      rdist (x.lift (s.token w off) j) (o.vox.rect (x.terrain j) w ((c j).pose off)) ≤ ε * w.mass

variable {I : Type} {U : UFrame I} {T : I → WireSys B.N}
  {r : Mission.Run T o l y}
  {s : ∀ i, Speaker S B (T i) f t} {c : ∀ i, (r i).Seat f}

lemma rises {D : ℝ} (h : ∀ᶠ i in U.f, (s i).Plays (r i) (c i) D)
    {A : Badges} (sub : A.face ⊆ f) {e₀ : Terrain l y} {z : I → Badge → ℕ}
    (hv : (r.land e₀ z).Valid (r.during U) A)
    {n : ℕ} {off : I → Badge → Offset S.n F} (ha : ∀ᶠ j in (r.during U).f,
      (r.site j).Allows (A.withZoom (z j.1)) n ((c j.1 j.2).pose (off j.1))) :
    r.Rises U (w := fun i => A.withZoom (z i))
      (fun j => o.vox.rect (r.site j) _ ((c j.1 j.2).pose (off j.1)))
      (fun i => (s i).token _ (off i)) := by
  let w (i) := A.withZoom (z i)
  let a : Bid S T w := fun i => (s i).token _ (off i)
  let p : r.Actual w := fun j => o.vox.rect (r.site j) _ ((c j.1 j.2).pose (off j.1))
  have key (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ j in (r.during U).f, rdist (r.lifted a j) (p j) ≤ ε * (w j.1).mass := by
    obtain ⟨i, hi⟩ := h.exists
    have bill : ∀ᶠ j in (r.during U).f,
        Audible D (ε / 2) (r.site j) A (z j.1) ((c j.1 j.2).pose (off j.1)) →
        rdist (r.lifted a j) (p j) ≤ ε * (w j.1).mass :=
      U.eventually_bind.mpr (h.mono fun i hi => hi.price ε he A sub (z i) (off i))
    filter_upwards [ha, bill, hi.amp hv n D _ (half_pos he)] with j hj q b
    exact q (b _ hj)
  have hw : r.Works U := h.mono fun i hi => hi.screen.valid
  refine Mission.Run.rises (p := p) (hw.takes a) ?_ ?_ n ?_
  · exact fun ε hε => (key ε hε).mono fun _ e =>
      (gap_le_rdist _ _).trans ((rdist_comm _ _).le.trans e)
  · exact fun ε hε => (key ε hε).mono fun _ e => (gap_le_rdist _ _).trans e
  · have slots : A.slots ⊆ f.slots := by
      simpa only [Badges.face, Finset.image_image] using! Finset.image_subset_image (f := Prod.fst) sub
    filter_upwards [ha] with j hj
    have e : (w j.1).forget.slots ⊆ f.slots := by simpa [w] using slots
    refine ⟨Venue.Pose.restrict _ e, ?_, Terrain.rect_restrict (r.site j) o.vox (w j.1)
      ((c j.1 j.2).pose (off j.1)) e ?_⟩
    · exact ⟨fun k => hj.1 ⟨k.val, e k.prop⟩, hj.2⟩
    exact fun i hi => Finset.mem_image_of_mem Badge.slot (Finset.mem_image_of_mem Prod.fst hi)

end Speaker
end OAI.NumberTheory.Langlands.LatticeModifications
